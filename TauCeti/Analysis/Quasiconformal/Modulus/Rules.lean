/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiconformal.Modulus.Basic
public import TauCeti.MeasureTheory.Integral.CurveIntegral.Restrict

/-!
# The composition rules for the modulus of a path family

The modulus `TauCeti.pathModulus` of a family of paths is an outer measure on the paths, and it
interacts with the ways of composing path families (Ahlfors, *Lectures on Quasiconformal
Mappings*, Chapter I, Sections A and D; Lehto and Virtanen, Chapter I).

* **Minorization** (`TauCeti.pathModulus_le_of_restrict`): if every path of `Γ₁` has a
  restriction to a subinterval of `[0, 1]` that belongs to `Γ₂`, then `M(Γ₁) ≤ M(Γ₂)`.
* **Parallel rule** (`TauCeti.pathModulus_iUnion`, `TauCeti.pathModulus_union`): if the paths of
  each family `Γ i` have their images in pairwise disjoint measurable sets `E i`, then
  `M(⋃ i, Γ i) = ∑' i, M(Γ i)`.
* **Serial rule** (`TauCeti.pathModulus_inv_add_inv_le_inv`): if `E₁`, `E₂` are disjoint
  measurable sets carrying the paths of `Γ₁`, `Γ₂`, and every path of `Γ` has a restriction in
  `Γ₁` and a restriction in `Γ₂`, then `M(Γ₁)⁻¹ + M(Γ₂)⁻¹ ≤ M(Γ)⁻¹`: extremal lengths add in
  series. This is the inequality behind Grötzsch's inequality for ring domains.

The minorization rule is the line-integral fact `TauCeti.lineIntegral_restrictPath_le` of
`TauCeti.MeasureTheory.Integral.CurveIntegral.Restrict` read off the definition of the modulus: a
density admissible for `Γ₂` is admissible for `Γ₁`, since the line integral does not increase
under restriction. For the parallel rule, the inequality `≤` is the countable subadditivity of the
modulus. For the reverse inequality, a density `ρ` admissible for the union, cut back to `E i`,
is admissible for `Γ i`, and the energies of the cut-back densities sum to at most the energy of
`ρ`, since the sets `E i` are disjoint. For the serial rule, densities `ρ₁`, `ρ₂` admissible for
`Γ₁`, `Γ₂`, cut back to `E₁`, `E₂`, with energies `A`, `B`, combine into the density
`(B ρ₁ + A ρ₂) / (A + B)`, admissible for `Γ`, of energy `A B / (A + B)`; letting `A`, `B`
decrease to `M(Γ₁)`, `M(Γ₂)` gives `M(Γ) ≤ M(Γ₁) M(Γ₂) / (M(Γ₁) + M(Γ₂))`, which is the
claimed inequality between inverses.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Sections A and D.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Chapter I.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal

public section

namespace TauCeti

/-! ### The modulus as an outer measure -/

/-- The empty family of paths has modulus `0`. -/
@[simp]
theorem pathModulus_empty : pathModulus (∅ : Set (ℝ → ℂ)) = 0 := by simp

/-- The modulus is monotone under inclusion of path families. -/
theorem pathModulus_mono {Γ Γ' : Set (ℝ → ℂ)} (h : Γ ⊆ Γ') :
    pathModulus Γ ≤ pathModulus Γ' :=
  measure_mono h

/-- The modulus of a union of two path families is at most the sum of their moduli. -/
theorem pathModulus_union_le (Γ Γ' : Set (ℝ → ℂ)) :
    pathModulus (Γ ∪ Γ') ≤ pathModulus Γ + pathModulus Γ' :=
  measure_union_le _ _

/-- The modulus is countably subadditive. -/
theorem pathModulus_iUnion_le {ι : Type*} [Countable ι] (Γ : ι → Set (ℝ → ℂ)) :
    pathModulus (⋃ i, Γ i) ≤ ∑' i, pathModulus (Γ i) :=
  measure_iUnion_le _

/-! ### Minorization -/

/-- **Minorization.** If every path of `Γ₁`, continuous on `[0, 1]`, has a restriction to a
subinterval `[s, t] ⊆ [0, 1]` that belongs to `Γ₂`, then `M(Γ₁) ≤ M(Γ₂)`: a density admissible
for `Γ₂` is admissible for `Γ₁`, since the line integral does not increase under restriction. -/
theorem pathModulus_le_of_restrict {Γ₁ Γ₂ : Set (ℝ → ℂ)}
    (hcont : ∀ γ ∈ Γ₁, ContinuousOn γ (Icc 0 1))
    (h : ∀ γ ∈ Γ₁, ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ restrictPath γ s t ∈ Γ₂) :
    pathModulus Γ₁ ≤ pathModulus Γ₂ := by
  rw [le_pathModulus_iff]
  intro ρ hρ hadm
  refine pathModulus_le hρ fun γ hγ => ?_
  obtain ⟨s, t, hs, hst, ht, hmem⟩ := h γ hγ
  exact (hadm _ hmem).trans (lineIntegral_restrictPath_le (hcont γ hγ) hρ hs hst ht)

/-! ### The parallel rule -/

/-- A density `ρ` admissible for a family `Γ'` containing `Γ`, cut back to a measurable set `E`
carrying the paths of `Γ`, is admissible for `Γ`: it agrees with `ρ` on the trace of every path
of `Γ`. -/
private theorem pathModulus_le_indicator {Γ Γ' : Set (ℝ → ℂ)} {E : Set ℂ} {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable ρ) (hE : MeasurableSet E) (hsub : Γ ⊆ Γ')
    (hmaps : ∀ γ ∈ Γ, MapsTo γ (Icc 0 1) E) (hadm : ∀ γ ∈ Γ', 1 ≤ lineIntegral γ ρ) :
    pathModulus Γ ≤ ∫⁻ z, E.indicator ρ z ^ 2 := by
  refine pathModulus_le (hρ.indicator hE) fun γ hγ => ?_
  have hcongr : EqOn (E.indicator ρ) ρ (γ '' Icc 0 1) := by
    rintro _ ⟨t, ht, rfl⟩
    exact indicator_of_mem (hmaps γ hγ ht) ρ
  rw [lineIntegral_congr hcongr]
  exact hadm γ (hsub hγ)

/-- The squares of a density cut back to the sets of a pairwise disjoint family sum, over the
family, to at most the square of the density: at most one set contains a given point. -/
private theorem tsum_indicator_pow_le {ι : Type*} [Countable ι] {E : ι → Set ℂ}
    {ρ : ℂ → ℝ≥0∞} (hdisj : Pairwise fun i j => Disjoint (E i) (E j)) (z : ℂ) :
    ∑' i, (E i).indicator ρ z ^ 2 ≤ ρ z ^ 2 := by
  by_cases hz : ∃ i, z ∈ E i
  · obtain ⟨i₀, hi₀⟩ := hz
    have h0 : ∀ j, j ≠ i₀ → (E j).indicator ρ z ^ 2 = 0 := by
      intro j hj
      have hj' : z ∉ E j := fun hje => Set.disjoint_left.mp (hdisj (i := j) (j := i₀) hj) hje hi₀
      rw [Set.indicator_of_notMem hj', zero_pow two_ne_zero]
    rw [tsum_eq_single i₀ h0]
    simp [hi₀]
  · push Not at hz
    have h0 : ∀ i, (E i).indicator ρ z ^ 2 = (0 : ℝ≥0∞) := fun i => by
      rw [Set.indicator_of_notMem (hz i), zero_pow two_ne_zero]
    simp only [h0, tsum_zero, zero_le]

/-- **The parallel rule.** If the paths of each family `Γ i` have their images in `E i`, and the
sets `E i` are measurable and pairwise disjoint, the modulus of the union of the families is the
sum of their moduli. -/
theorem pathModulus_iUnion {ι : Type*} [Countable ι] (Γ : ι → Set (ℝ → ℂ)) (E : ι → Set ℂ)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise fun i j => Disjoint (E i) (E j))
    (hmaps : ∀ i, ∀ γ ∈ Γ i, MapsTo γ (Icc 0 1) (E i)) :
    pathModulus (⋃ i, Γ i) = ∑' i, pathModulus (Γ i) := by
  refine le_antisymm (measure_iUnion_le _) ?_
  rw [le_pathModulus_iff]
  intro ρ hρ hadm
  calc ∑' i, pathModulus (Γ i) ≤ ∑' i, ∫⁻ z, (E i).indicator ρ z ^ 2 :=
        tsum_le_tsum fun i => pathModulus_le_indicator hρ (hE i) (subset_iUnion Γ i) (hmaps i) hadm
    _ = ∫⁻ z, ∑' i, (E i).indicator ρ z ^ 2 :=
        (lintegral_tsum fun i => ((hρ.indicator (hE i)).pow_const 2).aemeasurable).symm
    _ ≤ ∫⁻ z, ρ z ^ 2 := lintegral_mono fun z => tsum_indicator_pow_le hdisj z

/-- **The parallel rule for two families.** If the paths of `Γ₁` and `Γ₂` have their images in
disjoint measurable sets `E₁` and `E₂`, the modulus of the union is the sum of the moduli. -/
theorem pathModulus_union {Γ₁ Γ₂ : Set (ℝ → ℂ)} {E₁ E₂ : Set ℂ} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂)
    (hmaps₁ : ∀ γ ∈ Γ₁, MapsTo γ (Icc 0 1) E₁) (hmaps₂ : ∀ γ ∈ Γ₂, MapsTo γ (Icc 0 1) E₂) :
    pathModulus (Γ₁ ∪ Γ₂) = pathModulus Γ₁ + pathModulus Γ₂ := by
  -- The two families, re-indexed by `Bool`: the union matches `Bool.exists_bool` and the sum
  -- `Fintype.sum_bool`, up to the order of the two terms.
  have hE : ∀ b : Bool, MeasurableSet (if b then E₂ else E₁) := by
    intro b
    cases b <;> assumption
  have hd : Pairwise fun b b' : Bool => Disjoint (if b then E₂ else E₁) (if b' then E₂ else E₁) :=
    by
      intro b b' hb
      have hsymm : Disjoint E₂ E₁ := hdisj.symm
      cases b <;> cases b' <;> simp_all
  have hm : ∀ b : Bool, ∀ γ ∈ (if b then Γ₂ else Γ₁), MapsTo γ (Icc 0 1) (if b then E₂ else E₁) :=
    by
      intro b
      cases b <;> assumption
  have h := pathModulus_iUnion (fun b : Bool => if b then Γ₂ else Γ₁)
    (fun b => if b then E₂ else E₁) hE hd hm
  rw [show (⋃ b : Bool, if b then Γ₂ else Γ₁) = Γ₁ ∪ Γ₂ by ext x; simp, tsum_fintype,
    Fintype.sum_bool] at h
  simpa using h.trans (add_comm _ _)

/-! ### The serial rule -/

section Serial

variable {Γ Γ₁ Γ₂ : Set (ℝ → ℂ)} {E₁ E₂ : Set ℂ}

/-- Cutting a density admissible for `Γ` back to a set that carries the paths of `Γ` keeps it
admissible. -/
private theorem admissible_indicator {Γ : Set (ℝ → ℂ)} {E : Set ℂ} {ρ : ℂ → ℝ≥0∞}
    (hmaps : ∀ γ ∈ Γ, MapsTo γ (Icc 0 1) E) (hadm : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ) :
    ∀ γ ∈ Γ, 1 ≤ lineIntegral γ (E.indicator ρ) := by
  intro γ hγ
  refine (hadm γ hγ).trans (le_of_eq ?_)
  exact lineIntegral_congr fun z hz => by
    obtain ⟨t, ht, rfl⟩ := hz
    exact (indicator_of_mem (hmaps γ hγ ht) ρ).symm

/-- If a path `γ` has a restriction in `Γ₁` and a restriction in `Γ₂`, the line integral along
`γ` of the weighted sum `(B ρ₁ + A ρ₂) / (A + B)` of densities admissible for `Γ₁` and `Γ₂`
is at least `1`. -/
private theorem one_le_lineIntegral_of_restrict {γ : ℝ → ℂ} {Γ₁ Γ₂ : Set (ℝ → ℂ)}
    {ρ₁ ρ₂ : ℂ → ℝ≥0∞} {A B : ℝ≥0∞} (hA₀ : 0 < A) (hA₁ : A ≠ ∞) (hB₀ : 0 < B) (hB₁ : B ≠ ∞)
    (hcont : ContinuousOn γ (Icc 0 1)) (hρ₁ : Measurable ρ₁) (hρ₂ : Measurable ρ₂)
    (hadm₁ : ∀ δ ∈ Γ₁, 1 ≤ lineIntegral δ ρ₁) (hadm₂ : ∀ δ ∈ Γ₂, 1 ≤ lineIntegral δ ρ₂)
    {s t s' t' : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hs' : 0 ≤ s') (hst' : s' ≤ t') (ht' : t' ≤ 1)
    (hmem₁ : restrictPath γ s t ∈ Γ₁) (hmem₂ : restrictPath γ s' t' ∈ Γ₂) :
    1 ≤ lineIntegral γ (fun z => (A + B)⁻¹ * (B * ρ₁ z + A * ρ₂ z)) := by
  have hsum0 : A + B ≠ 0 := (lt_of_lt_of_le hA₀ (le_add_right le_rfl)).ne'
  have hsum1 : A + B ≠ ∞ := ENNReal.add_ne_top.2 ⟨hA₁, hB₁⟩
  have h₁ : B * 1 ≤ lineIntegral γ (fun z => B * ρ₁ z) := by
    rw [lineIntegral_const_mul (ne_of_gt hB₀) hB₁]
    exact mul_le_mul_of_nonneg_left ((hadm₁ _ hmem₁).trans
      (lineIntegral_restrictPath_le hcont hρ₁ hs hst ht)) hB₀.le
  have h₂ : A * 1 ≤ lineIntegral γ (fun z => A * ρ₂ z) := by
    rw [lineIntegral_const_mul (ne_of_gt hA₀) hA₁]
    exact mul_le_mul_of_nonneg_left ((hadm₂ _ hmem₂).trans
      (lineIntegral_restrictPath_le hcont hρ₂ hs' hst' ht')) hA₀.le
  have h₃ : B * 1 + A * 1 ≤
      lineIntegral γ (fun z => B * ρ₁ z) + lineIntegral γ (fun z => A * ρ₂ z) :=
    add_le_add h₁ h₂
  have h₄ : lineIntegral γ (fun z => B * ρ₁ z) + lineIntegral γ (fun z => A * ρ₂ z) ≤
      lineIntegral γ (fun z => B * ρ₁ z + A * ρ₂ z) := le_lineIntegral_add _ _
  have h₅ : lineIntegral γ (fun z => (A + B)⁻¹ * (B * ρ₁ z + A * ρ₂ z)) =
      (A + B)⁻¹ * lineIntegral γ (fun z => B * ρ₁ z + A * ρ₂ z) :=
    lineIntegral_const_mul (ENNReal.inv_ne_zero.2 hsum1) (ENNReal.inv_ne_top.2 hsum0) _
  rw [h₅]
  calc (1 : ℝ≥0∞) = (A + B)⁻¹ * (A + B) := (ENNReal.inv_mul_cancel hsum0 hsum1).symm
    _ = (A + B)⁻¹ * (B * 1 + A * 1) := by rw [mul_one, mul_one, add_comm B A]
    _ ≤ (A + B)⁻¹ * lineIntegral γ (fun z => B * ρ₁ z + A * ρ₂ z) :=
        mul_le_mul_of_nonneg_left (h₃.trans h₄) zero_le

/-- The square of the combined density `(B ρ₁ + A ρ₂) / (A + B)` of two densities cut back to
disjoint sets, pointwise. -/
private theorem pow_two_indicator_add (A B : ℝ≥0∞) (ρ₁ ρ₂ : ℂ → ℝ≥0∞) {E₁ E₂ : Set ℂ}
    (hdisj : Disjoint E₁ E₂) (z : ℂ) :
    ((A + B)⁻¹ * (B * E₁.indicator ρ₁ z + A * E₂.indicator ρ₂ z)) ^ 2 =
      (A + B)⁻¹ ^ 2 * (B ^ 2 * E₁.indicator ρ₁ z ^ 2 + A ^ 2 * E₂.indicator ρ₂ z ^ 2) := by
  by_cases hz₁ : z ∈ E₁
  · have hz₂ : z ∉ E₂ := fun h => Set.disjoint_left.mp hdisj hz₁ h
    rw [indicator_of_mem hz₁, indicator_of_notMem hz₂, mul_zero, add_zero, mul_pow, mul_pow,
      zero_pow two_ne_zero, mul_zero, add_zero]
  · rw [indicator_of_notMem hz₁, mul_zero, zero_add, mul_pow, mul_pow, zero_pow two_ne_zero,
    mul_zero, zero_add]

/-- The energy of the combined density `(B ρ₁ + A ρ₂) / (A + B)` of two densities cut back to
the disjoint sets `E₁`, `E₂` is `A B / (A + B)` when the cut-back densities have energies `A`
and `B`. -/
private theorem lintegral_pow_indicator_add (A B : ℝ≥0∞) (hAB0 : A + B ≠ 0) (hAB1 : A + B ≠ ∞)
    {ρ₁ ρ₂ : ℂ → ℝ≥0∞} (hρ₁ : Measurable ρ₁) (hρ₂ : Measurable ρ₂) {E₁ E₂ : Set ℂ}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂)
    (hA : A = ∫⁻ z, E₁.indicator ρ₁ z ^ 2) (hB : B = ∫⁻ z, E₂.indicator ρ₂ z ^ 2) :
    ∫⁻ z, ((A + B)⁻¹ * (B * E₁.indicator ρ₁ z + A * E₂.indicator ρ₂ z)) ^ 2 =
      A * B / (A + B) := by
  have hρ₁' : Measurable (E₁.indicator ρ₁) := hρ₁.indicator hE₁
  have hρ₂' : Measurable (E₂.indicator ρ₂) := hρ₂.indicator hE₂
  have hf₁ : Measurable fun z => B ^ 2 * E₁.indicator ρ₁ z ^ 2 :=
    (hρ₁'.pow_const 2).const_mul (B ^ 2)
  have hf₂ : Measurable fun z => A ^ 2 * E₂.indicator ρ₂ z ^ 2 :=
    (hρ₂'.pow_const 2).const_mul (A ^ 2)
  have hAB : B ^ 2 * A + A ^ 2 * B = A * B * (A + B) := by
    rw [pow_two, pow_two, mul_add]
    simp only [mul_comm, mul_left_comm, add_comm]
  have hcancel : A * B * (A + B) * (A + B)⁻¹ = A * B := by
    rw [mul_assoc (A * B) (A + B) (A + B)⁻¹, ENNReal.mul_inv_cancel hAB0 hAB1, mul_one]
  calc ∫⁻ z, ((A + B)⁻¹ * (B * E₁.indicator ρ₁ z + A * E₂.indicator ρ₂ z)) ^ 2
      = ∫⁻ z, (A + B)⁻¹ ^ 2 * (B ^ 2 * E₁.indicator ρ₁ z ^ 2 + A ^ 2 * E₂.indicator ρ₂ z ^ 2) :=
        lintegral_congr (pow_two_indicator_add A B ρ₁ ρ₂ hdisj)
    _ = (A + B)⁻¹ ^ 2 *
            ∫⁻ z, (B ^ 2 * E₁.indicator ρ₁ z ^ 2 + A ^ 2 * E₂.indicator ρ₂ z ^ 2) :=
          lintegral_const_mul _ (hf₁.add hf₂)
    _ = (A + B)⁻¹ ^ 2 * (B ^ 2 * A + A ^ 2 * B) := by
          rw [lintegral_add_left hf₁ _, lintegral_const_mul _ (hρ₁'.pow_const 2),
            lintegral_const_mul _ (hρ₂'.pow_const 2), ← hA, ← hB]
    _ = (A + B)⁻¹ ^ 2 * (A * B * (A + B)) := by rw [hAB]
    _ = A * B / (A + B) := by
          rw [div_eq_mul_inv, pow_two,
            mul_assoc ((A + B)⁻¹) ((A + B)⁻¹) (A * B * (A + B)),
            mul_comm ((A + B)⁻¹) (A * B * (A + B)), hcancel, mul_comm ((A + B)⁻¹) (A * B)]

/-- The serial rule for fixed admissible densities: if `A` and `B` are the energies of the
cut-offs to `E₁`, `E₂` of densities admissible for `Γ₁`, `Γ₂`, then `M(Γ) ≤ A B / (A + B)`. -/
private theorem pathModulus_le_div_of_admissible (hcont : ∀ γ ∈ Γ, ContinuousOn γ (Icc 0 1))
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂)
    (hmaps₁ : ∀ δ ∈ Γ₁, MapsTo δ (Icc 0 1) E₁) (hmaps₂ : ∀ δ ∈ Γ₂, MapsTo δ (Icc 0 1) E₂)
    (hres : ∀ γ ∈ Γ, ∃ s t s' t' : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ t' ∧ t' ≤ 1 ∧
      restrictPath γ s t ∈ Γ₁ ∧ restrictPath γ s' t' ∈ Γ₂)
    {ρ₁ ρ₂ : ℂ → ℝ≥0∞} (hρ₁ : Measurable ρ₁) (hρ₂ : Measurable ρ₂)
    (hadm₁ : ∀ δ ∈ Γ₁, 1 ≤ lineIntegral δ ρ₁) (hadm₂ : ∀ δ ∈ Γ₂, 1 ≤ lineIntegral δ ρ₂)
    {A B : ℝ≥0∞} (hA₀ : 0 < A) (hB₀ : 0 < B) (hA₁ : A ≠ ∞) (hB₁ : B ≠ ∞)
    (hA : A = ∫⁻ z, E₁.indicator ρ₁ z ^ 2) (hB : B = ∫⁻ z, E₂.indicator ρ₂ z ^ 2) :
    pathModulus Γ ≤ A * B / (A + B) := by
  have hρ₁' : Measurable (E₁.indicator ρ₁) := hρ₁.indicator hE₁
  have hρ₂' : Measurable (E₂.indicator ρ₂) := hρ₂.indicator hE₂
  have hσadm : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ
      (fun z => (A + B)⁻¹ * (B * E₁.indicator ρ₁ z + A * E₂.indicator ρ₂ z)) := by
    intro γ hγ
    obtain ⟨s, t, s', t', hs, hst, ht, hs', hst', ht', hmem₁, hmem₂⟩ := hres γ hγ
    exact one_le_lineIntegral_of_restrict hA₀ hA₁ hB₀ hB₁ (hcont γ hγ) hρ₁' hρ₂'
      (admissible_indicator hmaps₁ hadm₁) (admissible_indicator hmaps₂ hadm₂)
      hs hst ht hs' hst' ht' hmem₁ hmem₂
  have hσm : Measurable (fun z => (A + B)⁻¹ * (B * E₁.indicator ρ₁ z + A * E₂.indicator ρ₂ z)) :=
    ((hρ₁'.const_mul B).add (hρ₂'.const_mul A)).const_mul _
  exact (pathModulus_le hσm hσadm).trans_eq
    (lintegral_pow_indicator_add A B (lt_of_lt_of_le hA₀ (le_add_right le_rfl)).ne'
      (ENNReal.add_ne_top.2 ⟨hA₁, hB₁⟩) hρ₁ hρ₂ hE₁ hE₂ hdisj hA hB)

/-- `NearDiv m m₁ m₂`: `m ≤ a b / (a + b)` for finite `a`, `b` above and arbitrarily close to
`m₁`, `m₂`; the shape of the hypothesis of the limiting step of the serial rule. -/
private abbrev NearDiv (m m₁ m₂ : ℝ≥0∞) : Prop :=
  ∀ δ ∈ Ioi (0 : ℝ≥0∞), ∃ a b : ℝ≥0∞, m₁ ≤ a ∧ a < m₁ + δ ∧ m₂ ≤ b ∧ b < m₂ + δ ∧
    m ≤ a * b / (a + b)

/-- Reading `m ≤ a b / (a + b)` as `m * (a + b) ≤ a * b`, for finite `a ≠ 0` and `b`. -/
private theorem mul_add_le_mul_of_le_div {m a b : ℝ≥0∞} (ha : 0 < a) (hatop : a ≠ ∞)
    (hbtop : b ≠ ∞) (hle : m ≤ a * b / (a + b)) : m * (a + b) ≤ a * b :=
  (ENNReal.le_div_iff_mul_le (Or.inl (lt_of_lt_of_le ha (le_add_right le_rfl)).ne')
    (Or.inl (ENNReal.add_ne_top.2 ⟨hatop, hbtop⟩))).1 hle

/-- A number bounded by `a b / (a + b)` for finite `a`, `b` arbitrarily close to positive finite
`m₁`, `m₂` from above is finite. -/
private theorem ne_top_of_nearDiv {m m₁ m₂ : ℝ≥0∞} (hm₁ : 0 < m₁) (h : NearDiv m m₁ m₂) :
    m ≠ ∞ := by
  intro hcon
  obtain ⟨a, b, ha₁, ha₂, -, hb₂, hab⟩ := h 1 (by simp)
  have hatop : a ≠ ∞ := lt_top_iff_ne_top.1 (lt_of_lt_of_le ha₂ le_top)
  have hbtop : b ≠ ∞ := lt_top_iff_ne_top.1 (lt_of_lt_of_le hb₂ le_top)
  have hle : m * (a + b) ≤ a * b := mul_add_le_mul_of_le_div (hm₁.trans_le ha₁) hatop hbtop hab
  have hab0 : a + b ≠ 0 := (lt_of_lt_of_le (hm₁.trans_le ha₁) (le_add_right le_rfl)).ne'
  rw [hcon, ENNReal.top_mul hab0] at hle
  exact (lt_irrefl ∞) (hle.trans_lt (ENNReal.mul_lt_top (lt_of_lt_of_le ha₂ le_top)
    (lt_of_lt_of_le hb₂ le_top)))

/-- The hypothesis `NearDiv m m₁ m₂` read on the real line: for every `d > 0` there are
`0 ≤ x, y ≤ d` with `m.toReal * ((m₁.toReal + x) + (m₂.toReal + y)) ≤
(m₁.toReal + x) * (m₂.toReal + y)`. -/
private theorem exists_toReal_mul_le_mul_of_nearDiv {m m₁ m₂ : ℝ≥0∞} (hm₁ : 0 < m₁)
    (hm₁top : m₁ ≠ ∞) (hm₂top : m₂ ≠ ∞) (h : NearDiv m m₁ m₂) (d : ℝ)
    (hd : 0 < d) : ∃ x y : ℝ, 0 ≤ x ∧ x ≤ d ∧ 0 ≤ y ∧ y ≤ d ∧
      m.toReal * (m₁.toReal + x + (m₂.toReal + y)) ≤ (m₁.toReal + x) * (m₂.toReal + y) := by
  obtain ⟨a, b, ha₁, ha₂, hb₁, hb₂, hab⟩ := h (ENNReal.ofReal d) (ENNReal.ofReal_pos.2 hd)
  have hatop : a ≠ ∞ := lt_top_iff_ne_top.1 (lt_of_lt_of_le ha₂ le_top)
  have hbtop : b ≠ ∞ := lt_top_iff_ne_top.1 (lt_of_lt_of_le hb₂ le_top)
  have hrab : m.toReal * (a.toReal + b.toReal) ≤ a.toReal * b.toReal := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hatop hbtop)
      (mul_add_le_mul_of_le_div (hm₁.trans_le ha₁) hatop hbtop hab)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_mul] at hle
  have hra₂ : a.toReal < m₁.toReal + d := by
    have hlt := (ENNReal.toReal_lt_toReal hatop
      (ENNReal.add_ne_top.2 ⟨hm₁top, ENNReal.ofReal_ne_top⟩)).2 ha₂
    rwa [ENNReal.toReal_add hm₁top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd.le] at hlt
  have hrb₂ : b.toReal < m₂.toReal + d := by
    have hlt := (ENNReal.toReal_lt_toReal hbtop
      (ENNReal.add_ne_top.2 ⟨hm₂top, ENNReal.ofReal_ne_top⟩)).2 hb₂
    rwa [ENNReal.toReal_add hm₂top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd.le] at hlt
  have hra₁ : m₁.toReal ≤ a.toReal := ENNReal.toReal_mono hatop ha₁
  have hrb₁ : m₂.toReal ≤ b.toReal := ENNReal.toReal_mono hbtop hb₁
  obtain ⟨x, hx⟩ : ∃ x : ℝ, a.toReal = m₁.toReal + x := ⟨a.toReal - m₁.toReal, by linarith⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, b.toReal = m₂.toReal + y := ⟨b.toReal - m₂.toReal, by linarith⟩
  rw [hx, hy] at hrab
  exact ⟨x, y, by linarith, by linarith, by linarith, by linarith, hrab⟩

/-- The radius `d` of the limiting step: positive, at most `1`, at most `e / 2`, and small enough
that `(p + q) d ≤ e / 2`. -/
private theorem exists_pos_mul_le (p q e : ℝ) (hp : 0 < p) (hq : 0 < q) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ e / 2 ∧ (p + q) * d ≤ e / 2 := by
  have hS : 0 < 1 + p + q := by linarith
  refine ⟨min (e / 2) 1 / (1 + p + q), ?_, ?_, ?_, ?_⟩
  · exact div_pos (lt_min (by linarith) zero_lt_one) hS
  · exact (div_le_one hS).2 ((min_le_right _ _).trans (by linarith))
  · exact (div_le_self (lt_min (by linarith) zero_lt_one).le (by linarith)).trans
      (min_le_left _ _)
  · rw [mul_div_assoc']
    refine (div_le_iff₀ hS).2 ?_
    calc (p + q) * min (e / 2) 1 ≤ (p + q) * (e / 2) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      _ ≤ (1 + p + q) * (e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = e / 2 * (1 + p + q) := mul_comm _ _

/-- The algebraic core of the limiting step: an upper bound `M * ((p + x) + (q + y)) ≤
(p + x) * (q + y)` at points `0 ≤ x, y ≤ d`, with `d` small enough, is an upper bound
`M * (p + q) ≤ p * q + e`. -/
private theorem mul_le_mul_add_of_le_of_near {M p q e d x y : ℝ} (hM : 0 ≤ M) (hp : 0 < p)
    (hq : 0 < q) (hd₀ : 0 < d) (hd₁ : d ≤ 1) (hd₂ : d ≤ e / 2)
    (hd₃ : (p + q) * d ≤ e / 2) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y) (hxd : x ≤ d) (hyd : y ≤ d)
    (h : M * (p + x + (q + y)) ≤ (p + x) * (q + y)) : M * (p + q) ≤ p * q + e := by
  have p1 : 0 ≤ M * x := mul_nonneg hM hx₀
  have p2 : 0 ≤ M * y := mul_nonneg hM hy₀
  have p3 : p * y ≤ p * d := mul_le_mul_of_nonneg_left hyd hp.le
  have p4 : q * x ≤ q * d := mul_le_mul_of_nonneg_left hxd hq.le
  have p5 : x * y ≤ d * d :=
    (mul_le_mul_of_nonneg_left hyd hx₀).trans (mul_le_mul_of_nonneg_right hxd hd₀.le)
  have p6 : d * d ≤ d * (e / 2) := mul_le_mul_of_nonneg_left hd₂ hd₀.le
  have p7 : d * (e / 2) ≤ e / 2 := by
    rw [mul_comm]
    exact mul_le_of_le_one_right (by linarith) hd₁
  have hd₃' : (p + q) * d = p * d + q * d := by ring
  have he₁ : M * (p + x + (q + y)) = M * (p + q) + M * x + M * y := by ring
  have he₂ : (p + x) * (q + y) = p * q + p * y + q * x + x * y := by ring
  rw [he₁, he₂] at h
  linarith

/-- The real estimate behind the limiting step: `m.toReal * (m₁.toReal + m₂.toReal)` is at most
`m₁.toReal * m₂.toReal + e` for every `e > 0`. -/
private theorem toReal_le_of_nearDiv {m m₁ m₂ : ℝ≥0∞} (hm₁ : 0 < m₁) (hm₁top : m₁ ≠ ∞)
    (hm₂ : 0 < m₂) (hm₂top : m₂ ≠ ∞) (h : NearDiv m m₁ m₂) (e : ℝ) (he : 0 < e) :
    m.toReal * (m₁.toReal + m₂.toReal) ≤ m₁.toReal * m₂.toReal + e := by
  have hm₁r : 0 < m₁.toReal := ENNReal.toReal_pos hm₁.ne' hm₁top
  have hm₂r : 0 < m₂.toReal := ENNReal.toReal_pos hm₂.ne' hm₂top
  obtain ⟨d, hd₀, hd₁, hd₂, hd₃⟩ := exists_pos_mul_le m₁.toReal m₂.toReal e hm₁r hm₂r he
  obtain ⟨x, y, hx₀, hxd, hy₀, hyd, hxy⟩ :=
    exists_toReal_mul_le_mul_of_nearDiv hm₁ hm₁top hm₂top h d hd₀
  exact mul_le_mul_add_of_le_of_near ENNReal.toReal_nonneg hm₁r hm₂r hd₀ hd₁ hd₂ hd₃
    hx₀ hy₀ hxd hyd hxy

/-- The limiting step of the serial rule: if `m ≤ a b / (a + b)` for finite `a`, `b` arbitrarily
close to `m₁`, `m₂` from above, then `m ≤ m₁ m₂ / (m₁ + m₂)`. -/
private theorem le_div_of_nearDiv {m m₁ m₂ : ℝ≥0∞} (hm₁ : 0 < m₁) (hm₁top : m₁ ≠ ∞)
    (hm₂ : 0 < m₂) (hm₂top : m₂ ≠ ∞) (h : NearDiv m m₁ m₂) : m ≤ m₁ * m₂ / (m₁ + m₂) := by
  have hc : m₁ + m₂ ≠ 0 := (hm₁.trans_le (le_add_right le_rfl)).ne'
  have hctop : m₁ + m₂ ≠ ∞ := ENNReal.add_ne_top.2 ⟨hm₁top, hm₂top⟩
  have hm : m ≠ ∞ := ne_top_of_nearDiv hm₁ h
  have hreal' : m.toReal * (m₁.toReal + m₂.toReal) ≤ m₁.toReal * m₂.toReal := by
    by_contra hcon
    have hpos : 0 < (m.toReal * (m₁.toReal + m₂.toReal) - m₁.toReal * m₂.toReal) / 2 := by
      linarith
    have hlt := toReal_le_of_nearDiv hm₁ hm₁top hm₂ hm₂top h _ hpos
    linarith
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hctop),
    ← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hm hctop) (ENNReal.mul_ne_top hm₁top hm₂top),
    ENNReal.toReal_mul, ENNReal.toReal_add hm₁top hm₂top, ENNReal.toReal_mul]
  exact hreal'

/-- For `0 < x, y < ∞` the inverse of `x y / (x + y)` is `x⁻¹ + y⁻¹`. -/
private theorem inv_add_inv_mul_div {x y : ℝ≥0∞} (hx : 0 < x) (hxtop : x ≠ ∞) (hy : 0 < y)
    (hytop : y ≠ ∞) : (x⁻¹ + y⁻¹) * (x * y / (x + y)) = 1 := by
  rw [div_eq_mul_inv, add_mul]
  have e1 : x⁻¹ * (x * y * (x + y)⁻¹) = y * (x + y)⁻¹ := by
    rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt hx) hxtop, one_mul]
  have e2 : y⁻¹ * (x * y * (x + y)⁻¹) = x * (x + y)⁻¹ := by
    rw [mul_comm x y, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt hy) hytop, one_mul]
  rw [e1, e2, ← add_mul, add_comm y x,
    ENNReal.mul_inv_cancel ((hx.trans_le (le_add_right le_rfl)).ne')
      (ENNReal.add_ne_top.2 ⟨hxtop, hytop⟩)]

/-- The serial rule for positive finite moduli: `M(Γ) ≤ M(Γ₁) M(Γ₂) / (M(Γ₁) + M(Γ₂))`, from
densities of energy arbitrarily close to the moduli. -/
private theorem pathModulus_le_div_of_pos_of_ne_top (hcont : ∀ γ ∈ Γ, ContinuousOn γ (Icc 0 1))
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂)
    (hmaps₁ : ∀ δ ∈ Γ₁, MapsTo δ (Icc 0 1) E₁) (hmaps₂ : ∀ δ ∈ Γ₂, MapsTo δ (Icc 0 1) E₂)
    (hres : ∀ γ ∈ Γ, ∃ s t s' t' : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ t' ∧ t' ≤ 1 ∧
      restrictPath γ s t ∈ Γ₁ ∧ restrictPath γ s' t' ∈ Γ₂) (h₁ : 0 < pathModulus Γ₁)
    (h₁top : pathModulus Γ₁ ≠ ∞) (h₂ : 0 < pathModulus Γ₂) (h₂top : pathModulus Γ₂ ≠ ∞) :
    pathModulus Γ ≤ pathModulus Γ₁ * pathModulus Γ₂ / (pathModulus Γ₁ + pathModulus Γ₂) := by
  refine le_div_of_nearDiv h₁ h₁top h₂ h₂top ?_
  intro δ hδ
  have hd₀ : δ ≠ 0 := ne_of_gt hδ
  obtain ⟨ρ₁, hρ₁, hadm₁, hA⟩ := by
    have hi : pathModulus Γ₁ < pathModulus Γ₁ + δ := ENNReal.lt_add_right h₁top hd₀
    simpa only [pathModulus_apply, iInf_lt_iff, exists_prop] using hi
  obtain ⟨ρ₂, hρ₂, hadm₂, hB⟩ := by
    have hi : pathModulus Γ₂ < pathModulus Γ₂ + δ := ENNReal.lt_add_right h₂top hd₀
    simpa only [pathModulus_apply, iInf_lt_iff, exists_prop] using hi
  have hA' : ∫⁻ z, ρ₁ z ^ 2 < pathModulus Γ₁ + δ := by rw [pathModulus_apply]; exact hA
  have hB' : ∫⁻ z, ρ₂ z ^ 2 < pathModulus Γ₂ + δ := by rw [pathModulus_apply]; exact hB
  have he₁ : ∫⁻ z, E₁.indicator ρ₁ z ^ 2 ≤ ∫⁻ z, ρ₁ z ^ 2 :=
    lintegral_mono fun z => by by_cases hz : z ∈ E₁ <;> simp [hz]
  have he₂ : ∫⁻ z, E₂.indicator ρ₂ z ^ 2 ≤ ∫⁻ z, ρ₂ z ^ 2 :=
    lintegral_mono fun z => by by_cases hz : z ∈ E₂ <;> simp [hz]
  have hm₁le : pathModulus Γ₁ ≤ ∫⁻ z, E₁.indicator ρ₁ z ^ 2 :=
    pathModulus_le (hρ₁.indicator hE₁) (admissible_indicator hmaps₁ hadm₁)
  have hm₂le : pathModulus Γ₂ ≤ ∫⁻ z, E₂.indicator ρ₂ z ^ 2 :=
    pathModulus_le (hρ₂.indicator hE₂) (admissible_indicator hmaps₂ hadm₂)
  have hA₀ : 0 < ∫⁻ z, E₁.indicator ρ₁ z ^ 2 := lt_of_lt_of_le h₁ hm₁le
  have hB₀ : 0 < ∫⁻ z, E₂.indicator ρ₂ z ^ 2 := lt_of_lt_of_le h₂ hm₂le
  have hA₁ : ∫⁻ z, E₁.indicator ρ₁ z ^ 2 ≠ ∞ :=
    lt_top_iff_ne_top.1 (lt_of_lt_of_le (he₁.trans_lt hA') le_top)
  have hB₁ : ∫⁻ z, E₂.indicator ρ₂ z ^ 2 ≠ ∞ :=
    lt_top_iff_ne_top.1 (lt_of_lt_of_le (he₂.trans_lt hB') le_top)
  exact ⟨∫⁻ z, E₁.indicator ρ₁ z ^ 2, ∫⁻ z, E₂.indicator ρ₂ z ^ 2, hm₁le, he₁.trans_lt hA',
    hm₂le, he₂.trans_lt hB', pathModulus_le_div_of_admissible hcont hE₁ hE₂ hdisj hmaps₁ hmaps₂
    hres hρ₁ hρ₂ hadm₁ hadm₂ hA₀ hB₀ hA₁ hB₁ rfl rfl⟩

/-- **The serial rule.** Let `E₁`, `E₂` be disjoint measurable sets carrying the paths of `Γ₁`
and `Γ₂`. If every path of `Γ`, continuous on `[0, 1]`, has a restriction to a subinterval of
`[0, 1]` that belongs to `Γ₁` and a restriction to a subinterval that belongs to `Γ₂`, then the
extremal lengths add in series: `M(Γ₁)⁻¹ + M(Γ₂)⁻¹ ≤ M(Γ)⁻¹`, that is,
`M(Γ) ≤ M(Γ₁) M(Γ₂) / (M(Γ₁) + M(Γ₂))`. -/
theorem pathModulus_inv_add_inv_le_inv (hcont : ∀ γ ∈ Γ, ContinuousOn γ (Icc 0 1))
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂)
    (hmaps₁ : ∀ δ ∈ Γ₁, MapsTo δ (Icc 0 1) E₁) (hmaps₂ : ∀ δ ∈ Γ₂, MapsTo δ (Icc 0 1) E₂)
    (hres : ∀ γ ∈ Γ, ∃ s t s' t' : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ t' ∧ t' ≤ 1 ∧
      restrictPath γ s t ∈ Γ₁ ∧ restrictPath γ s' t' ∈ Γ₂) :
    (pathModulus Γ₁)⁻¹ + (pathModulus Γ₂)⁻¹ ≤ (pathModulus Γ)⁻¹ := by
  have hmono₁ : pathModulus Γ ≤ pathModulus Γ₁ :=
    pathModulus_le_of_restrict hcont fun γ hγ => by
      obtain ⟨s, t, s', t', hs, hst, ht, -, -, -, hmem₁, -⟩ := hres γ hγ
      exact ⟨s, t, hs, hst, ht, hmem₁⟩
  have hmono₂ : pathModulus Γ ≤ pathModulus Γ₂ :=
    pathModulus_le_of_restrict hcont fun γ hγ => by
      obtain ⟨s, t, s', t', -, -, -, hs', hst', ht', -, hmem₂⟩ := hres γ hγ
      exact ⟨s', t', hs', hst', ht', hmem₂⟩
  rcases eq_zero_or_pos (pathModulus Γ₁) with h₁ | h₁
  · have hM0 : pathModulus Γ = 0 := le_antisymm (hmono₁.trans_eq h₁) zero_le
    rw [h₁, hM0, ENNReal.inv_zero]
    exact le_top
  rcases eq_zero_or_pos (pathModulus Γ₂) with h₂ | h₂
  · have hM0 : pathModulus Γ = 0 := le_antisymm (hmono₂.trans_eq h₂) zero_le
    rw [h₂, hM0, ENNReal.inv_zero]
    exact le_top
  by_cases h₁top : pathModulus Γ₁ = ∞
  · rw [h₁top, ENNReal.inv_top, zero_add]
    exact (ENNReal.inv_le_inv).2 hmono₂
  by_cases h₂top : pathModulus Γ₂ = ∞
  · rw [h₂top, ENNReal.inv_top, add_zero]
    exact (ENNReal.inv_le_inv).2 hmono₁
  have hmain := pathModulus_le_div_of_pos_of_ne_top hcont hE₁ hE₂ hdisj hmaps₁ hmaps₂ hres
    h₁ h₁top h₂ h₂top
  rw [ENNReal.le_inv_iff_mul_le]
  calc ((pathModulus Γ₁)⁻¹ + (pathModulus Γ₂)⁻¹) * pathModulus Γ
      ≤ ((pathModulus Γ₁)⁻¹ + (pathModulus Γ₂)⁻¹) *
          (pathModulus Γ₁ * pathModulus Γ₂ / (pathModulus Γ₁ + pathModulus Γ₂)) :=
        mul_le_mul_of_nonneg_left hmain zero_le
    _ = 1 := inv_add_inv_mul_div h₁ h₁top h₂ h₂top

end Serial

end TauCeti
