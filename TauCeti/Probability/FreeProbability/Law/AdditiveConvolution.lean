/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Law.Realization
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Free additive convolution of compactly supported measures

For compactly supported probability measures `μ` and `ν` on `ℝ`, the **free additive
convolution** `μ ⊞ ν` is the law of `a + b`, where `a` and `b` are freely independent selfadjoint
elements of a C⋆-algebra with a state, with laws `μ` and `ν`. Such elements exist, as the
coordinate functions in a reduced free product of commutative C⋆-algebras, and the law of
`a + b` depends only on `μ` and `ν`, because freeness determines the joint distribution of `a` and
`b` from their individual moments.

This file defines `μ ⊞ ν` as `MeasureTheory.Measure.freeConv μ ν` and proves the basic laws of
the operation: it is again a compactly supported probability measure, with support in
`[α + γ, β + δ]` when `μ` and `ν` are supported in `[α, β]` and `[γ, δ]`; it is commutative and
associative; the point mass `δ_c` acts as the translation by `c`, so that `δ₀` is the identity;
and it commutes with dilations and translations. The free convolution powers `μ^{⊞N}` are the
laws of sums of `N` free copies of `μ`. The characterizing theorem
`TauCeti.IsFreelyIndependentElements.law_add` computes the law of a sum of two free selfadjoint
elements in any C⋆-probability space.

## Main declarations

* `MeasureTheory.Measure.freeConv`: the free additive convolution `μ ⊞ ν`.
* `TauCeti.IsFreelyIndependentElements.law_add`: `μ_{a + b} = μ_a ⊞ μ_b` for free selfadjoint
  `a` and `b`.
* `MeasureTheory.Measure.freeConv_comm`, `MeasureTheory.Measure.freeConv_assoc`: commutativity
  and associativity.
* `MeasureTheory.Measure.freeConv_dirac`: `μ ⊞ δ_c` is the translate of `μ` by `c`.
* `MeasureTheory.Measure.map_freeConv_const_mul`: compatibility with dilations.
* `MeasureTheory.Measure.support_freeConv_subset_Icc`: the support bound.
* `MeasureTheory.Measure.freeConvPow`: the free convolution powers `μ^{⊞N}`, with
  `TauCeti.IsFreelyIndependentElements.law_sum`: the law of a sum of `N` free selfadjoint
  elements with common law `μ` is `μ^{⊞N}`.

## Implementation notes

`freeConv μ ν` is chosen among the laws of `a + b` over free realizations of `μ` and `ν` on
C⋆-algebras in `Type`. When `μ` or `ν` is not a compactly supported probability measure there is
no such realization, and `freeConv μ ν = 0` by convention (`freeConv_of_not`, with the one-sided
forms `freeConv_of_not_left` and `freeConv_of_not_right`). No notation is introduced, since `⊞`
already denotes biproducts in Mathlib.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 12.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, §3.1.
-/

public section

noncomputable section

open MeasureTheory TauCeti PositiveLinearMap
open scoped ComplexOrder

namespace MeasureTheory.Measure

open Classical in
/-- The **free additive convolution** `μ ⊞ ν` of compactly supported probability measures `μ`
and `ν` on `ℝ`: the law `μ_{a + b}` of the sum of freely independent selfadjoint elements `a` and
`b` of a C⋆-algebra with a state, with laws `μ_a = μ` and `μ_b = ν`. Such elements exist
(`TauCeti.exists_isFreelyIndependentElements_law_eq`), and `μ_{a + b}` does not depend on their
choice (`TauCeti.IsFreelyIndependentElements.law_add`). If `μ` or `ν` is not a compactly
supported probability measure, `freeConv μ ν = 0` (`freeConv_of_not`). -/
def freeConv (μ ν : Measure ℝ) : Measure ℝ :=
  if h : ∃ ρ : Measure ℝ, ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A)
      (_ : StarOrderedRing A) (φ : A →ₚ[ℂ] ℂ) (a : Fin 2 → A), φ 1 = 1 ∧
        (∀ i, IsSelfAdjoint (a i)) ∧ IsFreelyIndependentElements φ.toLinearMap a ∧
          law φ (a 0) = μ ∧ law φ (a 1) = ν ∧ law φ (a 0 + a 1) = ρ then
    h.choose
  else 0

/-- The law of the sum of a free pair of selfadjoint elements is the free convolution of their
laws. This is `TauCeti.IsFreelyIndependentElements.law_add` for the family `a` itself. -/
private theorem freeConv_law_law {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} (hφ : φ 1 = 1) {a : Fin 2 → A}
    (ha : ∀ i, IsSelfAdjoint (a i)) (h : IsFreelyIndependentElements φ.toLinearMap a) :
    (law φ (a 0)).freeConv (law φ (a 1)) = law φ (a 0 + a 1) := by
  have := fun i => isProbabilityMeasure_law φ hφ (ha i)
  obtain ⟨B, _, _, _, ψ, b, hψ, hb, hfb, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq (fun i => law φ (a i))
      fun i => isCompact_support_law φ (a i)
  rw [freeConv]
  split_ifs with hex
  swap
  · exact (hex ⟨_, B, _, _, _, ψ, b, hψ, hb, hfb, hlaw 0, hlaw 1, rfl⟩).elim
  obtain ⟨C, _, _, _, ω, c, hω, hc, hfc, h0, h1, hρ⟩ := hex.choose_spec
  rw [← hρ]
  have hlaw' (i : Fin 2) : law ω (c i) = law φ (a i) := by
    fin_cases i
    · exact h0
    · exact h1
  have hc' : FreeAlgebra.lift ℂ c (FreeAlgebra.ι ℂ 0 + FreeAlgebra.ι ℂ 1) = c 0 + c 1 := by
    simp
  have ha' : FreeAlgebra.lift ℂ a (FreeAlgebra.ι ℂ 0 + FreeAlgebra.ι ℂ 1) = a 0 + a 1 := by
    simp
  have key := hfc.law_lift_eq_law_lift h hω hφ hc ha hlaw'
    (p := FreeAlgebra.ι ℂ 0 + FreeAlgebra.ι ℂ 1) (hc' ▸ (hc 0).add (hc 1))
    (ha' ▸ (ha 0).add (ha 1))
  rwa [hc', ha'] at key

end MeasureTheory.Measure

namespace TauCeti.IsFreelyIndependentElements

/-- **The law of a sum of free elements is the free convolution of their laws.** If `c i` and
`c j`, for `i ≠ j`, are selfadjoint members of a freely independent family for a state `φ` on a
C⋆-algebra, then `μ_{c i + c j} = μ_{c i} ⊞ μ_{c j}`. -/
theorem law_add {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {c : ι → A} (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1)
    {i j : ι} (hij : i ≠ j) (hi : IsSelfAdjoint (c i)) (hj : IsSelfAdjoint (c j)) :
    law φ (c i + c j) = (law φ (c i)).freeConv (law φ (c j)) := by
  have he : Function.Injective ![i, j] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [hij.symm]
  have ha (k : Fin 2) : IsSelfAdjoint ((c ∘ ![i, j]) k) := by
    fin_cases k
    · exact hi
    · exact hj
  simpa using (Measure.freeConv_law_law hφ ha (h.comp he)).symm

end TauCeti.IsFreelyIndependentElements

namespace MeasureTheory.Measure

/-- A free pair realizing two compactly supported probability measures, with spectra in their
supports. -/
private theorem exists_pair (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (φ : A →ₚ[ℂ] ℂ) (a : Fin 2 → A), φ 1 = 1 ∧ (∀ i, IsSelfAdjoint (a i)) ∧
        IsFreelyIndependentElements φ.toLinearMap a ∧ law φ (a 0) = μ ∧ law φ (a 1) = ν ∧
          spectrum ℝ (a 0) ⊆ μ.support ∧ spectrum ℝ (a 1) ⊆ ν.support := by
  have : ∀ i, IsProbabilityMeasure (![μ, ν] i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, hlaw, hspec⟩ :=
    exists_isFreelyIndependentElements_law_eq ![μ, ν] (Fin.forall_fin_two.2 ⟨hμ, hν⟩)
  exact ⟨A, _, _, _, φ, a, hφ, ha, hfree, hlaw 0, hlaw 1, hspec 0, hspec 1⟩

/-- `freeConv μ ν` is the zero measure unless `μ` and `ν` are both compactly supported
probability measures. -/
theorem freeConv_of_not {μ ν : Measure ℝ}
    (h : ¬(IsProbabilityMeasure μ ∧ IsCompact μ.support ∧ IsProbabilityMeasure ν ∧
      IsCompact ν.support)) :
    μ.freeConv ν = 0 := by
  rw [freeConv, dite_eq_right]
  rintro ⟨ρ, A, _, _, _, φ, a, hφ, ha, -, rfl, rfl, -⟩
  exact h ⟨isProbabilityMeasure_law φ hφ (ha 0), isCompact_support_law φ (a 0),
    isProbabilityMeasure_law φ hφ (ha 1), isCompact_support_law φ (a 1)⟩

/-- `freeConv μ ν` is the zero measure unless `μ` is a compactly supported probability
measure. -/
theorem freeConv_of_not_left {μ ν : Measure ℝ}
    (h : ¬(IsProbabilityMeasure μ ∧ IsCompact μ.support)) : μ.freeConv ν = 0 :=
  freeConv_of_not fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩

/-- `freeConv μ ν` is the zero measure unless `ν` is a compactly supported probability
measure. -/
theorem freeConv_of_not_right {μ ν : Measure ℝ}
    (h : ¬(IsProbabilityMeasure ν ∧ IsCompact ν.support)) : μ.freeConv ν = 0 :=
  freeConv_of_not fun ⟨_, _, hν⟩ => h hν

/-- The free convolution with the zero measure is zero. -/
@[simp]
theorem zero_freeConv (ν : Measure ℝ) : (0 : Measure ℝ).freeConv ν = 0 :=
  freeConv_of_not_left fun h => by simpa using h.1.measure_univ

/-- The free convolution with the zero measure is zero. -/
@[simp]
theorem freeConv_zero (μ : Measure ℝ) : μ.freeConv 0 = 0 :=
  freeConv_of_not_right fun h => by simpa using h.1.measure_univ

/-- The free convolution of compactly supported probability measures is a probability
measure. -/
theorem isProbabilityMeasure_freeConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    IsProbabilityMeasure (μ.freeConv ν) := by
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, -⟩ := exists_pair μ ν hμ hν
  rw [freeConv_law_law hφ ha hfree]
  exact isProbabilityMeasure_law φ hφ ((ha 0).add (ha 1))

/-- The free convolution of two measures has compact support. -/
theorem isCompact_support_freeConv (μ ν : Measure ℝ) : IsCompact (μ.freeConv ν).support := by
  by_cases h : IsProbabilityMeasure μ ∧ IsCompact μ.support ∧ IsProbabilityMeasure ν ∧
      IsCompact ν.support
  · obtain ⟨_, hμ, _, hν⟩ := h
    obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, -⟩ := exists_pair μ ν hμ hν
    rw [freeConv_law_law hφ ha hfree]
    exact isCompact_support_law φ _
  · simp [freeConv_of_not h]

/-- **Support bound.** If `μ` is supported in `[α, β]` and `ν` in `[γ, δ]`, then `μ ⊞ ν` is
supported in `[α + γ, β + δ]`. -/
theorem support_freeConv_subset_Icc {μ ν : Measure ℝ} {α β γ δ : ℝ}
    (hμ : μ.support ⊆ Set.Icc α β) (hν : ν.support ⊆ Set.Icc γ δ) :
    (μ.freeConv ν).support ⊆ Set.Icc (α + γ) (β + δ) := by
  by_cases h : IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν
  swap
  · rcases not_and_or.1 h with h | h
    · simp [freeConv_of_not_left fun h' => h h'.1]
    · simp [freeConv_of_not_right fun h' => h h'.1]
  obtain ⟨_, _⟩ := h
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, h0, h1⟩ :=
    exists_pair _ _ (isCompact_Icc.of_isClosed_subset isClosed_support hμ)
      (isCompact_Icc.of_isClosed_subset isClosed_support hν)
  rw [freeConv_law_law hφ ha hfree]
  refine (support_law_subset_spectrum φ _).trans fun x hx => ?_
  have h0 := h0.trans hμ
  have h1 := h1.trans hν
  have hl : algebraMap ℝ A (α + γ) ≤ a 0 + a 1 := by
    rw [map_add]
    exact add_le_add ((algebraMap_le_iff_le_spectrum (ha 0)).2 fun y hy => (h0 hy).1)
      ((algebraMap_le_iff_le_spectrum (ha 1)).2 fun y hy => (h1 hy).1)
  have hu : a 0 + a 1 ≤ algebraMap ℝ A (β + δ) := by
    rw [map_add]
    exact add_le_add ((le_algebraMap_iff_spectrum_le (ha 0)).2 fun y hy => (h0 hy).2)
      ((le_algebraMap_iff_spectrum_le (ha 1)).2 fun y hy => (h1 hy).2)
  exact ⟨(algebraMap_le_iff_le_spectrum ((ha 0).add (ha 1))).1 hl x hx,
    (le_algebraMap_iff_spectrum_le ((ha 0).add (ha 1))).1 hu x hx⟩

/-- Free convolution is commutative. -/
theorem freeConv_comm (μ ν : Measure ℝ) : μ.freeConv ν = ν.freeConv μ := by
  by_cases h : IsProbabilityMeasure μ ∧ IsCompact μ.support ∧ IsProbabilityMeasure ν ∧
      IsCompact ν.support
  · obtain ⟨_, hμ, _, hν⟩ := h
    obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, -⟩ := exists_pair μ ν hμ hν
    rw [freeConv_law_law hφ ha hfree, ← hfree.law_add hφ one_ne_zero (ha 1) (ha 0), add_comm]
  · rw [freeConv_of_not h, freeConv_of_not fun ⟨h1, h2, h3, h4⟩ => h ⟨h3, h4, h1, h2⟩]

/-- Free convolution is associative. -/
theorem freeConv_assoc (μ ν ρ : Measure ℝ) :
    (μ.freeConv ν).freeConv ρ = μ.freeConv (ν.freeConv ρ) := by
  by_cases hμ : IsProbabilityMeasure μ ∧ IsCompact μ.support
  swap
  · rw [freeConv_of_not_left (ν := ν) hμ, zero_freeConv, freeConv_of_not_left hμ]
  by_cases hν : IsProbabilityMeasure ν ∧ IsCompact ν.support
  swap
  · rw [freeConv_of_not_right (μ := μ) hν, zero_freeConv, freeConv_of_not_left (ν := ρ) hν,
      freeConv_zero]
  by_cases hρ : IsProbabilityMeasure ρ ∧ IsCompact ρ.support
  swap
  · rw [freeConv_of_not_right hρ, freeConv_of_not_right (μ := ν) hρ, freeConv_zero]
  obtain ⟨_, hμ⟩ := hμ
  obtain ⟨_, hν⟩ := hν
  obtain ⟨_, hρ⟩ := hρ
  have : ∀ i, IsProbabilityMeasure (![μ, ν, ρ] i) := by
    intro i
    fin_cases i <;> assumption
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq ![μ, ν, ρ] (by intro i; fin_cases i <;> assumption)
  -- Grouping the three free elements as `{0, 1}, {2}` and as `{0}, {1, 2}` gives free pairs.
  have hmem (g : Fin 3 → Fin 2) (i : Fin 3) : a i ∈ Algebra.adjoin ℂ (a '' (g ⁻¹' {g i})) :=
    Algebra.subset_adjoin ⟨i, rfl, rfl⟩
  have hl : IsFreelyIndependentElements φ.toLinearMap ![a 0 + a 1, a 2] := by
    refine hfree.of_mem_adjoin_image_fiber hφ ![0, 0, 1] fun k => ?_
    fin_cases k
    · exact add_mem (hmem ![0, 0, 1] 0) (hmem ![0, 0, 1] 1)
    · exact hmem ![0, 0, 1] 2
  have hr : IsFreelyIndependentElements φ.toLinearMap ![a 0, a 1 + a 2] := by
    refine hfree.of_mem_adjoin_image_fiber hφ ![0, 1, 1] fun k => ?_
    fin_cases k
    · exact hmem ![0, 1, 1] 0
    · exact add_mem (hmem ![0, 1, 1] 1) (hmem ![0, 1, 1] 2)
  have h01 := hfree.law_add hφ (by decide : (0 : Fin 3) ≠ 1) (ha 0) (ha 1)
  have h12 := hfree.law_add hφ (by decide : (1 : Fin 3) ≠ 2) (ha 1) (ha 2)
  have hl' := hl.law_add hφ (by decide : (0 : Fin 2) ≠ 1) ((ha 0).add (ha 1)) (ha 2)
  have hr' := hr.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (ha 0) ((ha 1).add (ha 2))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl' hr'
  have h0 : law φ (a 0) = μ := hlaw 0
  have h1 : law φ (a 1) = ν := hlaw 1
  have h2 : law φ (a 2) = ρ := hlaw 2
  rw [← h0, ← h1, ← h2, ← h01, ← h12, ← hl', ← hr', add_assoc]

/-- The free convolution with a point mass `δ_c` is the translation by `c`. -/
theorem freeConv_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (c : ℝ) : μ.freeConv (dirac c) = μ.map (· + c) := by
  obtain ⟨A, _, _, _, φ, a, hφ, ha, -, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq (fun _ : Unit => μ) fun _ => hμ
  have hc : IsSelfAdjoint (algebraMap ℝ A c) := IsSelfAdjoint.algebraMap A (IsSelfAdjoint.all c)
  -- A scalar is free from any element.
  have hfree : IsFreelyIndependentElements φ.toLinearMap ![a (), algebraMap ℝ A c] := by
    refine (isFreelyIndependentElements_domRestrict_iff (s := {0}) hφ fun i hi => ?_).1
      (isFreelyIndependentElements_of_subsingleton _ _)
    fin_cases i
    · exact absurd rfl hi
    · exact ⟨c, by simp [IsScalarTower.algebraMap_apply ℝ ℂ A, Complex.coe_algebraMap]⟩
  have hdirac : law φ (algebraMap ℝ A c) = dirac c := by
    simpa [map_const, hlaw] using law_smul_add_algebraMap φ (ha ()) 0 c
  have htrans : law φ (a () + algebraMap ℝ A c) = μ.map (· + c) := by
    simpa [hlaw] using law_smul_add_algebraMap φ (ha ()) 1 c
  simpa [hlaw, hdirac, htrans] using
    (hfree.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (ha ()) hc).symm

/-- The free convolution of a point mass `δ_c` with `μ` is the translation of `μ` by `c`. -/
theorem dirac_freeConv (c : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) : (dirac c).freeConv μ = μ.map (c + ·) := by
  rw [freeConv_comm, freeConv_dirac μ hμ c]
  simp_rw [add_comm _ c]

/-- `δ₀` is a right identity for free convolution of compactly supported probability
measures. -/
@[simp]
theorem freeConv_dirac_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    μ.freeConv (dirac 0) = μ := by
  simp [freeConv_dirac μ hμ 0]

/-- `δ₀` is a left identity for free convolution of compactly supported probability measures. -/
@[simp]
theorem dirac_zero_freeConv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    (dirac 0).freeConv μ = μ := by
  rw [freeConv_comm, freeConv_dirac_zero μ hμ]

/-- The free convolution of two point masses is the point mass at the sum. -/
@[simp]
theorem dirac_freeConv_dirac (x y : ℝ) : (dirac x).freeConv (dirac y) = dirac (x + y) := by
  have hx : IsCompact (dirac x).support := by
    rw [support_dirac, closure_singleton]
    exact isCompact_singleton
  rw [freeConv_dirac _ hx y, map_dirac' (measurable_add_const y)]

/-- Free convolution commutes with dilations: `(μ ⊞ ν) ∘ (r ·)⁻¹ = μ ∘ (r ·)⁻¹ ⊞ ν ∘ (r ·)⁻¹`. -/
theorem map_freeConv_const_mul (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (r : ℝ) :
    (μ.freeConv ν).map (r * ·) = (μ.map (r * ·)).freeConv (ν.map (r * ·)) := by
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, -⟩ := exists_pair μ ν hμ hν
  have hsmul (i : Fin 2) : law φ (r • a i) = (law φ (a i)).map (r * ·) := by
    simpa using law_smul_add_algebraMap φ (ha i) r 0
  have hra (i : Fin 2) : IsSelfAdjoint (r • a i) := (IsSelfAdjoint.all r).smul (ha i)
  have hrfree : IsFreelyIndependentElements φ.toLinearMap fun i => r • a i :=
    (isFreelyIndependentElements_iff.1 hfree).isFreelyIndependentElements_of_mem fun i => by
      rw [← Complex.coe_smul]
      exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ (a i)) _
  rw [← hfree.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (ha 0) (ha 1), ← hsmul, ← hsmul,
    ← hrfree.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (hra 0) (hra 1), ← smul_add]
  simpa using (law_smul_add_algebraMap φ ((ha 0).add (ha 1)) r 0).symm

/-- Free convolution commutes with translations: translating `μ ⊞ ν` by `c` is the free
convolution of the translate of `μ` with `ν`. -/
theorem map_freeConv_add_const (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (c : ℝ) :
    (μ.freeConv ν).map (· + c) = (μ.map (· + c)).freeConv ν := by
  have := isProbabilityMeasure_freeConv hμ hν
  rw [← freeConv_dirac _ (isCompact_support_freeConv μ ν), ← freeConv_dirac μ hμ, freeConv_assoc,
    freeConv_assoc, freeConv_comm ν]

/-! ### Free convolution powers -/

/-- The **free convolution power** `μ^{⊞N}` of a measure `μ` on `ℝ`: the point mass `δ₀` for
`N = 0`, and `μ^{⊞N} ⊞ μ` for `N + 1`. For a compactly supported probability measure `μ` it is
the law of the sum of `N` freely independent selfadjoint elements with law `μ`
(`TauCeti.IsFreelyIndependentElements.law_sum`). -/
def freeConvPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => dirac 0
  | N + 1 => (freeConvPow μ N).freeConv μ

/-- The free convolution power `μ^{⊞0}` is the point mass `δ₀`. -/
@[simp]
theorem freeConvPow_zero (μ : Measure ℝ) : μ.freeConvPow 0 = dirac 0 := by
  rw [freeConvPow]

/-- The free convolution power `μ^{⊞(N + 1)}` is `μ^{⊞N} ⊞ μ`. -/
theorem freeConvPow_succ (μ : Measure ℝ) (N : ℕ) :
    μ.freeConvPow (N + 1) = (μ.freeConvPow N).freeConv μ := by
  rw [freeConvPow]

/-- Every free convolution power has compact support. -/
theorem isCompact_support_freeConvPow (μ : Measure ℝ) (N : ℕ) :
    IsCompact (μ.freeConvPow N).support := by
  cases N with
  | zero =>
    rw [freeConvPow_zero, support_dirac, closure_singleton]
    exact isCompact_singleton
  | succ N =>
    rw [freeConvPow_succ]
    exact isCompact_support_freeConv _ _

/-- The free convolution powers of a compactly supported probability measure are probability
measures. -/
theorem isProbabilityMeasure_freeConvPow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (N : ℕ) : IsProbabilityMeasure (μ.freeConvPow N) := by
  induction N with
  | zero =>
    rw [freeConvPow_zero]
    infer_instance
  | succ N ih =>
    rw [freeConvPow_succ]
    exact isProbabilityMeasure_freeConv (isCompact_support_freeConvPow μ N) hμ

/-- The first free convolution power of a compactly supported probability measure is the measure
itself. -/
@[simp]
theorem freeConvPow_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    μ.freeConvPow 1 = μ := by
  rw [freeConvPow_succ, freeConvPow_zero, dirac_zero_freeConv μ hμ]

/-- The free convolution powers of a point mass are point masses: `δ_c^{⊞N} = δ_{N c}`. -/
@[simp]
theorem freeConvPow_dirac (c : ℝ) (N : ℕ) : (dirac c).freeConvPow N = dirac (N * c) := by
  induction N with
  | zero => simp
  | succ N ih => rw [freeConvPow_succ, ih, dirac_freeConv_dirac, Nat.cast_succ, add_one_mul]

/-- The positive free convolution powers of the zero measure vanish. -/
@[simp]
theorem zero_freeConvPow_succ (N : ℕ) : (0 : Measure ℝ).freeConvPow (N + 1) = 0 := by
  rw [freeConvPow_succ, freeConv_zero]

/-- Free convolution powers add exponents: `μ^{⊞(M + N)} = μ^{⊞M} ⊞ μ^{⊞N}`. When `μ` is not a
compactly supported probability measure, both sides are `δ₀` for `M + N = 0` and `0` otherwise. -/
theorem freeConvPow_add (μ : Measure ℝ) (M N : ℕ) :
    μ.freeConvPow (M + N) = (μ.freeConvPow M).freeConv (μ.freeConvPow N) := by
  induction N with
  | zero =>
    rw [add_zero, freeConvPow_zero]
    cases M with
    | zero => rw [freeConvPow_zero, dirac_freeConv_dirac, add_zero]
    | succ M =>
      by_cases hμ : IsProbabilityMeasure μ ∧ IsCompact μ.support
      · obtain ⟨_, hμ⟩ := hμ
        have := isProbabilityMeasure_freeConvPow hμ (M + 1)
        exact (freeConv_dirac_zero _ (isCompact_support_freeConvPow μ _)).symm
      · rw [freeConvPow_succ, freeConv_of_not_right hμ, zero_freeConv]
  | succ N ih => rw [← add_assoc, freeConvPow_succ, ih, freeConvPow_succ, freeConv_assoc]

end MeasureTheory.Measure

namespace TauCeti.IsFreelyIndependentElements

open Finset

/-- **The law of a sum of identically distributed free elements is a free convolution power.**
If the members `c i`, `i ∈ T`, of a freely independent family for a state `φ` on a C⋆-algebra are
selfadjoint with common law `μ`, then `μ_{∑ i ∈ T, c i} = μ^{⊞#T}`. -/
theorem law_sum {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {c : ι → A} (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1)
    {μ : Measure ℝ} {T : Finset ι} (hc : ∀ i ∈ T, IsSelfAdjoint (c i))
    (hlaw : ∀ i ∈ T, law φ (c i) = μ) :
    law φ (∑ i ∈ T, c i) = μ.freeConvPow #T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    -- The law of `0` is `δ₀`.
    have := isProbabilityMeasure_law φ hφ (IsSelfAdjoint.zero A)
    simpa [Measure.map_const] using law_smul_add_algebraMap φ (IsSelfAdjoint.zero A) 0 0
  | insert k T hk ih =>
    have hT : ∀ i ∈ T, IsSelfAdjoint (c i) := fun i hi => hc i (mem_insert_of_mem hi)
    -- Grouping the members indexed by `T` against `c k` gives a free pair.
    have hpair : IsFreelyIndependentElements φ.toLinearMap ![∑ i ∈ T, c i, c k] := by
      refine h.of_mem_adjoin_image_fiber hφ (fun i => if i ∈ T then 0 else 1) fun j => ?_
      fin_cases j
      · exact sum_mem fun i hi => Algebra.subset_adjoin ⟨i, by simp [hi], rfl⟩
      · exact Algebra.subset_adjoin ⟨k, by simp [hk], rfl⟩
    have hsum := hpair.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (isSelfAdjoint_sum T hT)
      (hc k (mem_insert_self k T))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    rw [sum_insert hk, card_insert_of_notMem hk, Measure.freeConvPow_succ, add_comm, hsum,
      ih (fun i hi => hc i (mem_insert_of_mem hi)) fun i hi => hlaw i (mem_insert_of_mem hi),
      hlaw k (mem_insert_self k T)]

end TauCeti.IsFreelyIndependentElements
