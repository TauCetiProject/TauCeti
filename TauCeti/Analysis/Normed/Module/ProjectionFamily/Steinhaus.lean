/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.LpSeries
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Fubini
import TauCeti.MeasureTheory.Function.Lp.Unconditional.Product

/-!
# Projection series randomized by independent phases

Two-sided finite Steinhaus moment bounds and density of the finite sums of ranges
give unconditional reconstruction. On Bochner spaces the randomized series then
converges in the joint Lᵖ norm, with the same constants. This applies to sharp
frequency decompositions with one phase per band.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.3.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {ι Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ}

namespace ProjectionFamily

/-- Adjoining a distinguished projection to a family with two-sided finite phase
bounds costs at most its operator norm in each direction. This covers the central
projection in an inhomogeneous frequency decomposition. -/
theorem steinhausMoment_bounds_of_ne (D : ProjectionFamily ι ℂ E) {p : ℝ} (hp : 1 ≤ p)
    (j : ι) {A : ℝ≥0} {C : ℝ} (hC : ‖D.component j‖ ≤ C)
    (h : ∀ {m : ℕ} (b : Fin m → ι), Function.Injective b → (∀ i, b i ≠ j) → ∀ f,
      steinhausMoment p (fun i ↦ D.component (b i) f) ≤ A * ‖f‖ ∧
      ‖∑ i, D.component (b i) f‖ ≤ A * steinhausMoment p (fun i ↦ D.component (b i) f))
    {n : ℕ} (b : Fin n → ι) (hb : Function.Injective b) (f : E) :
    steinhausMoment p (fun i ↦ D.component (b i) f) ≤ (C + A) * ‖f‖ ∧
      ‖∑ i, D.component (b i) f‖ ≤ (C + A) * steinhausMoment p (fun i ↦ D.component (b i) f) := by
  classical
  have hc := (norm_nonneg _).trans hC
  by_cases hj : ∃ i, b i = j
  swap
  · have H := h b hb (not_exists.mp hj) f
    exact ⟨H.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (norm_nonneg _)),
      H.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (steinhausMoment_nonneg _))⟩
  obtain ⟨i, rfl⟩ := hj
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let x (k) := D.component (b k) f
    let e := i.succAboveEmb
    have H := h (b ∘ e) (hb.comp e.injective)
      (fun k he ↦ i.succAbove_ne k (hb he)) f
    have hs : Pi.single i (x i) + Function.extend e (x ∘ e) 0 = x := by
      funext k
      by_cases hk : k = i
      · subst k
        have hne : i ∉ Set.range e := by simp [e]
        rw [Pi.add_apply, Pi.single_eq_same, Function.extend_apply' _ _ _ hne,
          Pi.zero_apply, add_zero]
      have hk' : k ∈ Set.range e := by simpa [e] using hk
      obtain ⟨l, rfl⟩ := hk'
      rw [Pi.add_apply, Pi.single_eq_of_ne hk, e.injective.extend_apply, zero_add]
      rfl
    have ht := steinhausMoment_add_le hp (Pi.single i (x i)) (Function.extend e (x ∘ e) 0)
    rw [hs, steinhausMoment_single (zero_lt_one.trans_le hp), steinhausMoment_extend_zero] at ht
    have hle (y) := (D.component (b i)).le_of_opNorm_le_of_le hC (le_refl ‖y‖)
    have hlow : ‖x i‖ ≤ C * ‖x i‖ := by simpa [x] using hle (x i)
    rw [Fin.sum_univ_succAbove _ i, add_mul, add_mul]
    exact ⟨ht.trans (add_le_add (hle f) H.1), (norm_add_le _ _).trans (add_le_add
      (hlow.trans (mul_le_mul_of_nonneg_left (norm_le_steinhausMoment hp x i) hc))
      (H.2.trans (mul_le_mul_of_nonneg_left
        (steinhausMoment_comp_embedding_le hp x e) A.coe_nonneg)))⟩

variable [Fact (1 ≤ ENNReal.ofReal p)]

/-- A dense projection family with two-sided finite phase estimates reconstructs
unconditionally, and its randomized expansion satisfies the same bounds in Lᵖ. -/
theorem unconditional_and_exists_hasSum_of_steinhausMoment_bounds [CompleteSpace E]
    (D : ProjectionFamily ι ℂ E) (hd : Dense D.finiteSumsOfRanges)
    {A B : ℝ≥0}
    (h : ∀ {n : ℕ} (b : Fin n → ι), Function.Injective b → ∀ f,
      steinhausMoment p (fun i ↦ D.component (b i) f) ≤ A * ‖f‖ ∧
      ‖∑ i, D.component (b i) f‖ ≤ B * steinhausMoment p (fun i ↦ D.component (b i) f))
    {r : ι → Ω → Circle} (hr : IndependentPhases ν r)
    {a : ι → Lp ℂ (.ofReal p) ν} (hae : ∀ i, ⇑(a i) =ᵐ[ν] fun ω ↦ (r i ω : ℂ)) :
    D.Unconditional ∧ ∀ f, ∃ g : Lp E (.ofReal p) ν,
      HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton ℂ (D.component i f)).compLp (a i)) g ∧
        ‖g‖ ≤ A * ‖f‖ ∧ ‖f‖ ≤ B * ‖g‖ := by
  have : IsProbabilityMeasure ν := hr.independent.isProbabilityMeasure
  let M (s : Finset ι) (f : E) :=
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (D.component i f)).compLp (a i)‖
  have hb (s : Finset ι) (f) : M s f ≤ A * ‖f‖ ∧ ‖D.partialSum s f‖ ≤ B * M s f := by
    let e := s.equivFin
    have hinj := Subtype.val_injective.comp e.symm.injective
    unfold M
    rw [hr.norm_sum_compLp_toSpanSingleton hae (fun i ↦ D.component i f) s e,
      D.partialSum_apply, ← Finset.sum_coe_sort s (fun i ↦ D.component i f),
      ← e.symm.sum_comp (fun i ↦ D.component i.val f)]
    exact h _ hinj f
  have hu := D.unconditional_of_dense_of_two_sided_bound hd
    (fun s f ↦ (hb s f).1) (fun s f ↦ (hb s f).2)
  refine ⟨hu, fun f ↦ ?_⟩
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) (.ofReal p) ν := memLp_const _
  have ha (i) : ∀ᵐ ω ∂ν, ‖a i ω‖ ≤ ‖h1.toLp _ ω‖ := by
    filter_upwards [hae i, h1.coeFn_toLp] with ω hi hω
    rw [hi, hω]
    simp
  exact hu.exists_hasSum_compLp_toSpanSingleton
    (l := atTop) (G := h1.toLp _) (A := B) (B := A) (fun s ↦ s) tendsto_id a ha f
    (fun s ↦ (hb s f).1) (fun s ↦ (hb s f).2)

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The phase-weighted projection series converges over finite subsets in the
joint Lᵖ norm and its limit controls the input norm in both directions. -/
def HasPhaseSeriesBounds {q : ℝ≥0∞} [Fact (1 ≤ q)] (D : ProjectionFamily ι ℂ (Lp X q μ))
    (ν : Measure Ω) (r : ι → Ω → Circle) (A B : ℝ≥0) : Prop :=
  ∀ f, ∃ g : Lp X q (ν.prod μ),
    Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × α ↦
      (∑ i ∈ s, (r i z.1 : ℂ) • D.component i f z.2) - g z)
      q (ν.prod μ)) atTop (𝓝 0) ∧
    ‖g‖ ≤ A * ‖f‖ ∧ ‖f‖ ≤ B * ‖g‖

/-- Characterization of the phase series bounds by convergence and the two norm inequalities. -/
theorem hasPhaseSeriesBounds_iff {q : ℝ≥0∞} [Fact (1 ≤ q)] (D : ProjectionFamily ι ℂ (Lp X q μ))
    {ν : Measure Ω} {r : ι → Ω → Circle} {A B : ℝ≥0} :
    D.HasPhaseSeriesBounds ν r A B ↔
      ∀ f, ∃ g : Lp X q (ν.prod μ),
        Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × α ↦
          (∑ i ∈ s, (r i z.1 : ℂ) • D.component i f z.2) - g z)
          q (ν.prod μ)) atTop (𝓝 0) ∧
        ‖g‖ ≤ A * ‖f‖ ∧ ‖f‖ ≤ B * ‖g‖ := Iff.rfl

/-- Finite Steinhaus analysis and synthesis bounds imply unconditional reconstruction
and the two-sided product-space estimate for every realization of independent phases. -/
theorem unconditional_and_hasPhaseSeriesBounds_of_steinhausMoment_bounds
    [SigmaFinite μ] [CompleteSpace X]
    (D : ProjectionFamily ι ℂ (Lp X (.ofReal p) μ)) (hd : Dense D.finiteSumsOfRanges)
    {A B : ℝ≥0}
    (h : ∀ {n : ℕ} (b : Fin n → ι), Function.Injective b → ∀ f,
      steinhausMoment p (fun i ↦ D.component (b i) f) ≤ A * ‖f‖ ∧
      ‖∑ i, D.component (b i) f‖ ≤ B * steinhausMoment p (fun i ↦ D.component (b i) f))
    {r : ι → Ω → Circle} (hr : IndependentPhases ν r) :
    D.Unconditional ∧ D.HasPhaseSeriesBounds ν r A B := by
  have hm (i) := hr.memLp_comp i (f := fun z ↦ (z : ℂ)) (by fun_prop) (.ofReal p)
  let a (i : ι) : Lp ℂ (.ofReal p) ν := (hm i).toLp _
  have hae (i) : ⇑(a i) =ᵐ[ν] fun ω ↦ (r i ω : ℂ) := (hm i).coeFn_toLp
  have H := D.unconditional_and_exists_hasSum_of_steinhausMoment_bounds
    (p := p) (A := A) (B := B) (a := a) hd h hr hae
  refine ⟨H.1, D.hasPhaseSeriesBounds_iff.mpr fun f ↦ ?_⟩
  obtain ⟨G, hG, hU, hL⟩ := H.2 f
  have ht := HasSum.tendsto_eLpNorm_sum_smul_sub_curryEquiv_symm
    (𝕜 := ℂ) (a := a) (f := fun i ↦ D.component i f) (g := G)
    (r := fun i ω ↦ (r i ω : ℂ)) hG ENNReal.ofReal_ne_top hae
  let L := (Lp.curryEquiv ℂ X ν μ (p := .ofReal p) ENNReal.ofReal_ne_top).symm
  exact ⟨L G, ht, (L.norm_map G).trans_le hU,
    hL.trans_eq (congrArg (B.val * ·) (L.norm_map G).symm)⟩

end ProjectionFamily
end TauCeti
