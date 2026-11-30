/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Frozen

/-!
# Checks for row codes and frozen tilings

Write `M₁`, `M₂`, `M₃` (`frozen 0`, `frozen 1`, `frozen 2`) for the tilings by a single type of
lozenge, and `M_ε` for the row tiling of `ε : ℤ → Bool`.

* `rowCode` sends `M₁` to the constant `true` and both `M₂` and `M₃` to the constant `false`, so it
  is not injective on plane tilings; `Φ₂` contains `M₃` but not `M₂` (`rowCode_frozen_zero`,
  `rowCode_frozen_one`, `rowCode_frozen_two`, `frozen_two_mem_typeTwoFreeTilings`,
  `frozen_one_notMem_typeTwoFreeTilings`, `not_injOn_rowCode`).
* Shift direction: for `ε = 1_{[0,∞)}`, `e₁ +ᵥ M_ε = M_{1_{[1,∞)}}`, whose code `1_{[1,∞)}` is
  `σ ε = (x ↦ ε (x − 1))` (`vadd_rowTiling_step`, `rowCode_vadd_rowTiling_step`).
* The row tiling `M_ε` with `ε = 1_{[0,∞)}` lies in `Φ₂` and its point mass is lozenge Gibbs, but
  it is not translation-invariant: Gibbs measures concentrated on `Φ₂` need not be invariant
  (`isLozengeGibbs_dirac_rowTiling_step`, `not_vaddInvariantMeasure_dirac_rowTiling_step`).
* `2δ_{M₃}` satisfies the cylinder identities and is carried by plane tilings, but it has mass `2`,
  so it is not lozenge Gibbs: the probability clause is needed (`cylinder_two_smul_dirac_frozen`,
  `not_isLozengeGibbs_two_smul_dirac_frozen`).
* The three frozen tilings are fixed by every translation, and their point masses are invariant
  lozenge Gibbs measures, since their completion sets are singletons (`vadd_frozen`,
  `dirac_frozen_mem_lozengeGibbsInvariant`); so is the average `(δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3`
  (`frozenAverage_mem_lozengeGibbsInvariant`), which is not ergodic: the invariant event `{M₁}`
  has mass `1/3` (`not_ergodicVAdd_frozenAverage`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.LozengeFrozen

/-- The frozen tiling by lozenges of the single type `k + 1`: all edges of direction `k`. -/
def frozen (k : Fin 3) (e : TriEdge) : Bool :=
  decide (e.k = k)

theorem isFrozenTiling_frozen (k : Fin 3) : IsFrozenTiling (frozen k) :=
  isFrozenTiling_decide_k_eq k

/-- `rowCode M₁` is the constant `true`. -/
theorem rowCode_frozen_zero : rowCode (frozen 0) = fun _ => true := by
  funext x
  simp [frozen]

/-- `rowCode M₂` is the constant `false`. -/
theorem rowCode_frozen_one : rowCode (frozen 1) = fun _ => false := by
  funext x
  simp [frozen]

/-- `rowCode M₃` is the constant `false`. -/
theorem rowCode_frozen_two : rowCode (frozen 2) = fun _ => false := by
  funext x
  simp [frozen]

theorem frozen_two_mem_typeTwoFreeTilings : frozen 2 ∈ typeTwoFreeTilings :=
  mem_typeTwoFreeTilings.2 ⟨(isFrozenTiling_iff.1 (isFrozenTiling_frozen 2)).1,
    fun v => by simp [frozen]⟩

theorem frozen_one_notMem_typeTwoFreeTilings : frozen 1 ∉ typeTwoFreeTilings :=
  fun h => by simpa [frozen] using (mem_typeTwoFreeTilings.1 h).2 0

/-- The row code is not injective on plane tilings: `M₂` and `M₃` have the same code. -/
theorem not_injOn_rowCode :
    ¬ InjOn rowCode {ω : TriEdge → Bool | IsTiling univ {e | ω e = true}} := fun h => by
  have h12 := h (isFrozenTiling_iff.1 (isFrozenTiling_frozen 1)).1
    (isFrozenTiling_iff.1 (isFrozenTiling_frozen 2)).1
    (rowCode_frozen_one.trans rowCode_frozen_two.symm)
  simpa [frozen] using congrFun h12 ⟨0, 1⟩

/-- The step sequence `1_{[0,∞)}`. -/
def step : ℤ → Bool := fun x => decide (0 ≤ x)

/-- `e₁ +ᵥ M_{1_{[0,∞)}} = M_{1_{[1,∞)}}`. -/
theorem vadd_rowTiling_step :
    ((1, 0) : ℤ × ℤ) +ᵥ rowTiling step = rowTiling fun x => decide (1 ≤ x) := by
  rw [rowTiling_vadd_one_zero]
  congr 1
  funext x
  simp only [step, decide_eq_decide]
  omega

/-- The code of `e₁ +ᵥ M_ε` is `σ ε = (x ↦ ε (x − 1))`, here `1_{[1,∞)}`; the opposite shift
`x ↦ ε (x + 1)` would give `1_{[−1,∞)}`. -/
theorem rowCode_vadd_rowTiling_step :
    (rowCode (((1, 0) : ℤ × ℤ) +ᵥ rowTiling step) = fun x => step (x - 1)) ∧
      ((fun x => step (x - 1)) = fun x => decide (1 ≤ x)) := by
  refine ⟨by rw [rowCode_vadd_one_zero, rowCode_rowTiling], ?_⟩
  funext x
  simp only [step, decide_eq_decide]
  omega

/-- The point mass at `M_{1_{[0,∞)}}`, a member of `Φ₂`, is lozenge Gibbs. -/
theorem isLozengeGibbs_dirac_rowTiling_step : IsLozengeGibbs (Measure.dirac (rowTiling step)) :=
  (isFrozenTiling_of_mem_typeTwoFreeTilings
    (rowTiling_mem_typeTwoFreeTilings step)).isLozengeGibbs_dirac

/-- The point mass at `M_{1_{[0,∞)}}` is not translation-invariant: the edge `((0, 0), 1)` is in
`M_ε` but `((−1, 0), 1)` is not. -/
theorem not_vaddInvariantMeasure_dirac_rowTiling_step :
    ¬ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (Measure.dirac (rowTiling step)) := by
  intro h
  have hA : MeasurableSet {ω : TriEdge → Bool | ω ⟨0, 0⟩ = true} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have := h.measure_preimage_vadd ((1, 0) : ℤ × ℤ) hA
  rw [Measure.dirac_apply' _ (hA.preimage (measurable_const_vadd _)),
    Measure.dirac_apply' _ hA] at this
  simp [step] at this

/-- `2δ_{M₃}` satisfies the cylinder identities of `IsLozengeGibbs`. -/
theorem cylinder_two_smul_dirac_frozen {F E : Finset TriEdge} {ω ω' : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) :
    ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) {η | ∀ e ∈ E, η e = ω e} =
      ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) {η | ∀ e ∈ E, η e = ω' e} := by
  refine measure_cylinder_eq_of_ae_isFrozenTiling ?_ hω hω' hF hE
  rw [Measure.ae_ennreal_smul_measure_eq two_ne_zero, ae_dirac_eq]
  exact isFrozenTiling_frozen 2

/-- `2δ_{M₃}` is carried by plane tilings but has mass `2`, so it is not lozenge Gibbs. -/
theorem not_isLozengeGibbs_two_smul_dirac_frozen :
    ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) univ = 2 ∧
      ¬ IsLozengeGibbs ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) := by
  have huniv : ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) univ = 2 := by simp
  refine ⟨huniv, fun h => ?_⟩
  have := h.isProbabilityMeasure.measure_univ
  rw [huniv] at this
  norm_num at this

/-- The frozen tilings are fixed by every translation. -/
theorem vadd_frozen (w : ℤ × ℤ) (k : Fin 3) : w +ᵥ frozen k = frozen k := by
  funext e
  simp [frozen]

instance vaddInvariantMeasure_dirac_frozen (k : Fin 3) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (Measure.dirac (frozen k)) :=
  ⟨fun w s hs => by
    rw [Measure.dirac_apply' _ (hs.preimage (measurable_const_vadd _)), Measure.dirac_apply' _ hs]
    by_cases h : frozen k ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (by rwa [mem_preimage, vadd_frozen])]
    · rw [indicator_of_notMem h, indicator_of_notMem (by rwa [mem_preimage, vadd_frozen])]⟩

/-- The point masses at the frozen tilings are invariant lozenge Gibbs measures. -/
theorem dirac_frozen_mem_lozengeGibbsInvariant (k : Fin 3) :
    Measure.dirac (frozen k) ∈ lozengeGibbsInvariant :=
  mem_lozengeGibbsInvariant_iff.2 ⟨(isFrozenTiling_frozen k).isLozengeGibbs_dirac, inferInstance⟩

/-- The average of the three frozen point masses. -/
def frozenAverage : Measure (TriEdge → Bool) :=
  (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (frozen 0) + Measure.dirac (frozen 1) + Measure.dirac (frozen 2))

/-- `(δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3` is an invariant lozenge Gibbs measure. -/
theorem frozenAverage_mem_lozengeGibbsInvariant : frozenAverage ∈ lozengeGibbsInvariant := by
  have hprob : IsProbabilityMeasure frozenAverage := ⟨by
    simp only [frozenAverage, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  refine mem_lozengeGibbsInvariant_iff.2 ⟨isLozengeGibbs_of_ae_isFrozenTiling ?_, ?_⟩
  · rw [frozenAverage, Measure.ae_ennreal_smul_measure_eq (by simp), ae_add_measure_iff,
      ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq, ae_dirac_eq]
    exact ⟨⟨isFrozenTiling_frozen 0, isFrozenTiling_frozen 1⟩, isFrozenTiling_frozen 2⟩
  · unfold frozenAverage
    infer_instance

theorem frozen_injective : Function.Injective frozen := fun k j h => by
  simpa [frozen] using congrFun h ⟨0, k⟩

/-- `(δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3` is not ergodic: the invariant event `{M₁}` has mass `1/3`. -/
theorem not_ergodicVAdd_frozenAverage :
    ¬ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) frozenAverage := by
  intro h
  have hpre : ∀ w : ℤ × ℤ,
      (w +ᵥ ·) ⁻¹' ({frozen 0} : Set (TriEdge → Bool)) = {frozen 0} := fun w => by
    ext ω
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hω
      simpa [vadd_frozen] using congrArg (-w +ᵥ ·) hω
    · rintro rfl
      exact vadd_frozen w 0
  have hc := aeconst_of_forall_preimage_vadd_ae_eq (μ := frozenAverage) (ℤ × ℤ)
    (measurableSet_singleton (frozen 0)).nullMeasurableSet fun w => by rw [hpre w]
  have h01 : frozen 0 ≠ frozen 1 := frozen_injective.ne (by decide)
  rcases Filter.eventuallyEmptyOrUniv_iff.1 hc with h1 | h1
  · have := measure_mono_null (show ({frozen 1} : Set (TriEdge → Bool)) ⊆
      {x | ¬ x ∈ ({frozen 0} : Set (TriEdge → Bool))} by simpa using h01.symm) (ae_iff.1 h1)
    simp [frozenAverage] at this
  · have := ae_iff.1 h1
    simp only [mem_singleton_iff, not_not, ofPred_eq_eq_singleton] at this
    simp [frozenAverage] at this

end TauCeti.Examples.LozengeFrozen
