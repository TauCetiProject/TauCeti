/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Matrix
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Finite conditional-difference synthesis on Lᵖ

For a finite discrete sample space, synthesis sends a sequence of functions to the sum of
its diagonal conditional differences, including the initial conditional expectation.
The input uses the product of the sample measure with counting measure on the time index.
The map is constructed from singleton averages and singleton indicators, so it is defined
on equivalence classes even when some atoms have measure zero. This description also makes
it compatible with the endpoint embeddings of Bochner couples. A representative is the sum of
the conditional differences of the input's time slices
(`TauCeti.coeFn_condDiffSynthesisLp_eq_sum_condDiff`).
-/

public noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {𝕜 E K : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [CompleteSpace E] [Fintype K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  (ν : Measure K) [IsFiniteMeasure ν] (F : Filtration ℕ mK) (n : ℕ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- On a countable space with measurable singletons and a finite measure, the singleton
averages of a function agree with it almost everywhere: only null atoms can differ. -/
theorem ae_setAverage_singleton_eq {Ω : Type*} [Countable Ω] {mΩ : MeasurableSpace Ω}
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → E) :
    (fun z ↦ ⨍ a in {z}, f a ∂μ) =ᵐ[μ] f := by
  refine ae_iff_of_countable.2 fun z hz ↦ ?_
  simp only [setAverage_eq, integral_singleton, smul_smul, measureReal_def]
  rw [inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hz, measure_ne_top _ _⟩), one_smul]

/-- Synthesis of the diagonal conditional differences up to time `n`, as an operator
`Lᵖ(ν ⊗ count; E) → Lᵖ(ν; E)`. The term at time zero is the initial conditional expectation. -/
def condDiffSynthesisLp : Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1)))) →L[𝕜] Lp E p ν :=
  ∑ x, (indicatorConstLpL 𝕜 p (measurableSet_singleton x) (measure_ne_top ν _)).comp
    (∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 •
      Set.setAverageLp (𝕜 := 𝕜) (F := E) (p := p)
        (μ := ν.prod (Measure.count : Measure (Fin (n + 1)))) {z} (measure_lt_top _ _))

/-- The singleton-average formula for finite synthesis, as an equality of Lᵖ classes. -/
theorem condDiffSynthesisLp_apply (u : Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    condDiffSynthesisLp (𝕜 := 𝕜) ν F n p u =
      ∑ x, indicatorConstLp p (measurableSet_singleton x) (measure_ne_top ν _)
        (∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 •
          ⨍ a in {z}, u a ∂(ν.prod (Measure.count : Measure (Fin (n + 1))))) := by
  simp only [condDiffSynthesisLp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, indicatorConstLpL_apply, Set.setAverageLp_apply]

/-- A representative of finite synthesis is the difference matrix acting on the
singleton averages of the input. Null atoms contribute zero. -/
theorem coeFn_condDiffSynthesisLp (u : Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    condDiffSynthesisLp (𝕜 := 𝕜) ν F n p u =ᵐ[ν] fun x ↦
      ∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 •
        ⨍ a in {z}, u a ∂(ν.prod (Measure.count : Measure (Fin (n + 1)))) := by
  classical
  rw [condDiffSynthesisLp_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.2 fun x ↦
    (indicatorConstLp_coeFn (p := p) (hs := measurableSet_singleton x)
      (hμs := measure_ne_top ν _) (c := ∑ z : K × Fin (n + 1),
        diffCoeff ν F z.2 x z.1 •
          ⨍ a in {z}, u a ∂(ν.prod (Measure.count : Measure (Fin (n + 1))))))] with y hy
  simp only [Finset.sum_apply, hy]
  simp

/-- A representative of finite synthesis is the sum of the diagonal conditional differences
`E₀ u₀ + ∑ⱼ (Eⱼ₊₁ - Eⱼ) uⱼ₊₁` of the time slices of the input. -/
theorem coeFn_condDiffSynthesisLp_eq_sum_condDiff
    (u : Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    condDiffSynthesisLp (𝕜 := 𝕜) ν F n p u =ᵐ[ν] fun x ↦
      ∑ j : Fin (n + 1), condDiff ν F (fun y ↦ u (y, j)) j x := by
  set v : K × Fin (n + 1) → E := fun z ↦
    ⨍ a in {z}, u a ∂(ν.prod (Measure.count : Measure (Fin (n + 1))))
  have hfib : ∀ᵐ y ∂ν, ∀ j, v (y, j) = u (y, j) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (ae_setAverage_singleton_eq (ν.prod (Measure.count : Measure (Fin (n + 1))))
        (u : K × Fin (n + 1) → E))] with y hy
    exact Measure.ae_count_iff.1 hy
  have hcond : ∀ᵐ x ∂ν, ∀ j : Fin (n + 1),
      condDiff ν F (fun y ↦ v (y, j)) j x = condDiff ν F (fun y ↦ u (y, j)) j x := by
    refine ae_all_iff.2 fun j ↦ ?_
    have hj : (fun y ↦ v (y, j)) =ᵐ[ν] fun y ↦ u (y, j) := by
      filter_upwards [hfib] with y hy using hy j
    filter_upwards [condExp_congr_ae (m := F j) hj,
      condExp_congr_ae (m := F (j - 1)) hj] with x h₁ h₂
    simp only [condDiff_def, h₁, h₂]
  filter_upwards [coeFn_condDiffSynthesisLp (𝕜 := 𝕜) ν F n p u,
    ae_sum_diffCoeff_smul_eq (ν := ν) (F := F)
      (fun j y ↦ if h : j < n + 1 then v (y, ⟨j, h⟩) else 0), hcond]
    with x h₁ h₂ h₃
  rw [h₁, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Fin.is_lt, dite_true, Fin.eta, h₃ j] using h₂ j

end TauCeti
