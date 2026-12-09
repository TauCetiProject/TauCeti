/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth approximation of orthant indicators

For `τ : ι → ℝ` and `n : ℕ`, the function `y ↦ ∏ₖ h(n (τₖ - yₖ))` on `EuclideanSpace ℝ ι`, where
`h` is `Real.smoothTransition`, is smooth with values in `[0, 1]`, and as `n → ∞` it tends
pointwise to the indicator of the open orthant `{x | ∀ i, xᵢ < τᵢ}`: on the orthant every factor
is eventually `1`, and off it some factor vanishes for every `n`. By dominated convergence, its
integrals against a finite measure tend to the measure of the orthant. Such smoothed indicators
turn comparisons of integrals of smooth functions, such as the Gaussian comparison principle, into
comparisons of probabilities of orthants.

## Main results

* `TauCeti.tendsto_integral_prod_smoothTransition`: the integrals of `∏ₖ h(n (τₖ - yₖ))` against a
  finite measure `μ` tend to `μ {x | ∀ i, xᵢ < τᵢ}`.
-/

public section

open MeasureTheory Filter Topology Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The integrals of the smoothed orthant indicators `∏ₖ h(n (τₖ - yₖ))`, where `h` is
`Real.smoothTransition`, against a finite measure `μ` tend, as `n → ∞`, to the measure of the
orthant `{x | ∀ i, xᵢ < τᵢ}`. -/
theorem tendsto_integral_prod_smoothTransition {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] (τ : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ y, ∏ k, Real.smoothTransition (n * (τ k - y k)) ∂μ) atTop
      (𝓝 (μ.real {x | ∀ i, x i < τ i})) := by
  set A : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i < τ i}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {x | x i < τ i} from Set.ofPred_forall _]
    exact (isOpen_iInter_of_finite fun i ↦
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const).measurableSet
  have hc (n : ℕ) : Continuous fun y : EuclideanSpace ℝ ι ↦
      ∏ k, Real.smoothTransition (n * (τ k - y k)) :=
    continuous_finsetProd _ fun k _ ↦ Real.smoothTransition.continuous.comp
      (continuous_const.mul (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) k).continuous))
  have hb (n : ℕ) (y : EuclideanSpace ℝ ι) :
      ‖∏ k, Real.smoothTransition (n * (τ k - y k))‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (prod_nonneg fun k _ ↦ Real.smoothTransition.nonneg _)]
    exact prod_le_one₀ (fun k _ ↦ Real.smoothTransition.nonneg _)
      fun k _ ↦ Real.smoothTransition.le_one _
  have hlim (y : EuclideanSpace ℝ ι) : Tendsto (fun n : ℕ ↦
      ∏ k, Real.smoothTransition (n * (τ k - y k))) atTop (𝓝 (A.indicator 1 y)) := by
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.2 fun k ↦ (tendsto_natCast_atTop_atTop.atTop_mul_const
        (sub_pos.2 (hy k))).eventually_ge_atTop 1] with n hn
      exact (prod_eq_one fun k _ ↦ Real.smoothTransition.one_of_one_le (hn k)).symm
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨k, hk⟩ : ∃ k, τ k ≤ y k := by simpa [A] using hy
      refine tendsto_const_nhds.congr fun n ↦ ?_
      exact (prod_eq_zero (mem_univ k) (Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 hk)))).symm
  rw [← integral_indicator_one hA]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ (hc n).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ ae_of_all _ (hb n)) (ae_of_all _ hlim)

end TauCeti
