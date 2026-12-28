/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.Probability.SDE.StrongSolution.Existence
import TauCeti.Probability.SDE.StrongSolution.Uniqueness

/-!
# Checks for strong solutions of stochastic differential equations

* **A Lipschitz constant depending on the horizon.** The drift `b(t, x) = t x` is Lipschitz in `x`
  with constant `T` on `[0, T]`, and with no constant valid for all times. The equation
  `dX = t X dt`, `X 0 = ξ`, has the strong solution `ξ exp (t² / 2)`
  (`TauCeti.Examples.StrongSolution.isStrongSolution_mul_exp`). Against a filtered pre-Brownian
  motion, every strong solution is indistinguishable from it, by pathwise uniqueness
  (`TauCeti.Examples.StrongSolution.indist_mul_exp`).
* **Existence without moments and without global constants.** The equation
  `dX = t X dt + X dW` has a strong solution for every `ℱ 0`-measurable initial value
  (`TauCeti.Examples.StrongSolution.exists_isStrongSolution_mul_add_mul`), for instance one with a
  Cauchy distribution, which has no mean.
* **Non-uniqueness without the Lipschitz condition.** The equation `dX = 2 √|X| dt`, `X 0 = 0`, has
  the strong solutions `0` and `t²`, which are not indistinguishable
  (`TauCeti.Examples.StrongSolution.exists_isStrongSolution_not_indist`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.StrongSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}

/-- For an `ℱ 0`-measurable `ξ`, the process `ξ exp (t² / 2)` is a strong solution of
`dX = t X dt`, `X 0 = ξ`. -/
theorem isStrongSolution_mul_exp (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsStrongSolution ℱ P W (fun t x ↦ t * x) 0 ξ fun t ω ↦ ξ ω * Real.exp ((t : ℝ) ^ 2 / 2) := by
  have hc (ω : Ω) : Continuous fun t : ℝ≥0 ↦ ξ ω * Real.exp ((t : ℝ) ^ 2 / 2) := by fun_prop
  refine isStrongSolution_zero_diffusion (by fun_prop)
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ (hξ.mono (ℱ.mono zero_le)).mul_const _) hc) (.of_forall hc)
    (.of_forall fun ω T ↦ ?_) (.of_forall fun ω t ↦ ?_)
  · exact (Continuous.memLp_timeMeasure (p := 1) (by fun_prop) T).integrable le_rfl
  · have hd (r : ℝ) : HasDerivAt (fun r : ℝ ↦ ξ ω * Real.exp (r ^ 2 / 2))
        (r * (ξ ω * Real.exp (r ^ 2 / 2))) r := by
      convert (((hasDerivAt_pow 2 r).div_const 2).exp.const_mul (ξ ω)) using 1
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun r _ ↦ hd r) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [integral_coe_timeMeasure t fun r ↦ r * (ξ ω * Real.exp (r ^ 2 / 2)), hi]
    simp

/-- Against a filtered pre-Brownian motion, every strong solution of `dX = t X dt`, `X 0 = ξ`, is
indistinguishable from `ξ exp (t² / 2)`. -/
theorem indist_mul_exp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun t x ↦ t * x) 0 ξ X) :
    X ≡ᵐ[P] fun t ω ↦ ξ ω * Real.exp ((t : ℝ) ^ 2 / 2) := by
  have hξ := hX.eval_zero_ae_eq
  have h := (hX.congr_initial hξ.symm).indist_of_lipschitz hW
    (fun T ↦ ⟨T, (ae_mem_Ioc_timeMeasure T).mono fun t ht x y ↦ ?_⟩)
    (isStrongSolution_mul_exp (hX.stronglyAdapted 0))
  · filter_upwards [h, hξ] with ω hω h0 t
    rw [hω, h0]
  · rw [← mul_sub, abs_mul, NNReal.abs_eq]
    simpa using mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ht.2) (abs_nonneg (x - y))

/-- The equation `dX = t X dt + X dW` has a strong solution for every `ℱ 0`-measurable initial
value, whatever its moments. The Lipschitz constants `T + 1` on `[0, T]` are unbounded in `T`. -/
theorem exists_isStrongSolution_mul_add_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξ : StronglyMeasurable[ℱ 0] ξ) :
    ∃ X, IsStrongSolution ℱ P W (fun t x ↦ t * x) (fun _ x ↦ x) ξ X := by
  refine exists_isStrongSolution hW (by fun_prop) (by fun_prop)
    (fun T ↦ ⟨T + 1, fun t ht x y ↦ ?_⟩) (fun T ↦ ⟨0, fun t _ ↦ by simp⟩) hξ
  rw [← mul_sub, abs_mul, NNReal.abs_eq, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  gcongr

/-- **Non-uniqueness without the Lipschitz condition.** The equation `dX = 2 √|X| dt`, `X 0 = 0`,
has two strong solutions which are not indistinguishable, namely `0` and `t²`, whatever the driving
process. -/
theorem exists_isStrongSolution_not_indist [NeZero P] :
    ∃ X Y : ℝ≥0 → Ω → ℝ, IsStrongSolution ℱ P W (fun _ x ↦ 2 * √|x|) 0 0 X ∧
      IsStrongSolution ℱ P W (fun _ x ↦ 2 * √|x|) 0 0 Y ∧ ¬X ≡ᵐ[P] Y := by
  have hb : Measurable (Function.uncurry fun (_ : ℝ≥0) (x : ℝ) ↦ 2 * √|x|) := by fun_prop
  refine ⟨fun _ _ ↦ 0, fun t _ ↦ (t : ℝ) ^ 2, isStrongSolution_zero_diffusion hb
    (isStronglyProgressive_const _ _) (.of_forall fun _ ↦ continuous_const)
      (.of_forall fun _ _ ↦ by simp) (.of_forall fun _ _ ↦ by simp),
    isStrongSolution_zero_diffusion hb
      (StronglyAdapted.isStronglyProgressive_of_continuous (fun _ ↦ stronglyMeasurable_const)
        fun _ ↦ by fun_prop) (.of_forall fun _ ↦ by fun_prop) (.of_forall fun _ T ↦ ?_)
      (.of_forall fun ω t ↦ ?_), fun h ↦ ?_⟩
  · exact (Continuous.memLp_timeMeasure (p := 1) (by fun_prop) T).integrable le_rfl
  · simp only [abs_pow, NNReal.abs_eq, Real.sqrt_sq (NNReal.coe_nonneg _)]
    rw [integral_coe_timeMeasure t fun r ↦ 2 * r, intervalIntegral.integral_const_mul, integral_id,
      Pi.zero_apply]
    ring
  · obtain ⟨ω, hω⟩ := Filter.Eventually.exists h
    simpa using hω 1

end TauCeti.Examples.StrongSolution
