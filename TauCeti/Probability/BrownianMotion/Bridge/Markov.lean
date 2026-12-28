/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Topology.UnitInterval.NNReal

/-!
# The Markov property of the Brownian bridge

Let `b` be a Brownian bridge on `[0, 1]` and let `s ≤ u`. Given the path up to time `s`, the value
`b u` is Gaussian with mean `(1 - u) / (1 - s) * b s` and variance `(u - s) (1 - u) / (1 - s)`: the
bridge interpolates linearly between its present value and the value `0` at time `1`. This file
states the property for the residual `b u - (1 - u) / (1 - s) * b s`, which is independent of the
path up to time `s` and has the centred Gaussian law of this variance.

For `s = 1` the quotients are zero in Lean, and the statements hold: `u = 1`, and the residual is
`b 1`, which vanishes almost surely.

## Main results

* `TauCeti.IsBrownianBridge.indepFun_sub_mul_past`: the residual is independent of the past.
* `TauCeti.IsBrownianBridge.hasLaw_sub_mul`: the law of the residual.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter I, §3.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal

namespace TauCeti.IsBrownianBridge

variable {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω} {s u : I}

/-- The factor `(1 - u) / (1 - s)` is the ratio of the remaining times also for `s = 1`, since then
`u = 1`. -/
private theorem one_sub_div_mul_one_sub (hsu : s ≤ u) :
    (1 - u) / (1 - s) * (1 - s) = (1 - u : ℝ) :=
  div_mul_cancel_of_imp fun hs ↦ by
    have : (s : ℝ) ≤ u := hsu
    linarith [unitInterval.le_one u]

/-- **The Markov property of the Brownian bridge**: for `s ≤ u`, the residual
`b u - (1 - u) / (1 - s) * b s` is independent of the path of the bridge `b` up to time `s`. -/
theorem indepFun_sub_mul_past (hb : IsBrownianBridge b P) (hsu : s ≤ u) :
    IndepFun (fun ω ↦ b ω u - (1 - u) / (1 - s) * b ω s) (fun ω (r : Iic s) ↦ b ω r) P := by
  classical
  have := hb.isProbabilityMeasure
  have hL (r : I) : MemLp (fun ω ↦ b ω r) 2 P := (hb.1.hasGaussianLaw_eval r).memLp_two
  let c : ℝ := (1 - u) / (1 - s)
  refine ((hb.1.of_isGaussianProcess (Y := Sum.elim (fun (_ : Unit) ω ↦ b ω u - c * b ω s)
      (fun (r : Iic s) ω ↦ b ω r)) fun
    | .inl _ => ⟨{u, s}, ContinuousLinearMap.proj ⟨u, by simp⟩ -
        c • ContinuousLinearMap.proj ⟨s, by simp⟩, fun _ ↦ by simp⟩
    | .inr r => ⟨{r.val}, ContinuousLinearMap.proj ⟨r.val, by simp⟩, fun _ ↦ by simp⟩
    ).indepFun_of_covariance_eq_zero (fun _ ↦ ?_) (fun r ↦ hb.1.aemeasurable r) fun _ r ↦ ?_).comp
      (measurable_pi_apply ()) measurable_id
  · exact (hb.1.aemeasurable u).sub ((hb.1.aemeasurable s).const_mul c)
  · have hrs : (r : ℝ) ≤ s := r.property
    rw [covariance_fun_sub_left (hL u) ((hL s).const_mul c) (hL r), covariance_const_mul_left,
      hb.2.2, hb.2.2, min_eq_right hrs, min_eq_right (hrs.trans hsu)]
    linear_combination (-r : ℝ) * one_sub_div_mul_one_sub hsu

/-- For `s ≤ u`, the residual `b u - (1 - u) / (1 - s) * b s` of a Brownian bridge `b` has the
centred Gaussian law of variance `(u - s) (1 - u) / (1 - s)`. For `s = 1` this variance is `0`. -/
theorem hasLaw_sub_mul (hb : IsBrownianBridge b P) (hsu : s ≤ u) :
    HasLaw (fun ω ↦ b ω u - (1 - u) / (1 - s) * b ω s)
      (gaussianReal 0
        ((toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s))) P := by
  have := hb.isProbabilityMeasure
  let c : ℝ := (1 - u) / (1 - s)
  have hG : HasGaussianLaw (fun ω ↦ b ω u - c * b ω s) P := by
    simpa using (hb.1.hasGaussianLaw_prodMk (s := u) (t := s)).map_fun
      (ContinuousLinearMap.fst ℝ ℝ ℝ - c • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL (r : I) : MemLp (fun ω ↦ b ω r) 2 P := (hb.1.hasGaussianLaw_eval r).memLp_two
  have hs := (hL s).const_mul c
  have hmean : ∫ ω, b ω u - c * b ω s ∂P = 0 := by
    rw [integral_sub ((hL u).integrable one_le_two) (hs.integrable one_le_two), integral_const_mul,
      hb.2.1, hb.2.1, mul_zero, sub_zero]
  have hvar : Var[fun ω ↦ b ω u - c * b ω s; P] =
      ((toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s) : ℝ≥0) := by
    have hsu' : (s : ℝ) ≤ u := hsu
    rw [variance_fun_sub (hL u) hs, variance_const_mul, covariance_const_mul_right,
      hb.variance_eval, hb.variance_eval, hb.2.2, min_eq_right hsu', NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_sub (toNNReal_le_toNNReal.2 hsu)]
    simp only [coe_toNNReal, coe_symm_eq, mul_div_assoc]
    linear_combination (c * s - u) * one_sub_div_mul_one_sub hsu
  exact ⟨hG.aemeasurable, by rw [hG.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_coe]⟩

end TauCeti.IsBrownianBridge
