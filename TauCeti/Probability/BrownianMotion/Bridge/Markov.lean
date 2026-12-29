/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.Pi
import TauCeti.Topology.UnitInterval.NNReal
import TauCeti.Topology.UnitInterval.Ratio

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
* `ProbabilityTheory.iIndepFun.indepFun_toLp_brownianBridge_sub_past`,
  `ProbabilityTheory.iIndepFun.hasLaw_toLp_brownianBridge_sub`: the same two statements for a vector
  of independent Brownian bridges, the second one for finitely many.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter I, §3.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal

namespace TauCeti.IsBrownianBridge

variable {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω} {s u : I}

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
    rw [covariance_fun_sub_left (hL u) ((hL s).const_mul c) (hL r)]
    simp only [covariance_const_mul_left, hb.2.2, min_eq_right hrs, min_eq_right (hrs.trans hsu)]
    linear_combination (-r : ℝ) * unitInterval.one_sub_div_mul_one_sub hsu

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
    rw [integral_sub ((hL u).integrable one_le_two) (hs.integrable one_le_two)]
    simp only [integral_const_mul, hb.2.1, mul_zero, sub_zero]
  have hvar : Var[fun ω ↦ b ω u - c * b ω s; P] =
      ((toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s) : ℝ≥0) := by
    have hsu' : (s : ℝ) ≤ u := hsu
    rw [variance_fun_sub (hL u) hs]
    simp only [variance_const_mul, covariance_const_mul_right, hb.variance_eval, hb.2.2,
      min_eq_right hsu', NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_sub (toNNReal_le_toNNReal.2 hsu), coe_toNNReal, coe_symm_eq, mul_div_assoc]
    linear_combination (c * s - u) * unitInterval.one_sub_div_mul_one_sub hsu
  exact ⟨hG.aemeasurable, by rw [hG.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_coe]⟩

end TauCeti.IsBrownianBridge

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {b : ι → Ω → C(I, ℝ)} {P : Measure Ω} {s u : I}

/-- **The Markov property of a vector of independent Brownian bridges**: for `s ≤ u`, the residual
`b u - (1 - u) / (1 - s) • b s` is independent of the path up to time `s`. -/
theorem _root_.ProbabilityTheory.iIndepFun.indepFun_toLp_brownianBridge_sub_past
    (hindep : iIndepFun b P) (hb : ∀ i, IsBrownianBridge (b i) P) (hsu : s ≤ u) :
    IndepFun (fun ω ↦ (WithLp.toLp 2 fun i ↦ b i ω u - (1 - u) / (1 - s) * b i ω s :
        EuclideanSpace ℝ ι))
      (fun ω (r : Iic s) ↦ (WithLp.toLp 2 fun i ↦ b i ω r : EuclideanSpace ℝ ι)) P := by
  have hpath (t : I) : Measurable fun x : C(I, ℝ) ↦ x t := ContinuousMap.measurable_eval t
  have h := iIndepFun.indepFun_pi_of_indepFun
    (X := fun i ω ↦ b i ω u - (1 - u) / (1 - s) * b i ω s) (Y := fun i ω (r : Iic s) ↦ b i ω r)
    (fun i ↦ ((hb i).hasLaw_sub_mul hsu).aemeasurable)
    (fun i ↦ (Measurable.of_eval fun r : Iic s ↦ hpath r).comp_aemeasurable (hb i).aemeasurable)
    (hindep.comp (fun _ x ↦ (x u - (1 - u) / (1 - s) * x s, fun r : Iic s ↦ x r)) fun _ ↦
      ((hpath u).sub ((hpath s).const_mul _)).prodMk (.of_eval fun r ↦ hpath r))
    fun i ↦ (hb i).indepFun_sub_mul_past hsu
  exact h.comp (φ := WithLp.toLp 2) (ψ := fun (y : ι → Iic s → ℝ) r ↦
    (WithLp.toLp 2 fun i ↦ y i r : EuclideanSpace ℝ ι)) (by fun_prop) (by fun_prop)

/-- For independent Brownian bridges and `s ≤ u`, the vector `b u - (1 - u) / (1 - s) • b s`
has the law of `√v` times a standard Gaussian vector, where `v = (u - s) (1 - u) / (1 - s)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.hasLaw_toLp_brownianBridge_sub [Fintype ι]
    (hindep : iIndepFun b P) (hb : ∀ i, IsBrownianBridge (b i) P) (hsu : s ≤ u) :
    HasLaw (fun ω ↦ (WithLp.toLp 2 fun i ↦ b i ω u - (1 - u) / (1 - s) * b i ω s :
        EuclideanSpace ℝ ι))
      ((stdGaussian (EuclideanSpace ℝ ι)).map fun z ↦
        √(((toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s) : ℝ≥0) : ℝ) • z) P := by
  have hpath (t : I) : Measurable fun x : C(I, ℝ) ↦ x t := ContinuousMap.measurable_eval t
  have h := (hindep.comp (fun _ x ↦ x u - (1 - u) / (1 - s) * x s) fun _ ↦
    (hpath u).sub ((hpath s).const_mul _)).hasLaw_pi fun i ↦ (hb i).hasLaw_sub_mul hsu
  rw [← Probability.map_toLp_pi_gaussianReal_zero]
  exact (hasLaw_map (by fun_prop)).fun_comp h

end TauCeti
