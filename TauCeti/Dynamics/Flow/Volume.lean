/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Dynamics.Flow.Interval
import TauCeti.Analysis.ODE.Propagator.Liouville
import TauCeti.Analysis.ODE.VariationalEquation
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The Jacobian of a nonautonomous flow

Let `v : ℝ → E → E` be a time-dependent vector field which is continuous in time and, in space,
Lipschitz uniformly in time and differentiable with a jointly continuous derivative. If `E` is
finite-dimensional, **Liouville's formula** expresses the Jacobian determinant of its flow by the
divergence `div v = trace Dv` along the trajectories: for the solution `X(t, s, x)` at time `t`
with value `x` at time `s`,

`det DₓX(t, s, x) = exp (∫ τ in s..t, (div v_τ)(X(τ, s, x)))`.

As for `TauCeti.det_propagator`, the determinant identities do not assume that `E` is
finite-dimensional. Over an infinite-dimensional space they say nothing about a Jacobian or a
divergence: Mathlib's conventions `det = 1` and `trace = 0` make both sides `1`. The statements
about volume assume that `E` is finite-dimensional.

In particular, in finite dimension the flow of a divergence-free field has Jacobian determinant
`1`, and its time maps preserve every additive Haar measure, such as Lebesgue measure. Liouville's
formula and the preservation of volume are proved for
`ODE.nonautonomousSolution`, for which the field is defined at all times, and for a flow
`TauCeti.IsFlowOn` on a closed interval `[a, b]`, for which the hypotheses on the field are
needed on `[a, b]` only.

For a general field, Liouville's formula and the change of variables formula describe how a flow
transports densities with respect to volume. If a law has density `p`, its image under the time
map `φ t` has the density `q` given along each trajectory by
`q (φ t x) = p x * exp (-∫ s in a..t, (div v_s)(φ s x))`. Equivalently, where `0 < p x < ∞`, the
logarithm of the density along the trajectory of `x` has derivative `-(div v_t)(φ t x)`: this is
the instantaneous change of variables formula of continuous normalizing flows.

## Main results

* `ODE.det_fderiv_nonautonomousSolution` and `TauCeti.IsFlowOn.det_fderiv`: Liouville's formula
  in finite dimension, and the identity `1 = 1` in infinite dimension.
* `ODE.measurePreserving_nonautonomousSolution` and `TauCeti.IsFlowOn.measurePreserving`: the flow
  of a divergence-free field preserves volume.
* `TauCeti.IsFlowOn.map_withDensity`: the image under `φ t` of the measure with density `p` has
  density `p * exp (-∫ div v)` along the trajectories.
* `TauCeti.IsFlowOn.hasDerivWithinAt_log_toReal`: the instantaneous change of variables formula.

## References

* P. Hartman, *Ordinary Differential Equations*, 2nd ed., Chapter V, Corollary 3.1.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Proposition 1.4.
* R. T. Q. Chen, Y. Rubanova, J. Bettencourt, D. Duvenaud, *Neural Ordinary Differential
  Equations*, NeurIPS 2018, Theorem 1.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E → E} {K : ℝ≥0} (hvc : ∀ x, Continuous (v · x)) (hv : ∀ t, LipschitzWith K (v t))
  (hd : ∀ t, Differentiable ℝ (v t)) (hdc : Continuous fun p : ℝ × E ↦ fderiv ℝ (v p.1) p.2)

include hd hdc

/-- **Liouville's formula for a nonautonomous flow.** If `E` is finite-dimensional, the Jacobian
determinant of the solution of `y' = v_t(y)` in its initial point is the exponential of the
integral of the divergence of the field along the solution. If `E` is infinite-dimensional, this
is only a formal identity: both sides are `1`, by the conventions `det = 1` and `trace = 0`. -/
theorem det_fderiv_nonautonomousSolution (s : ℝ) (x : E) (t : ℝ) :
    (fderiv ℝ (fun y ↦ nonautonomousSolution v hvc hv s y t) x).det =
      Real.exp (∫ τ in s..t,
        LinearMap.trace ℝ E (fderiv ℝ (v τ) (nonautonomousSolution v hvc hv s x τ))) := by
  have hP : Continuous fun τ ↦ fderiv ℝ (v τ) (nonautonomousSolution v hvc hv s x τ) :=
    hdc.comp (continuous_id.prodMk (continuous_nonautonomousSolution_apply v hvc hv s x))
  rw [fderiv_nonautonomousSolution hvc hv hd hdc, Real.exp_eq_exp_ℝ]
  exact TauCeti.det_propagator (a := min s t) (b := max s t) hP.integrableOn_Icc
    ⟨min_le_left s t, le_max_left s t⟩ ⟨min_le_right s t, le_max_right s t⟩

/-- **The flow of a divergence-free field preserves volume.** If `v_τ` is divergence-free for every
`τ` between `s` and `t`, then the solution map of `y' = v_t(y)` from time `s` to time `t` preserves
every additive Haar measure. -/
theorem measurePreserving_nonautonomousSolution [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {s t : ℝ}
    (hdiv : ∀ τ ∈ uIcc s t, ∀ y, LinearMap.trace ℝ E (fderiv ℝ (v τ) y : E →ₗ[ℝ] E) = 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving (fun y ↦ nonautonomousSolution v hvc hv s y t) μ μ := by
  refine (differentiable_nonautonomousSolution hvc hv hd hdc s t)
    |>.measurePreserving_of_abs_det_fderiv_eq_one μ ?_ fun x ↦ ?_
  · exact bijective_iff_has_inverse.2 ⟨fun y ↦ nonautonomousSolution v hvc hv t y s,
      fun y ↦ by simp, fun y ↦ by simp⟩
  · rw [det_fderiv_nonautonomousSolution hvc hv hd hdc,
      intervalIntegral.integral_congr fun τ hτ ↦ hdiv τ hτ _]
    simp

end ODE

namespace TauCeti.IsFlowOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v φ : ℝ → E → E} {a b t : ℝ} {K : ℝ≥0} (hφ : IsFlowOn v φ a b)
  (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
  (hd : ∀ s ∈ Icc a b, Differentiable ℝ (v s))
  (hdc : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (v p.1) p.2) (Icc a b ×ˢ univ))

include hφ hcont hLip hd hdc

/-- **Liouville's formula for a flow on an interval.** If `E` is finite-dimensional, the Jacobian
determinant of `φ t` at `x` is the exponential of the integral over `[a, t]` of the divergence of
the field along the trajectory of `x`. If `E` is infinite-dimensional, this is only a formal
identity: both sides are `1`, by the conventions `det = 1` and `trace = 0`. -/
theorem det_fderiv [CompleteSpace E] (ht : t ∈ Icc a b) (x : E) :
    (fderiv ℝ (φ t) x).det =
      Real.exp (∫ s in a..t, LinearMap.trace ℝ E (fderiv ℝ (v s) (φ s x))) := by
  obtain ⟨w, hwc, hw, hwd, hwdc, hwv, hφw⟩ :=
    hφ.exists_eq_nonautonomousSolution hcont hLip hd hdc (ht.1.trans ht.2)
  rw [hφw t ht, ODE.det_fderiv_nonautonomousSolution hwc hw hwd hwdc]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [hwv hs', hφw s hs']

/-- If `E` is finite-dimensional, the flow of a divergence-free field has Jacobian determinant `1`.
If `E` is infinite-dimensional, this is only a formal identity: the hypothesis on the trace and
the conclusion both hold by the conventions `trace = 0` and `det = 1`. -/
theorem det_fderiv_eq_one [CompleteSpace E]
    (hdiv : ∀ s ∈ Icc a b, ∀ y, LinearMap.trace ℝ E (fderiv ℝ (v s) y : E →ₗ[ℝ] E) = 0)
    (ht : t ∈ Icc a b) (x : E) : (fderiv ℝ (φ t) x).det = 1 := by
  rw [hφ.det_fderiv hcont hLip hd hdc ht, intervalIntegral.integral_congr fun s hs ↦
    hdiv s (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht hs) _]
  simp

/-- **The flow of a divergence-free field on an interval preserves volume.** Each time map of the
flow on `[a, b]` of a divergence-free field preserves every additive Haar measure. -/
theorem measurePreserving [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdiv : ∀ s ∈ Icc a b, ∀ y, LinearMap.trace ℝ E (fderiv ℝ (v s) y : E →ₗ[ℝ] E) = 0)
    (ht : t ∈ Icc a b) (μ : Measure E) [μ.IsAddHaarMeasure] : MeasurePreserving (φ t) μ μ := by
  have := FiniteDimensional.completeSpace ℝ E
  refine (hφ.differentiable hcont hLip hd hdc ht).measurePreserving_of_abs_det_fderiv_eq_one
    μ (hφ.bijective hcont hLip ht) fun x ↦ ?_
  rw [hφ.det_fderiv_eq_one hcont hLip hd hdc hdiv ht, abs_one]

/-- **The density form of the transport by a flow.** In finite dimension, let `μ` be an additive
Haar measure, such as Lebesgue measure, and let `q` be the density obtained from `p` by
dividing along each trajectory by the Jacobian determinant of Liouville's formula:
`q (φ t x) = p x * exp (-∫ s in a..t, (div v_s)(φ s x))`. Then the time map `φ t` pushes the
measure with density `p` forward to the measure with density `q`. Since `φ t` is bijective, `q` is
determined by `p`. -/
theorem map_withDensity [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ht : t ∈ Icc a b) (μ : Measure E) [μ.IsAddHaarMeasure] {p q : E → ℝ≥0∞}
    (hq : ∀ x, q (φ t x) = p x * ENNReal.ofReal
      (Real.exp (-∫ s in a..t, LinearMap.trace ℝ E (fderiv ℝ (v s) (φ s x))))) :
    (μ.withDensity p).map (φ t) = μ.withDensity q := by
  have := FiniteDimensional.completeSpace ℝ E
  refine (hφ.differentiable hcont hLip hd hdc ht).map_withDensity_eq_withDensity μ
    (hφ.bijective hcont hLip ht) fun x ↦ ?_
  rw [hq, hφ.det_fderiv hcont hLip hd hdc ht, abs_of_pos (Real.exp_pos _), mul_left_comm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one, mul_one]

omit hcont hLip hd in
/-- **The instantaneous change of variables.** If the densities `q s` are obtained from `p` along
the trajectory of `x` as in `TauCeti.IsFlowOn.map_withDensity`, and `0 < p x < ∞`, then the
logarithm of the density along the trajectory, `s ↦ log (q s (φ s x))`, has derivative
`-(div v_t)(φ t x)` within `[a, b]` at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_log_toReal {q : ℝ → E → ℝ≥0∞} {p : E → ℝ≥0∞} {x : E}
    (hq : ∀ s ∈ Icc a b, q s (φ s x) = p x * ENNReal.ofReal
      (Real.exp (-∫ r in a..s, LinearMap.trace ℝ E (fderiv ℝ (v r) (φ r x)))))
    (hp₀ : p x ≠ 0) (hp : p x ≠ ∞) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ Real.log (q s (φ s x)).toReal)
      (-LinearMap.trace ℝ E (fderiv ℝ (v t) (φ t x))) (Icc a b) t := by
  -- the divergence along the trajectory is continuous on `[a, b]`
  have hdiv : ContinuousOn (fun r ↦ LinearMap.trace ℝ E (fderiv ℝ (v r) (φ r x))) (Icc a b) :=
    continuous_trace.comp_continuousOn <| hdc.comp
      (continuousOn_id.prodMk (hφ.isIntegralCurveOn x).continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩
  -- the logarithm of the density is `log p x` minus the integral of the divergence
  refine ((TauCeti.intervalIntegral.hasDerivWithinAt_integral hdiv
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht).const_sub (Real.log (p x).toReal)).congr_of_mem
    (fun s hs ↦ ?_) ht
  rw [hq s hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (ENNReal.toReal_ne_zero.mpr ⟨hp₀, hp⟩) (Real.exp_pos _).ne', Real.log_exp,
    sub_eq_add_neg]

end TauCeti.IsFlowOn
