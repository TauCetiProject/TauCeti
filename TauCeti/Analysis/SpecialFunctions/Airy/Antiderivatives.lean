/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Airy.Equation

/-!
# Antiderivatives of solutions of Airy's equation

Let `w` be an entire solution of Airy's equation `w'' = z w`. Since `w'` is an antiderivative of
`z w` (DLMF 9.10.8, `TauCeti.hasDerivAt_deriv_of_airy_ode`), integration by parts gives closed
antiderivatives of `z² w` and a recurrence for the antiderivatives of `zⁿ w`, and the repeated
integral of `w` along the real line is expressed through `∫ w` and `w'`.

## Main results

* `TauCeti.hasDerivAt_antiderivative_sq_mul_of_airy_ode`: `z w' - w` is an antiderivative of
  `z² w` (DLMF 9.10.9);
* `TauCeti.hasDerivAt_antiderivative_pow_mul_of_airy_ode`: `z^{n+2} w' - (n + 2) z^{n+1} w` is an
  antiderivative of `z^{n+3} w - (n + 1)(n + 2) zⁿ w` (DLMF 9.10.10);
* `TauCeti.integral_integral_of_airy_ode`: for real `a`, `x`,
  `∫_a^x ∫_a^v w(t) dt dv = x ∫_a^x w - w'(x) + w'(a)`;
* `Real.integral_integral_airyAi`, `Real.integral_integral_airyBi`: the same for the real
  functions `Ai` and `Bi` (DLMF 9.10.20, 9.10.21, which take `a = 0`).

## References

* NIST Digital Library of Mathematical Functions, §9.10(ii) and §9.10(v),
  <https://dlmf.nist.gov/9.10>.

The statements are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
files `DLMF/Airy/Integrals/PrimitivesAndLaplace.lean` (`airy_quadratic_antiderivative`,
`airy_moment_antiderivative_recurrence`) and
`DLMF/Airy/Integrals/HalfLineLaplace/MellinStieltjesAndTails.lean`
(`IsAirySolution.integral_integral_eq`, `airyAi_double_integral`, `airyBi_double_integral`).
-/

public section

open Complex

namespace TauCeti

variable {w : ℂ → ℂ}

/-- For an entire solution `w` of Airy's equation, `z w' - w` is an antiderivative of `z² w`
(DLMF 9.10.9). -/
theorem hasDerivAt_antiderivative_sq_mul_of_airy_ode (hw : Differentiable ℂ w)
    (hw' : ∀ z, deriv^[2] w z = z * w z) (z : ℂ) :
    HasDerivAt (fun t => t * deriv w t - w t) (z ^ 2 * w z) z := by
  have h := ((hasDerivAt_id z).mul (hasDerivAt_deriv_of_airy_ode hw hw' z)).sub (hw z).hasDerivAt
  exact h.congr_deriv (by simp only [id]; ring)

/-- For an entire solution `w` of Airy's equation and `n : ℕ`, `z^{n+2} w' - (n + 2) z^{n+1} w` is
an antiderivative of `z^{n+3} w - (n + 1)(n + 2) zⁿ w` (DLMF 9.10.10). -/
theorem hasDerivAt_antiderivative_pow_mul_of_airy_ode (hw : Differentiable ℂ w)
    (hw' : ∀ z, deriv^[2] w z = z * w z) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun t => t ^ (n + 2) * deriv w t - (n + 2) * t ^ (n + 1) * w t)
      (z ^ (n + 3) * w z - (n + 1) * (n + 2) * z ^ n * w z) z := by
  have h := ((hasDerivAt_pow (n + 2) z).mul (hasDerivAt_deriv_of_airy_ode hw hw' z)).sub
    (((hasDerivAt_pow (n + 1) z).mul (hw z).hasDerivAt).const_mul ((n : ℂ) + 2))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    (.of_eq (funext fun t => by simp only [Pi.mul_apply, Pi.sub_apply]; ring))
  rw [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
  push_cast
  ring

/-- For an entire solution `w` of Airy's equation and real `a`, `x`, the repeated integral of
`w` along the real line is `∫_a^x ∫_a^v w(t) dt dv = x ∫_a^x w - w'(x) + w'(a)`. -/
theorem integral_integral_of_airy_ode (hw : Differentiable ℂ w)
    (hw' : ∀ z, deriv^[2] w z = z * w z) (a x : ℝ) :
    ∫ v in a..x, ∫ t in a..v, w t = x * (∫ t in a..x, w t) - deriv w x + deriv w a := by
  have hc : Continuous fun t : ℝ => w t := hw.continuous.comp continuous_ofReal
  have hP (v : ℝ) : HasDerivAt (fun v : ℝ => ∫ t in a..v, w t) (w v) v :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  -- `v ↦ v ∫_a^v w - w'(v)` is an antiderivative of `v ↦ ∫_a^v w`, by DLMF 9.10.8
  have hH (v : ℝ) : HasDerivAt (fun v : ℝ => (v : ℂ) * (∫ t in a..v, w t) - deriv w v)
      (∫ t in a..v, w t) v := by
    have h := ((hasDerivAt_id (v : ℂ)).comp_ofReal.mul (hP v)).sub
      (hasDerivAt_deriv_of_airy_ode hw hw' v).comp_ofReal
    exact h.congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hH v)
    ((continuous_iff_continuousAt.mpr fun v => (hP v).continuousAt).intervalIntegrable _ _)]
  simp

/-- **DLMF 9.10.20**, from any base point: for real `a`, `x`,
`∫_a^x ∫_a^v Ai(t) dt dv = x ∫_a^x Ai - Ai'(x) + Ai'(a)`. -/
theorem _root_.Real.integral_integral_airyAi (a x : ℝ) :
    ∫ v in a..x, ∫ t in a..v, Real.airyAi t =
      x * (∫ t in a..x, Real.airyAi t) - deriv Real.airyAi x + deriv Real.airyAi a := by
  have h := integral_integral_of_airy_ode differentiable_airyAi airyAi_ode a x
  simp only [← Real.ofReal_real_airyAi, ← Real.ofReal_deriv_real_airyAi,
    intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- **DLMF 9.10.21**, from any base point: for real `a`, `x`,
`∫_a^x ∫_a^v Bi(t) dt dv = x ∫_a^x Bi - Bi'(x) + Bi'(a)`. -/
theorem _root_.Real.integral_integral_airyBi (a x : ℝ) :
    ∫ v in a..x, ∫ t in a..v, Real.airyBi t =
      x * (∫ t in a..x, Real.airyBi t) - deriv Real.airyBi x + deriv Real.airyBi a := by
  have h := integral_integral_of_airy_ode differentiable_airyBi airyBi_ode a x
  simp only [← Real.ofReal_real_airyBi, ← Real.ofReal_deriv_real_airyBi,
    intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

end TauCeti
