/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Gronwall.LogLipschitz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Checks for integral curves of log-Lipschitz fields

These computations fix the conventions of `TauCeti.Analysis.ODE.Gronwall.LogLipschitz`, where
the modulus is `ℓ(r) = r (1 - log r)` on `[0, 1]`.

* **Osgood's condition.** `∫₀¹ dr / ℓ(r) = ∞`: the function `r ↦ (r (1 - log r))⁻¹` is not
  integrable on `[0, 1]` (`TauCeti.not_intervalIntegrable_mul_one_sub_log_inv`, in
  `TauCeti.Analysis.SpecialFunctions.Integrability.Log`). This is what makes integral curves
  unique (`IsIntegralCurveOn.eqOn_Icc_of_logLipschitz`).
* **Non-uniqueness without it.** The field `x ↦ √|x|` on `ℝ` has, for `t ≥ 0`, the two integral
  curves `0` and `t ↦ t² / 4` from `0`
  (`TauCeti.Examples.LogLipschitz.isIntegralCurveOn_sq_div_four`), so it is not log-Lipschitz at
  small scales for any constant (`TauCeti.Examples.LogLipschitz.not_forall_dist_sqrt_abs_le`).
* **The Hölder exponent.** For `r₀ > 0`, `r(t) = r₀ ^ exp (-C t)` solves `r' = -C r log r` with
  `r(0) = r₀` (`TauCeti.Examples.LogLipschitz.hasDerivAt_rpow_exp_neg_mul`). For `ρ = B / e`, the
  comparison equation `B' = C B (1 - log B)` behind `IsIntegralCurveOn.dist_le_exp_mul_dist_rpow`
  is `ρ' = -C ρ log ρ`, so the exponent `exp (-C t)` of the Hölder estimate is this one.
-/

public section

open Set Real
open scoped NNReal

namespace TauCeti.Examples.LogLipschitz

/-- `t ↦ t² / 4` is an integral curve of `x ↦ √|x|` for `t ≥ 0`, starting at `0`. -/
theorem isIntegralCurveOn_sq_div_four :
    IsIntegralCurveOn (fun t : ℝ ↦ t ^ 2 / 4) (fun _ x ↦ √|x|) (Ici 0) := by
  unfold IsIntegralCurveOn
  intro t ht
  have hsq : t ^ 2 / 4 = (t / 2) ^ 2 := by ring
  have h : √|t ^ 2 / 4| = t / 2 := by
    rw [hsq, abs_of_nonneg (by positivity), sqrt_sq (by linarith [mem_Ici.1 ht])]
  beta_reduce
  rw [h]
  convert ((hasDerivAt_pow 2 t).div_const 4).hasDerivWithinAt using 1
  ring

/-- **Non-uniqueness for a non-Osgood field.** The field `x ↦ √|x|` has, on `[0, 1]`, the two
distinct integral curves `0` and `t ↦ t² / 4` from `0`, so by
`IsIntegralCurveOn.eqOn_Icc_of_logLipschitz` it is not log-Lipschitz at small scales for any
constant `C`. -/
theorem not_forall_dist_sqrt_abs_le (C : ℝ≥0) :
    ¬∀ p q : ℝ, dist p q ≤ 1 → dist √|p| √|q| ≤ C * (dist p q * (1 - log (dist p q))) := by
  intro hv
  have hzero : IsIntegralCurveOn (fun _ ↦ (0 : ℝ)) (fun _ x ↦ √|x|) (Icc 0 1) :=
    (isIntegralCurve_const fun _ ↦ by simp).isIntegralCurveOn _
  have h := (isIntegralCurveOn_sq_div_four.mono Icc_subset_Ici_self).eqOn_Icc_of_logLipschitz
    hzero (fun _ _ ↦ hv _ _) (left_mem_Icc.2 zero_le_one) (by simp) (right_mem_Icc.2 zero_le_one)
  norm_num at h

/-- **The Hölder exponent.** For `r₀ > 0`, `r(t) = r₀ ^ exp (-C t)` solves `r' = -C r log r`, with
`r(0) = r₀`. -/
theorem hasDerivAt_rpow_exp_neg_mul {r₀ : ℝ} (hr₀ : 0 < r₀) (C t : ℝ) :
    HasDerivAt (fun t ↦ r₀ ^ exp (-(C * t)))
      (-C * r₀ ^ exp (-(C * t)) * log (r₀ ^ exp (-(C * t)))) t := by
  have h0 : HasDerivAt (fun t ↦ -(C * t)) (-C) t := by
    simpa only [neg_mul] using hasDerivAt_const_mul (x := t) (-C)
  convert h0.exp.const_rpow hr₀ using 1
  rw [log_rpow hr₀]
  ring

end TauCeti.Examples.LogLipschitz
