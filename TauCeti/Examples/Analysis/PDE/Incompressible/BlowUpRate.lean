/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scale invariance of Leray's lower bound on the blow-up rate

If `u` solves the Navier–Stokes equations, so does `u_λ(t, x) = λ u(λ² t, λ x)` for every `λ > 0`,
and if `u` blows up at `T*`, then `u_λ` blows up at `T* / λ²`. In dimension three
`‖∇u_λ(t)‖₂ = λ^{1/2} ‖∇u(λ² t)‖₂` (`TauCeti.eHomogeneousSobolevNorm_one_rpow_smul_dilateLp`, in
`TauCeti.Examples.Analysis.PDE.Incompressible.FujitaKato`). So Leray's lower bound
`‖∇u(t)‖₂ ≥ c ν^{3/4} (T* - t)^{-1/4}` (`TauCeti.exists_mul_rpow_le_sqrt_gradientForm`) is
invariant under the scaling exactly when `(T* / λ² - t)^{-1/4} = λ^{1/2} (T* - λ² t)^{-1/4}`, which
is checked here (`TauCeti.div_sq_sub_rpow_neg_quarter`).
-/

public section

namespace TauCeti

/-- **The time factor of Leray's bound under parabolic scaling.** For `λ > 0` and `λ² t < T`,
`(T / λ² - t)^{-1/4} = λ^{1/2} (T - λ² t)^{-1/4}`. -/
theorem div_sq_sub_rpow_neg_quarter {l T t : ℝ} (hl : 0 < l) (h : l ^ 2 * t < T) :
    (T / l ^ 2 - t) ^ (-(1 / 4) : ℝ) = l ^ (1 / 2 : ℝ) * (T - l ^ 2 * t) ^ (-(1 / 4) : ℝ) := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hl4 : (l ^ 2) ^ (-(1 / 4) : ℝ) = (l ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_neg hl.le]
    norm_num
  rw [show T / l ^ 2 - t = (T - l ^ 2 * t) / l ^ 2 by
      rw [sub_div, mul_div_cancel_left₀ t hl2.ne'],
    Real.div_rpow (sub_nonneg.2 h.le) hl2.le, hl4, div_inv_eq_mul, mul_comm]

end TauCeti
