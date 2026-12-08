/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.Analytic.Basic
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Basic properties of the complex digamma function

Mathlib's complex digamma function `ψ = Complex.digamma` is the logarithmic derivative of `Γ`.
Away from the nonpositive integers `Γ` is analytic and nonzero, so `ψ = Γ′/Γ` is analytic there,
in particular on the right half-plane.

## Main results

* `Complex.analyticAt_digamma`: complex digamma is analytic away from the nonpositive integers.
* `Complex.analyticOnNhd_digamma_re_pos`: complex digamma is analytic on the right half-plane.
* `Complex.continuous_digamma_ofReal_add_mul_I`: continuity along vertical lines in that half-plane.
* `Complex.mul_deriv_inv_Gamma`: the derivative of reciprocal Gamma multiplied by its argument,
  expressed through digamma.
-/

public section

namespace Complex

/-- The digamma function is analytic at every `s` that is not a nonpositive integer. -/
@[fun_prop]
theorem analyticAt_digamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : AnalyticAt ℂ digamma s := by
  simpa only [digamma_def] using (analyticAt_Gamma hs).logDeriv (Gamma_ne_zero hs)

/-- The digamma function is analytic on the right half-plane `0 < Re s`. -/
theorem analyticOnNhd_digamma_re_pos : AnalyticOnNhd ℂ digamma {s : ℂ | 0 < s.re} :=
  fun _ hs => analyticAt_digamma (ne_neg_natCast_of_re_pos hs)

/-- The digamma function is continuous along every vertical line with positive real part. -/
theorem continuous_digamma_ofReal_add_mul_I {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ digamma (σ + t * I) :=
  analyticOnNhd_digamma_re_pos.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by
    simpa using hσ

/-- The derivative of the reciprocal Gamma function multiplied by `z`: if `z` is not a negative
integer, then `z (1 / Γ)'(z) = (1 - z ψ(1 + z)) / Γ(z)`. At `z = 0` both sides
vanish.

Adapted from B. Braams, `lean-DLMF`, `DLMF/Gamma/SeriesExpansions.lean`
(`mul_deriv_recipGamma`). -/
theorem mul_deriv_inv_Gamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -((m : ℂ) + 1)) :
    z * deriv (fun w : ℂ => (Gamma w)⁻¹) z = (1 - z * digamma (1 + z)) * (Gamma z)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [Gamma_zero]
  have hs : ∀ m : ℕ, z ≠ -m := by
    rintro (_ | m)
    · rwa [Nat.cast_zero, neg_zero]
    · rw [Nat.cast_succ]
      exact hz m
  have hG : Gamma z ≠ 0 := Gamma_ne_zero hs
  rw [deriv_fun_inv'' (differentiableAt_Gamma z hs) hG, add_comm 1 z,
    digamma_apply_add_one z hs, digamma_def, logDeriv_apply]
  field_simp
  ring

end Complex
