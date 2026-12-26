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
* `Complex.exists_norm_digamma_add_natCast_le`: away from the poles, `ψ(a + k)` grows at most
  linearly in `k : ℕ`, which bounds the coefficients of series such as the logarithmic solutions
  of the hypergeometric equation.
* `Complex.deriv_inv_Gamma`: `(1 / Γ)'(s) = -ψ(s) / Γ(s)` away from the poles, with
  `Complex.deriv_inv_Gamma_natCast_add_one` for its values at the positive integers.
* `Complex.mul_deriv_inv_Gamma`: the derivative of reciprocal Gamma multiplied by its argument,
  expressed through digamma.
-/

public section

open scoped Nat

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

/-- Away from the poles, `ψ(a + k)` grows at most linearly in `k : ℕ`: by the recurrence
`ψ(a + k) = ψ(a) + ∑_{j < k} (a + j)⁻¹`, whose terms are bounded uniformly in `j`. -/
theorem exists_norm_digamma_add_natCast_le {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    ∃ A B : ℝ, ∀ k : ℕ, ‖digamma (a + k)‖ ≤ A + B * k := by
  -- the inverses `(a + j)⁻¹` tend to `0`, so they are bounded
  have hnorm : Filter.Tendsto (fun j : ℕ ↦ ‖a + j‖) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun j ↦ ?_)
      (Filter.tendsto_atTop_add_const_left _ (-‖a‖) tendsto_natCast_atTop_atTop)
    have h := norm_sub_le (a + j) a
    rw [add_sub_cancel_left, norm_natCast] at h
    linarith
  obtain ⟨M, hM⟩ := (show Filter.Tendsto (fun j : ℕ ↦ ‖(a + j)⁻¹‖) Filter.atTop (nhds 0) by
    simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hnorm).bddAbove_range
  refine ⟨‖digamma a‖, M, fun k ↦ ?_⟩
  rw [digamma_apply_add_nat ha k]
  calc ‖digamma a + ∑ j ∈ Finset.range k, (a + j)⁻¹‖
      ≤ ‖digamma a‖ + ∑ j ∈ Finset.range k, ‖(a + j)⁻¹‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ ‖digamma a‖ + M * k := by
        gcongr
        simpa [mul_comm] using Finset.sum_le_card_nsmul (Finset.range k) _ M fun j _ ↦ hM ⟨j, rfl⟩

/-- Away from the poles of `Γ`, `(1 / Γ)'(s) = -ψ(s) / Γ(s)`. -/
theorem deriv_inv_Gamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    deriv (fun w : ℂ => (Gamma w)⁻¹) s = -digamma s / Gamma s := by
  have hG := Gamma_ne_zero hs
  rw [deriv_fun_inv'' (differentiableAt_Gamma s hs) hG, digamma_def, logDeriv_apply]
  field_simp

/-- At a positive integer, `(1 / Γ)'(m + 1) = -ψ(m + 1) / m!`. -/
theorem deriv_inv_Gamma_natCast_add_one (m : ℕ) :
    deriv (fun w : ℂ => (Gamma w)⁻¹) (m + 1) = -digamma (m + 1) / m ! := by
  have hre : 0 < ((m : ℂ) + 1).re := by
    rw [add_re, natCast_re, one_re]
    positivity
  rw [deriv_inv_Gamma (ne_neg_natCast_of_re_pos hre), Gamma_nat_eq_factorial]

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
  rw [deriv_inv_Gamma hs, add_comm 1 z, digamma_apply_add_one z hs]
  field_simp
  ring

end Complex
