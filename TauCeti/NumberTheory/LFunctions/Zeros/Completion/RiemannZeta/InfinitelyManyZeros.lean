/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The completed Riemann zeta function has infinitely many zeros

The zero multiset `TauCeti.LFunctions.zetaZeroMult` of the completed Riemann zeta function `Λ`
has infinite support (`TauCeti.LFunctions.infinite_support_zetaZeroMult`). Sums over the zeros
whose terms are nonnegative, such as the Li coefficients under the Riemann hypothesis, are then
positive as soon as the terms vanish at only finitely many zeros.

## Proof outline

Two growth rates of `ξ = zetaEntireCompletion`, twice Riemann's ξ-function, are compared along
the even integers. On the one hand `ξ(2n + 2) = (2n + 2) (2n + 1) π^(-(n + 1)) n! ζ(2n + 2)` with
`ζ(2n + 2) ≥ 1`, so `‖ξ(2n + 2)‖ ≥ n! / π^(n + 1)`
(`TauCeti.LFunctions.factorial_div_pi_pow_le_norm_zetaEntireCompletion`). On the other hand
`ξ` has order at most one, so with finitely many zeros it would be `P(s) exp(a + b s)` for a
polynomial `P`, and `‖ξ(2n + 2)‖` would grow at most exponentially in `n`
(`TauCeti.exists_isBigO_polynomial_eval_mul_cexp_of_natDegree_le_one`).
Since `n!` outgrows every exponential (`TauCeti.not_isBigO_exp_mul_norm_of_factorial_le`), there
are infinitely many zeros.

## References

* E. C. Titchmarsh, rev. D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*, 2nd ed.,
  §2.12.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 12.
-/

public section

open Complex Filter
open scoped Nat

namespace TauCeti.LFunctions

/-- Along the even integers, `ξ(2n + 2) = (2n + 2) (2n + 1) π^(-(n + 1)) n! ζ(2n + 2)` is at
least `n! / π^(n + 1)` in norm. -/
theorem factorial_div_pi_pow_le_norm_zetaEntireCompletion (n : ℕ) :
    (n ! : ℝ) / Real.pi ^ (n + 1) ≤ ‖zetaEntireCompletion (2 * n + 2)‖ := by
  set σ : ℝ := 2 * n + 2
  have hσ : ((σ : ℝ) : ℂ) = 2 * n + 2 := by simp [σ]
  have hσ2 : 2 ≤ σ := by simp only [σ]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hσ1 : 1 < σ := by linarith
  have hs0 : ((σ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hs1 : ((σ : ℝ) : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
  have hΓ : Gammaℝ σ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [ofReal_re]; linarith)
  have hΛ : completedRiemannZeta σ = Gammaℝ σ * riemannZeta σ := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hΓ]
  have hΓσ : Gammaℝ σ = (((n ! : ℝ) / Real.pi ^ (n + 1) : ℝ) : ℂ) := by
    have hhalf : -((σ : ℝ) : ℂ) / 2 = -((n + 1 : ℕ) : ℂ) := by rw [hσ]; push_cast; ring
    have hhalf' : ((σ : ℝ) : ℂ) / 2 = (n : ℂ) + 1 := by rw [hσ]; ring
    simp only [Gammaℝ_def, hhalf, hhalf', Gamma_nat_eq_factorial, cpow_neg, cpow_natCast]
    push_cast
    ring
  -- The factors `σ (σ - 1)` and `ζ(σ)` both have norm at least one.
  have hpoly : 1 ≤ ‖((σ : ℝ) : ℂ) * ((σ : ℝ) - 1)‖ := by
    norm_cast
    rw [Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  have hζ : 1 ≤ ‖riemannZeta σ‖ := (one_lt_riemannZeta_re hσ1).le.trans (re_le_norm _)
  have hx : 0 ≤ (n ! : ℝ) / Real.pi ^ (n + 1) := by positivity
  calc (n ! : ℝ) / Real.pi ^ (n + 1)
      = 1 * ((n ! : ℝ) / Real.pi ^ (n + 1) * 1) := by ring
    _ ≤ ‖((σ : ℝ) : ℂ) * ((σ : ℝ) - 1)‖ * (‖Gammaℝ σ‖ * ‖riemannZeta σ‖) := by
        rw [hΓσ, Complex.norm_of_nonneg hx]
        gcongr
    _ = ‖zetaEntireCompletion (2 * n + 2)‖ := by
        rw [← hσ, zetaEntireCompletion_eq_mul hs0 hs1, hΛ]
        simp only [norm_mul]

/-- **The zeros of the completed Riemann zeta function are infinite in number.** The zero
multiset `zetaZeroMult` has infinite support. -/
theorem infinite_support_zetaZeroMult : (Function.support zetaZeroMult).Infinite := by
  intro hfin
  have hzeros : {z | zetaEntireCompletion z = 0}.Finite :=
    hfin.subset fun z hz ↦ zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hz
  obtain ⟨P, Q, hQ, hξ⟩ :=
    orderLE_zetaEntireCompletion.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros
      differentiable_zetaEntireCompletion hzeros
  -- With finitely many zeros `ξ` would be `O(exp (c ‖s‖))`, but it is at least `n! / π ^ (n + 1)`
  -- at `2n + 2`.
  obtain ⟨c, hc⟩ :=
    exists_isBigO_polynomial_eval_mul_cexp_of_natDegree_le_one (P := P) (by simpa using hQ)
  rw [← funext hξ] at hc
  have hs_norm (n : ℕ) : ‖(2 * n + 2 : ℂ)‖ = 2 * n + 2 := by
    simpa using norm_natCast (α := ℂ) (2 * n + 2)
  have hs : Tendsto (fun n : ℕ ↦ (2 * n + 2 : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp_rw [hs_norm]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  refine not_isBigO_exp_mul_norm_of_factorial_le hs (fun n ↦ (hs_norm n).le) Real.pi_pos.le
    Real.pi_pos.le (fun n _ ↦ ?_) c hc
  have hlow := factorial_div_pi_pow_le_norm_zetaEntireCompletion n
  rw [div_le_iff₀ (by positivity)] at hlow
  linear_combination hlow

end TauCeti.LFunctions
