/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The completed Riemann zeta function has infinitely many zeros

The zero multiset `TauCeti.LFunctions.zetaZeroMult` of the completed Riemann zeta function `Λ`
has infinite support (`TauCeti.LFunctions.infinite_support_zetaZeroMult`). Sums over the zeros
whose terms are nonnegative, such as the Li coefficients under the Riemann hypothesis, are then
positive as soon as the terms vanish at only finitely many zeros.

Reflecting one such zero about the critical line shows that a zero-free right
half-plane for zeta must have boundary at real part at least one half.

## Proof outline

Two growth rates of the entire function `E = zetaEntireCompletion`, equal to `s (s - 1) Λ(s)`
for `s ≠ 0, 1` (twice Riemann's ξ-function `TauCeti.LFunctions.riemannXi`), are compared along
the even integers. On the one hand `E(2n + 2) = (2n + 2) (2n + 1) π^(-(n + 1)) n! ζ(2n + 2)` with
`ζ(2n + 2) ≥ 1`, so `‖E(2n + 2)‖ ≥ n! / π^(n + 1)`
(`TauCeti.LFunctions.factorial_div_pi_pow_le_norm_zetaEntireCompletion`). On the other hand
`E` has order at most one, so with finitely many zeros it would be `P(s) exp(a + b s)` for a
polynomial `P`, and `‖E(2n + 2)‖` would grow at most exponentially in `n`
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

/-- Along the even integers,
`zetaEntireCompletion (2n + 2) = (2n + 2) (2n + 1) π^(-(n + 1)) n! ζ(2n + 2)` is at least
`n! / π^(n + 1)` in norm. -/
theorem factorial_div_pi_pow_le_norm_zetaEntireCompletion (n : ℕ) :
    (n ! : ℝ) / Real.pi ^ (n + 1) ≤ ‖zetaEntireCompletion (2 * n + 2)‖ := by
  have hre : (2 * n + 2 : ℂ).re = 2 * n + 2 := by simp
  have hs0 : (2 * n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
  have hs1 : (2 * n + 2 : ℂ) ≠ 1 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 1)
  have hΓ : Gammaℝ (2 * n + 2) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hre]; positivity)
  -- The factors `s (s - 1)` and `ζ(s)` at `s = 2n + 2` both have norm at least one.
  have hpoly : 1 ≤ ‖(2 * n + 2 : ℂ) * (2 * n + 2 - 1)‖ := by
    rw [show (2 * n + 2 : ℂ) * (2 * n + 2 - 1) = ((2 * n + 2) * (2 * n + 1) : ℕ) by
      push_cast; ring, norm_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hΛ : completedRiemannZeta (2 * n + 2) = Gammaℝ (2 * n + 2) * riemannZeta (2 * n + 2) := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hΓ]
  have hζ : 1 ≤ ‖riemannZeta (2 * n + 2)‖ := by
    have h := one_lt_riemannZeta_re (σ := 2 * n + 2) (by linarith [n.cast_nonneg (α := ℝ)])
    push_cast at h
    exact h.le.trans (re_le_norm _)
  rw [zetaEntireCompletion_eq_mul hs0 hs1, hΛ, norm_mul, norm_mul (Gammaℝ _)]
  calc (n ! : ℝ) / Real.pi ^ (n + 1) = 1 * (‖Gammaℝ (2 * n + 2)‖ * 1) := by
        simp [Gammaℝ_two_mul_natCast_add_two, abs_of_pos Real.pi_pos]
    _ ≤ _ := by gcongr

/-- **The zeros of the completed Riemann zeta function are infinite in number.** The zero
multiset `zetaZeroMult` has infinite support. -/
theorem infinite_support_zetaZeroMult : (Function.support zetaZeroMult).Infinite := by
  intro hfin
  have hzeros : {z | zetaEntireCompletion z = 0}.Finite :=
    hfin.subset fun z hz ↦ zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hz
  obtain ⟨P, Q, hQ, hξ⟩ :=
    orderLE_zetaEntireCompletion.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros
      differentiable_zetaEntireCompletion hzeros
  -- With finitely many zeros `zetaEntireCompletion` would be `O(exp (c ‖s‖))`, but it is at least
  -- `n! / π ^ (n + 1)` at `2n + 2`.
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

/-- A zero-free right half-plane for zeta cannot extend past the critical line.
A nontrivial zero and its reflection have real parts adding to one. -/
theorem one_half_le_of_zeroFreeRightOf_riemannZeta {θ : ℝ}
    (h : ZeroFreeRightOf θ riemannZeta) : 1 / 2 ≤ θ := by
  obtain ⟨ρ, hρ⟩ := infinite_support_zetaZeroMult.nonempty
  have hb (s : ℂ) (hs : zetaZeroMult s ≠ 0) : s.re ≤ θ :=
    le_of_not_gt fun hlt ↦ zeroFreeRightOf_riemannZeta_iff.mp h s hlt
      (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hs).1
  have hr := hb (1 - ρ) (by rwa [zetaZeroMult_one_sub])
  rw [sub_re, one_re] at hr
  linarith [hb ρ hρ]

end TauCeti.LFunctions
