/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The completed Riemann zeta function has infinitely many zeros

The zero multiset `TauCeti.LFunctions.zetaZeroMult` of the completed Riemann zeta function `Λ`
has infinite support (`TauCeti.LFunctions.infinite_support_zetaZeroMult`). Sums over the zeros
that are positive termwise, such as the Li coefficients under the Riemann hypothesis, are then
positive as soon as the terms vanish at only finitely many zeros.

## Proof outline

Two growth rates of `ξ = zetaEntireCompletion`, twice Riemann's ξ-function, are compared along
the even integers. On the one hand `ξ(2n + 2) = (2n + 2) (2n + 1) π^(-(n + 1)) n! ζ(2n + 2)` with
`ζ(2n + 2) ≥ 1`, so `‖ξ(2n + 2)‖ ≥ n! / π^(n + 1)`
(`TauCeti.LFunctions.factorial_div_pi_pow_le_norm_zetaEntireCompletion`). On the other hand
`ξ` has order at most one, so with finitely many zeros it would be `P(s) exp(a + b s)` for a
polynomial `P`, and `‖ξ(2n + 2)‖` would grow at most exponentially in `n`.
Since `n!` outgrows every exponential, there are infinitely many zeros.

## References

* E. C. Titchmarsh, rev. D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*, 2nd ed.,
  §2.12.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 12.
-/

public section

open Complex Filter Topology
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
    rw [Gammaℝ_def, hhalf, hhalf', Gamma_nat_eq_factorial, cpow_neg, cpow_natCast]
    push_cast
    ring
  -- The factors `σ (σ - 1)` and `ζ(σ)` both have norm at least one.
  have hpoly : 1 ≤ ‖((σ : ℝ) : ℂ) * ((σ : ℝ) - 1)‖ := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (by nlinarith)]
    nlinarith
  have hζ : 1 ≤ ‖riemannZeta σ‖ := (one_lt_riemannZeta_re hσ1).le.trans (re_le_norm _)
  have hnorm : ‖zetaEntireCompletion (2 * n + 2)‖ =
      ‖((σ : ℝ) : ℂ) * ((σ : ℝ) - 1)‖ *
        ((n ! : ℝ) / Real.pi ^ (n + 1) * ‖riemannZeta σ‖) := by
    rw [← hσ, zetaEntireCompletion_eq_mul hs0 hs1, hΛ, hΓσ, norm_mul (_ * _) (_ * _),
      norm_mul (((n ! : ℝ) / Real.pi ^ (n + 1) : ℝ) : ℂ), norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hnorm]
  calc (n ! : ℝ) / Real.pi ^ (n + 1)
      = 1 * ((n ! : ℝ) / Real.pi ^ (n + 1) * 1) := by ring
    _ ≤ _ := by gcongr

/-- If `ξ` were `P(s) exp(Q(s))` with `P` and `Q` polynomials and `Q` of degree at most one, then
`n!` would be at most exponential in `n`. -/
private theorem exists_factorial_le_mul_pow_of_eq_polynomial_eval_mul_cexp
    {P Q : Polynomial ℂ} (hQ : Q.natDegree ≤ 1)
    (hξ : ∀ z, zetaEntireCompletion z = P.eval z * exp (Q.eval z)) :
    ∃ K B : ℝ, ∀ᶠ n : ℕ in atTop, (n ! : ℝ) ≤ K * B ^ n := by
  set s : ℕ → ℂ := fun n ↦ 2 * n + 2
  have hs_norm (n : ℕ) : ‖s n‖ = 2 * n + 2 := by
    have : s n = ((2 * n + 2 : ℝ) : ℂ) := by simp [s]
    rw [this, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hs : Tendsto s atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp_rw [hs_norm]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  obtain ⟨K, hK0, hK⟩ := (P.isBigO_cobounded_pow_natDegree.comp_tendsto hs).exists_pos
  set d := P.natDegree
  set a := Q.coeff 0
  set b := Q.coeff 1
  have hQab (z : ℂ) : Q.eval z = a + b * z := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hQ]
    simp [a, b, add_comm]
  set c := 2 * (d + ‖b‖)
  refine ⟨K * Real.pi * Real.exp (‖a‖ + c), Real.pi * Real.exp c, ?_⟩
  filter_upwards [hK.bound] with n hn
  set x : ℝ := 2 * n + 2 with hx_def
  -- The polynomial factor is at most `K x ^ d ≤ K exp (d x)`.
  have hP : ‖P.eval (s n)‖ ≤ K * Real.exp (d * x) := by
    refine hn.trans ?_
    simp only [Function.comp_apply, norm_pow, hs_norm, Real.exp_natCast_mul]
    gcongr
    linarith [Real.add_one_le_exp x]
  -- The exponential factor is at most `exp (‖a‖ + ‖b‖ x)`.
  have hE : ‖exp (Q.eval (s n))‖ ≤ Real.exp (‖a‖ + ‖b‖ * x) := by
    rw [norm_exp, hQab]
    refine Real.exp_le_exp.mpr ((re_le_norm _).trans ((norm_add_le _ _).trans ?_))
    rw [norm_mul, hs_norm]
  have hlow := factorial_div_pi_pow_le_norm_zetaEntireCompletion n
  rw [show (2 * n + 2 : ℂ) = s n from rfl, hξ, norm_mul, div_le_iff₀ (by positivity)] at hlow
  calc (n ! : ℝ)
      ≤ K * Real.exp (d * x) * Real.exp (‖a‖ + ‖b‖ * x) * Real.pi ^ (n + 1) := by
        refine hlow.trans ?_
        gcongr
    _ = K * Real.pi * Real.exp (‖a‖ + c) * (Real.pi * Real.exp c) ^ n := by
        rw [mul_pow, ← Real.exp_natCast_mul, pow_succ, hx_def]
        have : Real.exp (d * (2 * n + 2)) * Real.exp (‖a‖ + ‖b‖ * (2 * n + 2)) =
            Real.exp (‖a‖ + c) * Real.exp (n * c) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination (K * Real.pi ^ n * Real.pi) * this

/-- **The zeros of the completed Riemann zeta function are infinite in number.** The zero
multiset `zetaZeroMult` has infinite support. -/
theorem infinite_support_zetaZeroMult : (Function.support zetaZeroMult).Infinite := by
  intro hfin
  have hzeros : {z | zetaEntireCompletion z = 0}.Finite :=
    hfin.subset fun z hz ↦ zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hz
  obtain ⟨P, Q, hQ, hξ⟩ :=
    orderLE_zetaEntireCompletion.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros
      differentiable_zetaEntireCompletion hzeros
  obtain ⟨K, B, hKB⟩ := exists_factorial_le_mul_pow_of_eq_polynomial_eval_mul_cexp
    (by simpa using hQ) hξ
  -- `K B ^ n / n!` tends to `0`, but it is eventually at least `1`.
  have hlim : Tendsto (fun n : ℕ ↦ K * (B ^ n / n !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul K
  obtain ⟨n, hn, hlt⟩ := (hKB.and (hlim.eventually (gt_mem_nhds one_pos))).exists
  rw [mul_div_assoc', div_lt_one (by positivity)] at hlt
  exact hlt.not_ge hn

end TauCeti.LFunctions
