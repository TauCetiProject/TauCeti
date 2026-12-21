/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.NumberTheory.Padics.Exp.Disc
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Eval
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Restricted.Subst

/-!
# The binomial series of `exp (s log (1 + y))` on the `p`-adic disc

Let `K` be a complete normed field over `ℚ_[p]`, hence ultrametric, and `r₀ = p ^ (-1 / (p - 1))`
the radius of the exponential series (`TauCeti.amiceRadius p 0`). For an arbitrary exponent `s ∈ K`,
not necessarily a `p`-adic integer, and a point `y` with `‖y‖ < r₀` and `‖s‖ ‖y‖ < r₀`,

`exp (s log (1 + y)) = ∑ₙ (s choose n) yⁿ`   (`TauCeti.hasSum_choose_mul_pow_exp_mul_log`),

where `s choose n = s (s - 1) ⋯ (s - n + 1) / n!` is Mathlib's `Ring.choose`. For `s` in `ℤ_p`
this is the binomial character `(1 + y) ^ s` of `TauCeti.addChar_of_value_at_one_eq_exp_smul_log`;
for general `s` it is the expansion of the power `y ↦ (1 + y) ^ s` used to extend a `p`-adic weight
analytically, where `s` is a logarithm divided by a power of `p` and may be large.

The proof evaluates the formal identity `exp (s log (1 + X)) = (1 + X) ^ s` of
`PowerSeries.subst_exp_smul_log`. Formal evaluation commutes with substitution in a complete
ultrametric algebra as soon as the inner series is restricted at `‖y‖`, with Gauss norm at most
`‖s‖ ‖y‖`, and the outer series is restricted at that Gauss norm
(`PowerSeries.IsRestricted.hasSum_coeff_subst_smul_pow`). The sharp bounds
`r₀ ^ (n - 1) ≤ ‖n‖` and `r₀ ^ (n - 1) ≤ ‖n!‖` give both.

The coefficients are bounded by `‖s choose n‖ xⁿ ≤ (max ‖s‖ 1 · x / r₀) ^ n`
(`TauCeti.norm_choose_mul_pow_le`): the product `s (s - 1) ⋯ (s - n + 1)` has norm at most
`max ‖s‖ 1 ^ n` by the ultrametric inequality, and `r₀ ^ n ≤ ‖n!‖`. So at a radius `x` with
`max ‖s‖ 1 · x ≤ r₀`, every weighted coefficient has norm at most one.

## Main results

* `TauCeti.norm_choose_mul_pow_le`: `‖s choose n‖ xⁿ ≤ (max ‖s‖ 1 · x / r₀) ^ n`.
* `TauCeti.hasSum_choose_mul_pow_exp_mul_log`: `exp (s log (1 + y)) = ∑ₙ (s choose n) yⁿ`.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.6.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., GTM 58,
  Chapter IV, §1.
-/

public section

open NormedSpace Filter Topology
open scoped Nat

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- **Bound for the generalized binomial coefficients.** For `s ∈ K` and `x ≥ 0`,
`‖s choose n‖ xⁿ ≤ (max ‖s‖ 1 · x / r₀) ^ n`, where `r₀ = p ^ (-1 / (p - 1))`. -/
theorem norm_choose_mul_pow_le [CharZero K] (s : K) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Ring.choose s n‖ * x ^ n ≤ (max ‖s‖ 1 * x / amiceRadius p 0) ^ n := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hr := amiceRadius_pos (p := p) 0
  -- `n! (s choose n) = s (s - 1) ⋯ (s - n + 1)`, a product of factors of norm `≤ max ‖s‖ 1`.
  have hprod : (n ! : K) * Ring.choose s n = ∏ j ∈ Finset.range n, (s - j) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      ← Polynomial.aeval_eq_smeval, ← descPochhammer_eval_eq_prod_range,
      ← descPochhammer_map (algebraMap ℤ K), Polynomial.eval_map_algebraMap]
  have hle : ‖(n ! : K)‖ * ‖Ring.choose s n‖ ≤ max ‖s‖ 1 ^ n := by
    rw [← norm_mul, hprod, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_range])
    calc ‖s - j‖ ≤ max ‖s‖ ‖(j : K)‖ := by
          simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max s (-(j : K))
      _ ≤ max ‖s‖ 1 := max_le_max le_rfl (IsUltrametricDist.norm_natCast_le_one K j)
  -- `r₀ ^ n ≤ ‖n!‖`.
  have hfac : amiceRadius p 0 ^ n ≤ ‖(n ! : K)‖ := by
    simpa [norm_natCast_eq_norm_padic (p := p) (K := K)] using
      amiceRadius_pow_le_norm_factorial (p := p) 0 n
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hr n)]
  calc ‖Ring.choose s n‖ * x ^ n * amiceRadius p 0 ^ n
      ≤ ‖Ring.choose s n‖ * x ^ n * ‖(n ! : K)‖ := by gcongr
    _ = ‖(n ! : K)‖ * ‖Ring.choose s n‖ * x ^ n := by ring
    _ ≤ max ‖s‖ 1 ^ n * x ^ n := by gcongr

/-- The weighted coefficients of the logarithm series `log (1 + X)` at the radius `‖y‖` satisfy
`‖[Xⁿ] log‖ ‖y‖ⁿ ≤ ‖y‖ (‖y‖ / r₀) ^ (n - 1)`. -/
private theorem norm_coeff_log_mul_pow_le [CharZero K] (y : K) (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.log K)‖ * ‖y‖ ^ n ≤
      ‖y‖ * (‖y‖ / amiceRadius p 0) ^ (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := norm_neg_one_pow_div_natCast_smul_pow_le (p := p) y hn
  rwa [Algebra.smul_def, norm_mul, norm_pow, map_div₀, map_pow, map_neg, map_one, map_natCast,
    ← PowerSeries.coeff_log_eq_neg_one_pow_div] at h

/-- On the disc `‖y‖ < r₀`, the logarithm series `log (1 + X)` is restricted at `‖y‖`. -/
private theorem isRestricted_log [CharZero K] {y : K} (hy : ‖y‖ < amiceRadius p 0) :
    (PowerSeries.log K).IsRestricted ‖y‖ := by
  have hr := amiceRadius_pos (p := p) 0
  rw [PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun n ↦ by positivity) (norm_coeff_log_mul_pow_le (p := p) y) ?_
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg y) hr.le)
    ((div_lt_one hr).mpr hy)).comp (tendsto_sub_atTop_nat 1)
  simpa using h.const_mul ‖y‖

/-- On the disc `‖x‖ < r₀`, the exponential series is restricted at `‖x‖`. -/
private theorem isRestricted_exp [CharZero K] [CompleteSpace K] {x : K}
    (hx : ‖x‖ < amiceRadius p 0) :
    (PowerSeries.exp K).IsRestricted ‖x‖ := by
  rw [PowerSeries.isRestricted_iff]
  have h := tendsto_zero_iff_norm_tendsto_zero.mp
    (expSeries_hasSum_exp_of_norm_lt hx).summable.tendsto_cofinite_zero
  refine h.congr fun n ↦ ?_
  rw [Algebra.smul_def, norm_mul, norm_pow, norm_algebraMap', PowerSeries.coeff_exp, one_div,
    map_inv₀, map_natCast, norm_inv, norm_inv, norm_natCast_eq_norm_padic (p := p) (K := K)]

/-- **The binomial series of `exp (s log (1 + y))`.** In a complete normed field over
`ℚ_[p]`, for `s ∈ K` and `y` with `‖y‖ < r₀` and `‖s‖ ‖y‖ < r₀`, the binomial series
`∑ₙ (s choose n) yⁿ` converges to `exp (s log (1 + y))`. -/
theorem hasSum_choose_mul_pow_exp_mul_log [CharZero K] [CompleteSpace K] {s y : K}
    (hy : ‖y‖ < amiceRadius p 0) (hsy : ‖s‖ * ‖y‖ < amiceRadius p 0) :
    HasSum (fun n ↦ Ring.choose s n * y ^ n) (exp (s * log (1 + y))) := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hr := amiceRadius_pos (p := p) 0
  have hlog := isRestricted_log (p := p) hy
  -- The inner series `s log (1 + X)` is restricted at `‖y‖`, with Gauss norm at most `‖s‖ ‖y‖`.
  have hg : (s • PowerSeries.log K).IsRestricted ‖y‖ := hlog.smul s
  have hgρ : (s • PowerSeries.log K).gaussNorm norm ‖y‖ ≤ ‖s‖ * ‖y‖ := by
    rw [PowerSeries.gaussNorm_eq]
    refine ciSup_le fun n ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_coeff_log_mul_pow_le (p := p) y n).trans ?_)
      (norm_nonneg s)
    exact mul_le_of_le_one_right (norm_nonneg y)
      (pow_le_one₀ (div_nonneg (norm_nonneg y) hr.le) ((div_le_one hr).mpr hy.le))
  -- The outer series `exp` is restricted at `‖s‖ ‖y‖ = ‖s y‖ < r₀`.
  have hf : (PowerSeries.exp K).IsRestricted (‖s‖ * ‖y‖) := by
    simpa only [norm_mul] using isRestricted_exp (p := p) (x := s * y) (by rwa [norm_mul])
  have h := hg.hasSum_coeff_subst_smul_pow (PowerSeries.HasSubst.log.smul' s) hgρ hf le_rfl
  rw [PowerSeries.subst_exp_smul_log, hlog.evalAt_smul s le_rfl, PowerSeries.evalAt_log,
    PowerSeries.evalAt_exp, smul_eq_mul] at h
  simpa only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] using h

end TauCeti
