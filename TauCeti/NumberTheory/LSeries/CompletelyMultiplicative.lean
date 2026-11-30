/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Convolution
public import TauCeti.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# `L`-series of completely multiplicative functions bounded by one

For a completely multiplicative arithmetic function `f : ArithmeticFunction ℂ` with `‖f n‖ ≤ 1`
for every `n`, and `s` with `1 < re s`, this file proves the two identities that Mathlib has for
Dirichlet characters (`DirichletCharacter.LSeries_eq_exp_LSeries`,
`DirichletCharacter.LSeries_twist_vonMangoldt_eq`):

* the `L`-series of `f` is the exponential of the `L`-series of `n ↦ f n * Λ n / log n`, the
  logarithm of its Euler product;
* the negative logarithmic derivative of the `L`-series of `f` is the `L`-series of
  `n ↦ f n * Λ n`.

The proofs follow Mathlib's for Dirichlet characters
(`DirichletCharacter.LSeries_eulerProduct_exp_log`,
`DirichletCharacter.eulerProduct_log_eq_LSeries`, `DirichletCharacter.LSeries_eq_exp_LSeries` and
`DirichletCharacter.LSeries_twist_vonMangoldt_eq`), with the two properties of a character that
they use, complete multiplicativity and the bound by `1`, as hypotheses. The Liouville function
and `n ↦ n ^ (it)` are covered; they are not Dirichlet characters.

## Main results

* `ArithmeticFunction.IsCompletelyMultiplicative.LSeries_eulerProduct_exp_log`: at a point of
  absolute convergence, `exp (∑' p, -log (1 - f p * p ^ (-s))) = LSeries f s`.
* `ArithmeticFunction.IsCompletelyMultiplicative.eulerProduct_log_eq_LSeries`: for `f` bounded
  by `1` and `1 < re s`, `∑' p, -log (1 - f p * p ^ (-s))` is the `L`-series of
  `n ↦ f n * Λ n / log n`.
* `ArithmeticFunction.IsCompletelyMultiplicative.LSeries_eq_exp_LSeries`: the exponential
  identity. `ArithmeticFunction.IsCompletelyMultiplicative.LSeries_ne_zero`: `LSeries f s ≠ 0`.
* `ArithmeticFunction.IsCompletelyMultiplicative.convolution_mul_vonMangoldt`:
  `(f Λ) ⍟ f = f log`, for every completely multiplicative `f`.
* `ArithmeticFunction.LSeriesSummable_mul_vonMangoldt`: the `L`-series of `n ↦ f n * Λ n`
  converges absolutely on `1 < re s` for every bounded `f : ℕ → ℂ`.
* `ArithmeticFunction.IsCompletelyMultiplicative.LSeries_mul_vonMangoldt_eq`: the
  logarithmic-derivative identity.
-/

public section

open Complex ArithmeticFunction
open scoped LSeries.notation

namespace ArithmeticFunction

/-- For a bounded `f : ℕ → ℂ`, the `L`-series of `n ↦ f n * Λ n` converges absolutely on
`1 < re s`. -/
theorem LSeriesSummable_mul_vonMangoldt {f : ℕ → ℂ} {m : ℝ} (hf : ∀ n, ‖f n‖ ≤ m) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (fun n ↦ f n * (Λ n : ℂ)) s := by
  have hΛ : LSeriesSummable ((m : ℂ) • fun n ↦ (Λ n : ℂ)) s :=
    LSeriesSummable.smul _ (LSeriesSummable_vonMangoldt hs)
  refine Summable.of_norm (hΛ.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ LSeries.norm_term_le s ?_)
  rw [norm_mul, Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hf n).trans ((Real.le_norm_self m).trans_eq (norm_real m).symm)) (norm_nonneg _)

namespace IsCompletelyMultiplicative

variable {f : ArithmeticFunction ℂ} {s : ℂ}

/-- The homomorphism `n ↦ f n * n ^ (-s)` of a completely multiplicative `f`: the summand of its
`L`-series. -/
private noncomputable def lSeriesSummandHom (hf : f.IsCompletelyMultiplicative) (s : ℂ) :
    ℕ →*₀ ℂ where
  toFun n := f n * (n : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp [hf.map_one]
  map_mul' m n := by
    simp only [hf.map_mul, Nat.cast_mul, natCast_mul_cpow]
    ring

private theorem lSeriesSummandHom_apply (hf : f.IsCompletelyMultiplicative) (s : ℂ) (n : ℕ) :
    hf.lSeriesSummandHom s n = f n * (n : ℂ) ^ (-s) := rfl

/-- The Euler product of the `L`-series of a completely multiplicative function at a point of
absolute convergence, as the exponential of a sum of logarithms over the primes. The proof is
adapted from Mathlib's `DirichletCharacter.LSeries_eulerProduct_exp_log`. -/
theorem LSeries_eulerProduct_exp_log (hf : f.IsCompletelyMultiplicative)
    (hs : LSeriesSummable f s) :
    exp (∑' p : Nat.Primes, -Complex.log (1 - f p * (p : ℂ) ^ (-s))) = LSeries f s := by
  have h n : LSeries.term f s n = hf.lSeriesSummandHom s n := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, _root_.map_zero]
    · rw [LSeries.term_of_ne_zero hn, lSeriesSummandHom_apply, cpow_neg, div_eq_mul_inv]
  have hsum : Summable (‖hf.lSeriesSummandHom s ·‖) := by
    simpa only [← h] using hs.norm
  simpa only [LSeries, h, lSeriesSummandHom_apply] using
    EulerProduct.exp_tsum_primes_log_eq_tsum hsum

/-- For a completely multiplicative `f` bounded by `1` and `1 < re s`, the sum over the primes of
`-log (1 - f p * p ^ (-s))`, the logarithm of the Euler product, is the `L`-series of
`n ↦ f n * Λ n / log n`. The proof is adapted from Mathlib's
`DirichletCharacter.eulerProduct_log_eq_LSeries`, with the character replaced by `f`. -/
theorem eulerProduct_log_eq_LSeries (hf : f.IsCompletelyMultiplicative)
    (hbound : ∀ n, ‖f n‖ ≤ 1) (hs : 1 < s.re) :
    ∑' p : Nat.Primes, -Complex.log (1 - f p * (p : ℂ) ^ (-s)) =
      LSeries (fun n ↦ f n * Λ n / Real.log n) s := by
  have hpow_le (p : Nat.Primes) : ‖f p * (p : ℂ) ^ (-s)‖ < 1 := by
    grw [norm_mul, hbound, norm_natCast_cpow_of_pos (mod_cast p.prop.pos), neg_re, one_mul]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.prop.one_lt) (by linarith)
  rw [tsum_congr (fun p ↦ (hasSum_taylorSeries_neg_log' (hpow_le p)).tsum_eq.symm),
    LSeries_def₀ (by simp)]
  let F : ℕ → ℂ := fun n ↦ f n * Λ n / Real.log n * ((n : ℂ) ^ (-s))
  calc
    _ = ∑' (p : Nat.Primes) (k : ℕ), (f (p ^ (k + 1)) * ((p ^ (k + 1) : ℕ) : ℂ) ^ (-s)) *
          Λ (p ^ (k + 1)) / Real.log (p ^ (k + 1)) := by
      refine tsum_congr fun p ↦ tsum_congr fun k ↦ ?_
      have : Complex.log p ≠ 0 := mod_cast p.prop.log_ne_zero
      simp [hf.map_pow, mul_pow, ← cpow_nat_mul, ← natCast_cpow_natCast_mul,
        vonMangoldt_apply_pow, vonMangoldt_apply_prime p.property, field]
    _ = ∑' n : {n : ℕ // IsPrimePow n}, F n := by
      rw [← tsum_primes_pow_eq]
      · exact tsum_congr fun p ↦ tsum_congr fun k ↦ (by unfold F; simp; ring)
      · -- The terms are bounded by `n ^ (-re s)`, a summable series.
        apply Summable.comp_injective _ Subtype.coe_injective (f := F)
        apply Summable.of_norm_bounded_eventually_nat (g := (↑· ^ (-s.re)))
        · simp [hs]
        · filter_upwards [Filter.eventually_gt_atTop 1] with n hn
          simp only [F, norm_mul, norm_div, norm_real, Real.norm_eq_abs]
          grw [hbound, vonMangoldt_le_log]
          have := Real.log_pos (x := n) (mod_cast hn)
          field_simp
          rw [← ofReal_natCast n, norm_cpow_eq_rpow_re_of_nonneg (by simp) (by simp; grind)]
          simp
    _ = _ := by
      simp only [div_eq_mul_inv _ (_ ^ _), ← cpow_neg]
      suffices (Function.support F) ⊆ {n | IsPrimePow n} from
        tsum_subtype_eq_of_support_subset this
      intro n hn
      contrapose hn
      simp [F, vonMangoldt_eq_zero_iff.mpr hn]

/-- For a completely multiplicative `f` bounded by `1` and `1 < re s`, the `L`-series of `f` is
the exponential of the `L`-series of `n ↦ f n * Λ n / log n`. -/
theorem LSeries_eq_exp_LSeries (hf : f.IsCompletelyMultiplicative) (hbound : ∀ n, ‖f n‖ ≤ 1)
    (hs : 1 < s.re) :
    exp (LSeries (fun n ↦ f n * Λ n / Real.log n) s) = LSeries f s := by
  rw [← hf.eulerProduct_log_eq_LSeries hbound hs, hf.LSeries_eulerProduct_exp_log
    (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hbound n) hs)]

/-- The `L`-series of a completely multiplicative function bounded by `1` does not vanish on
`1 < re s`. -/
theorem LSeries_ne_zero (hf : f.IsCompletelyMultiplicative) (hbound : ∀ n, ‖f n‖ ≤ 1)
    (hs : 1 < s.re) : LSeries f s ≠ 0 := by
  rw [← hf.LSeries_eq_exp_LSeries hbound hs]
  exact exp_ne_zero _

/-- For a completely multiplicative `f`, the Dirichlet convolution of `n ↦ f n * Λ n` with `f` is
`n ↦ f n * log n`, because `∑_{d ∣ n} Λ d = log n`. -/
theorem convolution_mul_vonMangoldt (hf : f.IsCompletelyMultiplicative) :
    (fun n ↦ f n * (Λ n : ℂ)) ⍟ ⇑f = fun n ↦ f n * Complex.log n := by
  funext n
  rw [LSeries.convolution_def]
  beta_reduce
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b ↦ f a * (Λ a : ℂ) * f b), ← natCast_log,
    ← vonMangoldt_sum, ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hn : f n = f d * f (n / d) := by
    rw [← hf.map_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [hn]
  ring

/-- For a completely multiplicative `f` bounded by `1` and `1 < re s`, the `L`-series of
`n ↦ f n * Λ n` is the negative logarithmic derivative of the `L`-series of `f`. -/
theorem LSeries_mul_vonMangoldt_eq (hf : f.IsCompletelyMultiplicative)
    (hbound : ∀ n, ‖f n‖ ≤ 1) (hs : 1 < s.re) :
    LSeries (fun n ↦ f n * (Λ n : ℂ)) s = -deriv (LSeries f) s / LSeries f s := by
  have hsum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hbound n) hs
  have habs : LSeries.abscissaOfAbsConv f < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ hbound n⟩).trans_lt (mod_cast hs)
  rw [eq_div_iff (hf.LSeries_ne_zero hbound hs),
    ← LSeries_convolution' (LSeriesSummable_mul_vonMangoldt hbound hs) hsum,
    hf.convolution_mul_vonMangoldt, LSeries_deriv habs, neg_neg]
  exact LSeries_congr (fun _ ↦ by simp [mul_comm, LSeries.logMul]) s

end IsCompletelyMultiplicative

end ArithmeticFunction
