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
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# `L`-series of completely multiplicative functions

For a completely multiplicative arithmetic function `f : ArithmeticFunction ℂ` and a point `s` of
absolute convergence of its `L`-series, this file proves the two identities that Mathlib has for
Dirichlet characters (`DirichletCharacter.LSeries_eq_exp_LSeries`,
`DirichletCharacter.LSeries_twist_vonMangoldt_eq`):

* the `L`-series of `f` is the exponential of the `L`-series of `n ↦ f n * Λ n / log n`, the
  logarithm of its Euler product, so it does not vanish;
* to the right of the abscissa of absolute convergence, the negative logarithmic derivative of
  the `L`-series of `f` is the `L`-series of `n ↦ f n * Λ n`.

The proofs follow Mathlib's for Dirichlet characters
(`DirichletCharacter.LSeries_eulerProduct_exp_log`,
`DirichletCharacter.eulerProduct_log_eq_LSeries`, `DirichletCharacter.LSeries_eq_exp_LSeries` and
`DirichletCharacter.LSeries_twist_vonMangoldt_eq`). Of the properties of a character, they use
complete multiplicativity and absolute convergence at `s`, which are the hypotheses here, so the
bound by `1` and the half-plane `1 < re s` are not needed. The Liouville function and
`n ↦ n ^ (it)` are covered; they are not Dirichlet characters.

## Main results

* `ArithmeticFunction.IsCompletelyMultiplicative.LSeries_eulerProduct_exp_log`: at a point of
  absolute convergence, `exp (∑' p, -log (1 - f p * p ^ (-s))) = LSeries f s`.
* `ArithmeticFunction.IsCompletelyMultiplicative.LSeries_ne_zero`: `LSeries f s ≠ 0` at a point
  of absolute convergence.
* `ArithmeticFunction.IsCompletelyMultiplicative.eulerProduct_log_eq_LSeries`: at a point of
  absolute convergence, `∑' p, -log (1 - f p * p ^ (-s))` is the `L`-series of
  `n ↦ f n * Λ n / log n`.
* `ArithmeticFunction.IsCompletelyMultiplicative.LSeries_eq_exp_LSeries`: the exponential
  identity.
* `ArithmeticFunction.IsCompletelyMultiplicative.convolution_mul_vonMangoldt`:
  `(f Λ) ⍟ f = f log`, for every completely multiplicative `f`.
* `ArithmeticFunction.LSeriesSummable_mul_vonMangoldt`: for every `f : ℕ → ℂ`, the `L`-series of
  `n ↦ f n * Λ n` converges absolutely to the right of the abscissa of absolute convergence of
  `f`.
* `ArithmeticFunction.IsCompletelyMultiplicative.LSeries_mul_vonMangoldt_eq`: the
  logarithmic-derivative identity.
-/

public section

open Complex ArithmeticFunction
open scoped LSeries.notation

namespace ArithmeticFunction

/-- To the right of the abscissa of absolute convergence of `f : ℕ → ℂ`, the `L`-series of
`n ↦ f n * Λ n` converges absolutely. -/
theorem LSeriesSummable_mul_vonMangoldt {f : ℕ → ℂ} {s : ℂ}
    (hs : LSeries.abscissaOfAbsConv f < s.re) : LSeriesSummable (fun n ↦ f n * (Λ n : ℂ)) s := by
  -- The terms are bounded by those of `n ↦ log n * f n`, because `0 ≤ Λ n ≤ log n`.
  refine Summable.of_norm ((LSeriesSummable_logMul_of_lt_re hs).norm.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ LSeries.norm_term_le s ?_)
  rw [LSeries.logMul, norm_mul, norm_mul, norm_real, ← natCast_log, norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_of_nonneg vonMangoldt_nonneg).le.trans
    (vonMangoldt_le_log.trans (Real.le_norm_self _))) (norm_nonneg _)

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

/-- The terms of the `L`-series of a completely multiplicative `f` are the values of the
homomorphism `n ↦ f n * n ^ (-s)`. -/
private theorem term_eq_lSeriesSummandHom (hf : f.IsCompletelyMultiplicative) (s : ℂ) (n : ℕ) :
    LSeries.term f s n = hf.lSeriesSummandHom s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, _root_.map_zero]
  · rw [LSeries.term_of_ne_zero hn, lSeriesSummandHom_apply, cpow_neg, div_eq_mul_inv]

/-- At a point of absolute convergence, the homomorphism `n ↦ f n * n ^ (-s)` is absolutely
summable. -/
private theorem summable_norm_lSeriesSummandHom (hf : f.IsCompletelyMultiplicative)
    (hs : LSeriesSummable f s) : Summable (‖hf.lSeriesSummandHom s ·‖) := by
  simpa only [← hf.term_eq_lSeriesSummandHom s] using hs.norm

/-- The Euler product of the `L`-series of a completely multiplicative function at a point of
absolute convergence, as the exponential of a sum of logarithms over the primes. The proof is
adapted from Mathlib's `DirichletCharacter.LSeries_eulerProduct_exp_log`. -/
theorem LSeries_eulerProduct_exp_log (hf : f.IsCompletelyMultiplicative)
    (hs : LSeriesSummable f s) :
    exp (∑' p : Nat.Primes, -Complex.log (1 - f p * (p : ℂ) ^ (-s))) = LSeries f s := by
  simpa only [LSeries, hf.term_eq_lSeriesSummandHom s, lSeriesSummandHom_apply] using
    EulerProduct.exp_tsum_primes_log_eq_tsum (hf.summable_norm_lSeriesSummandHom hs)

/-- The `L`-series of a completely multiplicative function does not vanish at a point of absolute
convergence. -/
theorem LSeries_ne_zero (hf : f.IsCompletelyMultiplicative) (hs : LSeriesSummable f s) :
    LSeries f s ≠ 0 := by
  rw [← hf.LSeries_eulerProduct_exp_log hs]
  exact exp_ne_zero _

/-- For a completely multiplicative `f` and a point `s` of absolute convergence, the sum over the
primes of `-log (1 - f p * p ^ (-s))`, the logarithm of the Euler product, is the `L`-series of
`n ↦ f n * Λ n / log n`. The proof is adapted from Mathlib's
`DirichletCharacter.eulerProduct_log_eq_LSeries`, with the character replaced by `f` and its two
uses of the bound by `1` replaced by absolute convergence at `s`. -/
theorem eulerProduct_log_eq_LSeries (hf : f.IsCompletelyMultiplicative)
    (hs : LSeriesSummable f s) :
    ∑' p : Nat.Primes, -Complex.log (1 - f p * (p : ℂ) ^ (-s)) =
      LSeries (fun n ↦ f n * Λ n / Real.log n) s := by
  have hsum := hf.summable_norm_lSeriesSummandHom hs
  -- A summable homomorphism has norm less than `1` at every prime.
  have hpow_le (p : Nat.Primes) : ‖f p * (p : ℂ) ^ (-s)‖ < 1 :=
    Summable.norm_lt_one (f := (hf.lSeriesSummandHom s : ℕ →* ℂ)) hsum.of_norm p.prop.one_lt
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
      · -- The terms are bounded by those of the `L`-series of `f`, because `0 ≤ Λ n ≤ log n`.
        refine Summable.comp_injective (f := F) (Summable.of_norm_bounded hsum fun n ↦ ?_)
          Subtype.coe_injective
        have hΛ : ‖Λ n‖ / ‖Real.log n‖ ≤ 1 :=
          div_le_one_of_le₀ ((Real.norm_of_nonneg vonMangoldt_nonneg).le.trans
            (vonMangoldt_le_log.trans (Real.le_norm_self _))) (norm_nonneg _)
        simp only [F]
        rw [lSeriesSummandHom_apply, norm_mul, norm_mul, norm_div, norm_mul, norm_real,
          norm_real, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (norm_nonneg _) hΛ) (norm_nonneg _)
    _ = _ := by
      simp only [div_eq_mul_inv _ (_ ^ _), ← cpow_neg]
      suffices (Function.support F) ⊆ {n | IsPrimePow n} from
        tsum_subtype_eq_of_support_subset this
      intro n hn
      contrapose hn
      simp [F, vonMangoldt_eq_zero_iff.mpr hn]

/-- For a completely multiplicative `f` and a point `s` of absolute convergence, the `L`-series
of `f` is the exponential of the `L`-series of `n ↦ f n * Λ n / log n`. -/
theorem LSeries_eq_exp_LSeries (hf : f.IsCompletelyMultiplicative) (hs : LSeriesSummable f s) :
    exp (LSeries (fun n ↦ f n * Λ n / Real.log n) s) = LSeries f s := by
  rw [← hf.eulerProduct_log_eq_LSeries hs, hf.LSeries_eulerProduct_exp_log hs]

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

/-- For a completely multiplicative `f` and `s` to the right of the abscissa of absolute
convergence of `f`, the `L`-series of `n ↦ f n * Λ n` is the negative logarithmic derivative of
the `L`-series of `f`. -/
theorem LSeries_mul_vonMangoldt_eq (hf : f.IsCompletelyMultiplicative)
    (hs : LSeries.abscissaOfAbsConv f < s.re) :
    LSeries (fun n ↦ f n * (Λ n : ℂ)) s = -deriv (LSeries f) s / LSeries f s := by
  have hsum : LSeriesSummable f s := LSeriesSummable_of_abscissaOfAbsConv_lt_re hs
  rw [eq_div_iff (hf.LSeries_ne_zero hsum),
    ← LSeries_convolution' (LSeriesSummable_mul_vonMangoldt hs) hsum,
    hf.convolution_mul_vonMangoldt, LSeries_deriv hs, neg_neg]
  exact LSeries_congr (fun _ ↦ by simp [mul_comm, LSeries.logMul]) s

end IsCompletelyMultiplicative

end ArithmeticFunction
