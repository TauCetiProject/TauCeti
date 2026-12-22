/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.ExpLog
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Euler products over the primes of a number field with bounded coefficients

Let `K` be a number field and `a` a complex function on the height-one primes `𝔭` of `𝓞 K` with
`‖a 𝔭‖ ≤ 1`. This file studies the Euler product

`P(a, s) = ∏_𝔭 (1 - a(𝔭) N(𝔭) ^ (-s))⁻¹`,

`TauCeti.primeEulerProduct a s`, on the half-plane `Re s > 1`. The coefficients need not come
from a multiplicative function on ideals, and they may vanish at infinitely many primes, so this
is more general than the Euler products of `TauCeti.MultiplicativeIdealWeight`.

For `Re s > 1` the local ratios `a(𝔭) N(𝔭) ^ (-s)` are absolutely summable and have modulus at
most `1/2`, so the product converges unconditionally, is the exponential of the convergent sum
`∑_𝔭 -log (1 - a(𝔭) N(𝔭) ^ (-s))` of principal logarithms, and is nonzero. For `Re s ≥ 2` that
sum is bounded by `3 [K : ℚ]`, because `‖log (1 + z)‖ ≤ 3/2 ‖z‖` for `‖z‖ ≤ 1/2` and
`∑_𝔭 N(𝔭) ^ (-2) ≤ [K : ℚ]` (`TauCeti.tsum_absNorm_rpow_neg_two_le`). Setting finitely many
coefficients to zero divides the product by the corresponding factors. Finally, when `a(𝔭) = χ(𝔭)`
for a completely multiplicative `χ` on the ideals of `𝓞 K` with `‖χ‖ ≤ 1`, the product is the
Dirichlet series `∑_I χ(I) N(I) ^ (-s)` over the nonzero ideals; this comes from the analytic
Euler product `TauCeti.EulerProductData.hasProd_eulerFactor` already in the library.

## Main definitions

* `TauCeti.primeEulerProduct a s`: the Euler product `∏_𝔭 (1 - a(𝔭) N(𝔭) ^ (-s))⁻¹`.

## Main results

* `TauCeti.hasProd_primeEulerProduct`: unconditional convergence for `Re s > 1`.
* `TauCeti.primeEulerProduct_conj`: `P(conj ∘ a, conj s) = conj P(a, s)`.
* `TauCeti.primeEulerProduct_eq_exp`: the product is `exp (∑_𝔭 -log (1 - a(𝔭) N(𝔭) ^ (-s)))`,
  and `TauCeti.primeEulerProduct_ne_zero`: it does not vanish.
* `TauCeti.continuousOn_tsum_neg_log_one_sub_div_absNorm_cpow` and
  `TauCeti.continuousOn_primeEulerProduct`: the sum of the logarithms and the product are
  continuous in real `s > 1`.
* `TauCeti.abs_log_norm_primeEulerProduct_le`: `|log ‖P(a, s)‖| ≤ 3 [K : ℚ]` for `Re s ≥ 2`.
* `TauCeti.primeEulerProduct_indicator_compl_mul_prod` and
  `TauCeti.primeEulerProduct_union_compl_mul_sdiff`: deleting finitely many local Euler factors
  multiplies the partial Euler product by an explicit finite product of inverse local factors.
* `TauCeti.primeEulerProduct_swap_finset`: for any `s₀` with `Re s₀ > 0`, swapping two excluded
  finite sets of primes multiplies the partial Euler product by a factor analytic at `s₀` (using
  analyticity and nonvanishing of each individual local Euler factor,
  `TauCeti.analyticAt_one_sub_div_absNorm_cpow` and `TauCeti.one_sub_div_absNorm_cpow_ne_zero`).
* `TauCeti.hasSum_primeEulerProduct`: for a completely multiplicative `χ` with `‖χ‖ ≤ 1`, the
  Dirichlet series of `χ` over the nonzero ideals sums to `P(χ, s)`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), file `src/Lib/ClassField/HeckeL/EulerProduct.lean`: `New.eulerProd`, `New.eulerProd_eq_exp`,
`New.hasProd_eulerProd`, `New.eulerProd_erase`, `New.eulerProd_ne_zero_and_abs_log_norm_le` and
`New.hasSum_eulerProd`. Here the product is Mathlib's `tprod` for complex `s`, rather than an
exponential of a sum extended by continuity from real `s > 1`, and the identification with the
Dirichlet series reuses the library's ideal Euler product instead of a sieve.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §8.
-/

public section

open NumberField IsDedekindDomain Complex
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- The modulus of `x N(𝔭) ^ (-s)` is `‖x‖ N(𝔭) ^ (-Re s)`. -/
theorem IsDedekindDomain.HeightOneSpectrum.norm_div_absNorm_cpow (𝔭 : HeightOneSpectrum (𝓞 K))
    (x s : ℂ) :
    ‖x / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ = ‖x‖ * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s.re) := by
  rw [norm_div, norm_natCast_cpow_of_pos (Ideal.one_lt_absNorm 𝔭.ne_bot 𝔭.isPrime.ne_top).pos,
    Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-- The norm power `N(𝔭) ^ s` never vanishes, since `N(𝔭) ≠ 0`. -/
theorem IsDedekindDomain.HeightOneSpectrum.natCast_absNorm_cpow_ne_zero
    (𝔭 : HeightOneSpectrum (𝓞 K)) (s : ℂ) : (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl 𝔭.natCast_absNorm_ne_zero)

namespace TauCeti

/-- **The Euler product with coefficients `a`** over the height-one primes of `𝓞 K`:
`∏_𝔭 (1 - a(𝔭) N(𝔭) ^ (-s))⁻¹`, as Mathlib's unconditional product `tprod`. For `‖a 𝔭‖ ≤ 1` and
`Re s > 1` the product converges (`TauCeti.hasProd_primeEulerProduct`); elsewhere `tprod` takes its
junk value. -/
noncomputable def primeEulerProduct (a : HeightOneSpectrum (𝓞 K) → ℂ) (s : ℂ) : ℂ :=
  ∏' 𝔭 : HeightOneSpectrum (𝓞 K), (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹

variable {a : HeightOneSpectrum (𝓞 K) → ℂ} {s : ℂ}

/-- The defining formula of `TauCeti.primeEulerProduct`. -/
theorem primeEulerProduct_def (a : HeightOneSpectrum (𝓞 K) → ℂ) (s : ℂ) :
    primeEulerProduct a s =
      ∏' 𝔭 : HeightOneSpectrum (𝓞 K), (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹ := by
  rw [primeEulerProduct]

/-- With zero coefficients every Euler factor is `1`, so the Euler product is `1`. -/
@[simp]
theorem primeEulerProduct_zero (s : ℂ) :
    primeEulerProduct (0 : HeightOneSpectrum (𝓞 K) → ℂ) s = 1 := by
  simp [primeEulerProduct_def]

open scoped ComplexConjugate in
/-- Conjugating the coefficients and the point conjugates the Euler product:
`P(conj ∘ a, conj s) = conj P(a, s)`. -/
theorem primeEulerProduct_conj (a : HeightOneSpectrum (𝓞 K) → ℂ) (s : ℂ) :
    primeEulerProduct (fun 𝔭 ↦ conj (a 𝔭)) (conj s) = conj (primeEulerProduct a s) := by
  -- the Euler factors are conjugated, as `N(𝔭) ^ conj s = conj (N(𝔭) ^ s)` for real `N(𝔭) > 0`
  have h_factor (𝔭 : HeightOneSpectrum (𝓞 K)) :
      (1 - conj (a 𝔭) / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ conj s)⁻¹ =
        conj ((1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹) := by
    have harg : (Ideal.absNorm 𝔭.asIdeal : ℂ).arg ≠ Real.pi := by
      rw [natCast_arg]
      exact Real.pi_ne_zero.symm
    rw [cpow_conj _ _ harg, map_natCast, map_inv₀, map_sub, map_one, map_div₀]
  simp_rw [primeEulerProduct_def, h_factor]
  -- an unconditional product commutes with conjugation, a continuous ring automorphism
  exact (Function.LeftInverse.map_tprod _ continuous_conj continuous_conj conj_conj).symm

/-! ### Bounds for the local ratios

The bounds are stated for a coefficient `x` with `‖x‖ ≤ N(𝔭) ^ c`. Coefficients of modulus at most
`1` are the case `c = 0`, and the Frobenius eigenvalues of a system pure of weight `w` are the case
`c = w/2`. -/

/-- If `‖x‖ ≤ N(𝔭) ^ c` and `σ + c ≤ Re s`, the local ratio `x N(𝔭) ^ (-s)` has modulus at most
`N(𝔭) ^ (-σ)`. -/
theorem norm_div_absNorm_cpow_le_rpow_neg {𝔭 : HeightOneSpectrum (𝓞 K)} {x : ℂ} {c σ : ℝ}
    (hx : ‖x‖ ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ c) (hσ : σ + c ≤ s.re) :
    ‖x / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-σ) := by
  have hq : (1 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := one_le_two.trans (two_le_absNorm_asIdeal_real 𝔭)
  rw [𝔭.norm_div_absNorm_cpow]
  calc ‖x‖ * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s.re)
      ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ c * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s.re) := by gcongr
    _ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (c + -s.re) := (Real.rpow_add (by positivity) _ _).symm
    _ ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le hq (by linarith)

/-- If `‖x‖ ≤ N(𝔭) ^ c` and `Re s ≥ 1 + c`, the local ratio `x N(𝔭) ^ (-s)` has modulus at most
`1/2`, since `N(𝔭) ≥ 2`. -/
theorem norm_div_absNorm_cpow_le_half {𝔭 : HeightOneSpectrum (𝓞 K)} {x : ℂ} {c : ℝ}
    (hx : ‖x‖ ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ c) (hs : 1 + c ≤ s.re) :
    ‖x / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ ≤ 1 / 2 :=
  (norm_div_absNorm_cpow_le_rpow_neg hx hs).trans
    (Real.rpow_neg_le_half (two_le_absNorm_asIdeal_real 𝔭) le_rfl)

/-- For `Re s > 1` and `‖a‖ ≤ 1` the local ratios `a(𝔭) N(𝔭) ^ (-s)` are absolutely summable. -/
theorem summable_norm_div_absNorm_cpow (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 1 < s.re) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ ‖a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ :=
  (summable_absNorm_rpow_primes_of_one_lt hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun 𝔭 ↦ norm_div_absNorm_cpow_le_rpow_neg ((ha 𝔭).trans_eq (Real.rpow_zero _).symm)
      (add_zero _).le

/-- If `‖x‖ ≤ N(𝔭) ^ c` and `Re s ≥ 1 + c`, the Euler factor `1 - x N(𝔭) ^ (-s)` lies in the slit
plane, where the principal logarithm is continuous. -/
theorem one_sub_div_absNorm_cpow_mem_slitPlane {𝔭 : HeightOneSpectrum (𝓞 K)} {x : ℂ} {c : ℝ}
    (hx : ‖x‖ ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ c) (hs : 1 + c ≤ s.re) :
    1 - x / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s ∈ slitPlane :=
  one_sub_mem_slitPlane_of_norm_lt_one
    ((norm_div_absNorm_cpow_le_half hx hs).trans_lt one_half_lt_one)

/-- For `Re s > 1` and `‖a‖ ≤ 1` the logarithms of the Euler factors are summable. -/
theorem summable_neg_log_one_sub_div_absNorm_cpow (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 1 < s.re) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      -log (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s) :=
  (summable_norm_div_absNorm_cpow ha hs).of_norm.clog_one_sub.neg

/-- If `‖x‖ ≤ N(𝔭) ^ c`, `Re s ≥ 1 + c` and `Re s ≥ σ + c`, the logarithm of the Euler factor
`(1 - x N(𝔭) ^ (-s))⁻¹` has modulus at most `3/2 N(𝔭) ^ (-σ)`, since `‖log (1 + z)‖ ≤ 3/2 ‖z‖` for
`‖z‖ ≤ 1/2`. -/
theorem norm_neg_log_one_sub_div_absNorm_cpow_le {𝔭 : HeightOneSpectrum (𝓞 K)} {x : ℂ} {c σ : ℝ}
    (hx : ‖x‖ ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ c) (hs : 1 + c ≤ s.re) (hσ : σ + c ≤ s.re) :
    ‖-log (1 - x / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)‖ ≤
      3 / 2 * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-σ) := by
  rw [norm_neg, sub_eq_add_neg]
  refine (norm_log_one_add_half_le_self
    (by rw [norm_neg]; exact norm_div_absNorm_cpow_le_half hx hs)).trans ?_
  rw [norm_neg]
  exact mul_le_mul_of_nonneg_left (norm_div_absNorm_cpow_le_rpow_neg hx hσ) (by norm_num)

/-- **Convergence of the Euler product in exponential form.** For `Re s > 1` and `‖a‖ ≤ 1` the
product of the factors `(1 - a(𝔭) N(𝔭) ^ (-s))⁻¹` converges unconditionally to the exponential of
the sum of their principal logarithms. -/
theorem hasProd_exp_tsum_neg_log (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 1 < s.re) :
    HasProd (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹)
      (exp (∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        -log (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s))) := by
  have hsum := (summable_neg_log_one_sub_div_absNorm_cpow ha hs).neg
  simp only [neg_neg] at hsum
  have hprod := hasProd_of_hasSum_log
    (fun 𝔭 ↦ slitPlane_ne_zero (one_sub_div_absNorm_cpow_mem_slitPlane
      ((ha 𝔭).trans_eq (Real.rpow_zero _).symm) (by linarith))) hsum.hasSum
  rw [tsum_neg, exp_neg]
  exact hprod.inv₀ (exp_ne_zero _)

/-- **The Euler product converges** for `Re s > 1` and `‖a‖ ≤ 1`. -/
theorem hasProd_primeEulerProduct (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 1 < s.re) :
    HasProd (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹)
      (primeEulerProduct a s) := by
  rw [primeEulerProduct_def, (hasProd_exp_tsum_neg_log ha hs).tprod_eq]
  exact hasProd_exp_tsum_neg_log ha hs

/-- **The Euler product as an exponential.** For `Re s > 1` and `‖a‖ ≤ 1`,
`P(a, s) = exp (∑_𝔭 -log (1 - a(𝔭) N(𝔭) ^ (-s)))`. -/
theorem primeEulerProduct_eq_exp (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 1 < s.re) :
    primeEulerProduct a s = exp (∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      -log (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)) :=
  (hasProd_exp_tsum_neg_log ha hs).tprod_eq

/-- **The Euler product does not vanish** for `Re s > 1` and `‖a‖ ≤ 1`. -/
theorem primeEulerProduct_ne_zero (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 1 < s.re) :
    primeEulerProduct a s ≠ 0 := by
  rw [primeEulerProduct_eq_exp ha hs]
  exact exp_ne_zero _

/-- The sum of the logarithms of the Euler factors is continuous in real `s > 1`, by dominated
convergence against `∑_𝔭 3/2 N(𝔭) ^ (-σ)` for `1 < σ < s`. -/
theorem continuousOn_tsum_neg_log_one_sub_div_absNorm_cpow (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) :
    ContinuousOn (fun s : ℝ ↦ ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      -log (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (s : ℂ))) (Set.Ioi 1) := by
  intro s₀ hs₀
  rw [Set.mem_Ioi] at hs₀
  obtain ⟨σ, hσ, hσs⟩ := exists_between hs₀
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun 𝔭 ↦ 3 / 2 * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-σ))
    ((summable_absNorm_rpow_primes_of_one_lt hσ).mul_left _) (fun 𝔭 ↦ ?_) ?_
  · have hpow : Continuous fun t : ℝ ↦ (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (t : ℂ) :=
      continuous_ofReal.const_cpow (Or.inl 𝔭.natCast_absNorm_ne_zero)
    have hcont : ContinuousAt (fun t : ℝ ↦ 1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (t : ℂ))
        s₀ :=
      (continuous_const.sub (continuous_const.div hpow
        fun t ↦ 𝔭.natCast_absNorm_cpow_ne_zero t)).continuousAt
    exact (hcont.clog (one_sub_div_absNorm_cpow_mem_slitPlane
      ((ha 𝔭).trans_eq (Real.rpow_zero _).symm) (by rw [ofReal_re]; linarith))).neg
  · filter_upwards [Ici_mem_nhds hσs] with t (ht : σ ≤ t) 𝔭
    exact norm_neg_log_one_sub_div_absNorm_cpow_le
      ((ha 𝔭).trans_eq (Real.rpow_zero _).symm) (by rw [ofReal_re]; linarith)
      (by rw [ofReal_re]; linarith)

/-- **The Euler product is continuous** in real `s > 1`, as the exponential of the continuous sum
of the logarithms of its factors. -/
theorem continuousOn_primeEulerProduct (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) :
    ContinuousOn (fun s : ℝ ↦ primeEulerProduct a s) (Set.Ioi 1) :=
  (continuousOn_tsum_neg_log_one_sub_div_absNorm_cpow ha).cexp.congr fun s (hs : 1 < s) ↦
    primeEulerProduct_eq_exp ha (by rwa [ofReal_re])

/-- **A bound for the Euler product depending only on `K`.** For `Re s ≥ 2` and `‖a‖ ≤ 1`,
`|log ‖P(a, s)‖| ≤ 3 [K : ℚ]`: each logarithm has modulus at most `3/2 N(𝔭) ^ (-2)`, and
`∑_𝔭 N(𝔭) ^ (-2) ≤ [K : ℚ]`. -/
theorem abs_log_norm_primeEulerProduct_le (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 2 ≤ s.re) :
    |Real.log ‖primeEulerProduct a s‖| ≤ 3 * Module.finrank ℚ K := by
  have hs1 : 1 < s.re := one_lt_two.trans_le hs
  have hsum2 := summable_absNorm_rpow_primes_of_one_lt (K := K) one_lt_two
  -- each logarithm is bounded by `3/2 N(𝔭) ^ (-2)`
  have hbound := tsum_of_norm_bounded (hsum2.mul_left (3 / 2)).hasSum
    fun 𝔭 ↦ norm_neg_log_one_sub_div_absNorm_cpow_le
      ((ha 𝔭).trans_eq (Real.rpow_zero _).symm) (by linarith) (by linarith)
  rw [tsum_mul_left] at hbound
  rw [primeEulerProduct_eq_exp ha hs1, norm_exp, Real.log_exp]
  calc |(∑' 𝔭 : HeightOneSpectrum (𝓞 K),
          -log (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)).re|
      ≤ ‖∑' 𝔭 : HeightOneSpectrum (𝓞 K),
          -log (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)‖ := abs_re_le_norm _
    _ ≤ 3 / 2 * Module.finrank ℚ K :=
        hbound.trans (mul_le_mul_of_nonneg_left tsum_absNorm_rpow_neg_two_le (by norm_num))
    _ ≤ 3 * Module.finrank ℚ K := by
        have : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
        linarith

/-- **Deleting finitely many Euler factors.** For `Re s > 1`, `‖a‖ ≤ 1` and a finite set `Q` of
primes, setting the coefficients at `Q` to zero divides the Euler product by the factors at `Q`:
`P(a 1_{Qᶜ}, s) · ∏_{𝔭 ∈ Q} (1 - a(𝔭) N(𝔭) ^ (-s))⁻¹ = P(a, s)`. -/
theorem primeEulerProduct_indicator_compl_mul_prod (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 1 < s.re)
    (Q : Finset (HeightOneSpectrum (𝓞 K))) :
    primeEulerProduct ((Q : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator a) s *
        ∏ 𝔭 ∈ Q, (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹ =
      primeEulerProduct a s := by
  classical
  set g : HeightOneSpectrum (𝓞 K) → ℂ := fun 𝔭 ↦ (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹
  have ha' (𝔭 : HeightOneSpectrum (𝓞 K)) :
      ‖(Q : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator a 𝔭‖ ≤ 1 :=
    (norm_indicator_le_norm_self a 𝔭).trans (ha 𝔭)
  -- the factors at `Q`, and `1` elsewhere
  have hQ : HasProd ((Q : Set (HeightOneSpectrum (𝓞 K))).mulIndicator g) (∏ 𝔭 ∈ Q, g 𝔭) := by
    have h : HasProd ((Q : Set (HeightOneSpectrum (𝓞 K))).mulIndicator g)
        (∏ 𝔭 ∈ Q, (Q : Set (HeightOneSpectrum (𝓞 K))).mulIndicator g 𝔭) :=
      hasProd_prod_of_ne_finset_one fun 𝔭 h𝔭 ↦
        Set.mulIndicator_of_notMem (Finset.mem_coe.not.mpr h𝔭) g
    rwa [Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ Set.mulIndicator_of_mem (Finset.mem_coe.mpr h𝔭) g] at h
  refine ((hasProd_primeEulerProduct ha' hs).mul hQ).unique ?_
  convert hasProd_primeEulerProduct ha hs using 1
  funext 𝔭
  by_cases h𝔭 : 𝔭 ∈ (Q : Set (HeightOneSpectrum (𝓞 K)))
  · simp [g, h𝔭]
  · simp [g, h𝔭]

/-- Every local Euler factor `s ↦ 1 - a N(𝔭) ^ (-s)` is analytic at every complex point `s₀`. -/
theorem analyticAt_one_sub_div_absNorm_cpow (a : ℂ) (𝔭 : HeightOneSpectrum (𝓞 K)) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ 1 - a / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s) s₀ := by
  have hpow : Differentiable ℂ (fun s : ℂ ↦ (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s) :=
    differentiable_id.const_cpow (Or.inl 𝔭.natCast_absNorm_ne_zero)
  have hdiff : Differentiable ℂ (fun s : ℂ ↦ 1 - a / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s) :=
    (differentiable_const _).sub
      ((differentiable_const _).div hpow fun s ↦ 𝔭.natCast_absNorm_cpow_ne_zero s)
  exact hdiff.analyticAt s₀

/-- For `‖a‖ ≤ 1` and `Re s > 0`, the local Euler factor `1 - a N(𝔭) ^ (-s)` is nonzero. -/
theorem one_sub_div_absNorm_cpow_ne_zero {a : ℂ} (ha : ‖a‖ ≤ 1) (𝔭 : HeightOneSpectrum (𝓞 K))
    {s : ℂ} (hs : 0 < s.re) : 1 - a / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s ≠ 0 := by
  have hnorm := Ideal.one_lt_absNorm 𝔭.ne_bot 𝔭.isPrime.ne_top
  have hnorm_gt : 1 < ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ := by
    rw [Complex.norm_natCast_cpow_of_pos hnorm.pos]
    exact Real.one_lt_rpow (Nat.one_lt_cast.mpr hnorm) hs
  have hlt : ‖a / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (zero_lt_one.trans hnorm_gt)).mpr (ha.trans_lt hnorm_gt)
  exact sub_ne_zero.mpr fun h ↦ hlt.ne (by rw [← h, norm_one])

/-- Deleting the Euler factors at `B \ A` from the partial Euler product outside `A` yields the
partial Euler product outside `A ∪ B`. -/
theorem primeEulerProduct_union_compl_mul_sdiff [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hs : 1 < s.re) (A B : Finset (HeightOneSpectrum (𝓞 K))) :
    primeEulerProduct (((A ∪ B : Finset (HeightOneSpectrum (𝓞 K))) : Set _)ᶜ.indicator a) s *
        ∏ 𝔭 ∈ B \ A, (1 - a 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹ =
      primeEulerProduct ((A : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator a) s := by
  have hind : ((A ∪ B : Finset (HeightOneSpectrum (𝓞 K))) : Set _)ᶜ.indicator a =
      ((B \ A : Finset (HeightOneSpectrum (𝓞 K))) : Set _)ᶜ.indicator
        ((A : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator a) := by
    funext v; by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> simp [hvA, hvB]
  have h := primeEulerProduct_indicator_compl_mul_prod
    (a := (A : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator a)
    (fun v ↦ (norm_indicator_le_norm_self a v).trans (ha v)) hs (B \ A)
  rw [hind]
  refine (congrArg _ (Finset.prod_congr rfl fun v hv ↦ ?_)).symm.trans h
  simp [Set.indicator_of_mem (Set.mem_compl (Finset.mem_sdiff.mp hv).2)]

/-- For each complex point `s₀` with `0 < s₀.re`, swapping the excluded finite set of primes in a
partial Euler product multiplies it by a factor `R` that is analytic at `s₀`. -/
theorem primeEulerProduct_swap_finset (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1)
    (T S : Finset (HeightOneSpectrum (𝓞 K))) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R s₀ ∧
      ∀ s : ℂ, 1 < s.re →
        primeEulerProduct ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator a) s =
          primeEulerProduct ((T : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator a) s * R s := by
  classical
  let f (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
    1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ s
  let R (s : ℂ) : ℂ := (∏ v ∈ S \ T, f v s) * (∏ v ∈ T \ S, (f v s)⁻¹)
  have hR₁ : AnalyticAt ℂ (fun s ↦ ∏ v ∈ S \ T, f v s) s₀ := by
    convert Finset.analyticAt_prod (S \ T) fun v _ ↦ analyticAt_one_sub_div_absNorm_cpow (a v) v s₀
    simp [f]
  have hR₂ : AnalyticAt ℂ (fun s ↦ ∏ v ∈ T \ S, (f v s)⁻¹) s₀ := by
    convert Finset.analyticAt_prod (T \ S) fun v _ ↦
      (analyticAt_one_sub_div_absNorm_cpow (a v) v s₀).inv
        (one_sub_div_absNorm_cpow_ne_zero (ha v) v hs₀)
    simp [f]
  refine ⟨R, hR₁.mul hR₂, fun s hs ↦ ?_⟩
  have h1 := primeEulerProduct_union_compl_mul_sdiff ha hs S T
  have h2 := primeEulerProduct_union_compl_mul_sdiff ha hs T S
  rw [Finset.union_comm T S] at h2
  have hne : ∏ v ∈ S \ T, f v s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦
      one_sub_div_absNorm_cpow_ne_zero (ha v) v (zero_lt_one.trans hs)
  rw [← h1, ← h2]
  simp only [R, Finset.prod_inv_distrib]
  dsimp only [f] at hne ⊢
  field_simp [hne]

/-! ### Completely multiplicative coefficients -/

/-- The Euler-product data of a completely multiplicative function on the ideals of `𝓞 K`. -/
private noncomputable def eulerProductDataOf (χ : Ideal (𝓞 K) →*₀ ℂ) : EulerProductData K where
  toIdealArithmeticFunction := IdealArithmeticFunction.restrict χ
  isMultiplicative := ⟨by rw [IdealArithmeticFunction.restrict_apply, OneMemClass.coe_one, map_one],
    fun _ ↦ by simp⟩

/-- The local Euler factor of a completely multiplicative function is geometric. -/
private theorem eulerFactor_eulerProductDataOf (χ : Ideal (𝓞 K) →*₀ ℂ) (P : HeightOneSpectrum (𝓞 K))
    (hP : ‖χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s‖ < 1) :
    (eulerProductDataOf χ).eulerFactor P s =
      (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ := by
  rw [EulerProductData.eulerFactor_eq_tsum, ← tsum_geometric_of_norm_lt_one hP]
  refine tsum_congr fun e ↦ ?_
  rw [idealTerm_def]
  simp only [eulerProductDataOf, IdealArithmeticFunction.restrict_apply]
  rw [P.absNorm_primeIdealPow, P.coe_primeIdealPow, map_pow, Nat.cast_pow,
    ← natCast_cpow_natCast_mul, cpow_nat_mul, div_pow]

/-- **The Euler product of a completely multiplicative function.** For a completely
multiplicative `χ` on the ideals of `𝓞 K` with `‖χ‖ ≤ 1` and `Re s > 1`, the Dirichlet series
`∑_I χ(I) N(I) ^ (-s)` over the nonzero ideals sums to the Euler product with coefficients
`χ(𝔭)`. -/
theorem hasSum_primeEulerProduct (χ : Ideal (𝓞 K) →*₀ ℂ) (hχ : ∀ I, ‖χ I‖ ≤ 1)
    (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ ↦ χ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)
      (primeEulerProduct (fun 𝔭 ↦ χ 𝔭.asIdeal) s) := by
  set D := eulerProductDataOf χ
  have hsum : Summable (idealTerm K D.toIdealArithmeticFunction s) :=
    summable_idealTerm_of_bounded_of_one_lt_re (C := 1)
      (fun I ↦ by simpa [D, eulerProductDataOf] using hχ I) hs
  have hfac (P : HeightOneSpectrum (𝓞 K)) :
      D.eulerFactor P s = (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ :=
    eulerFactor_eulerProductDataOf χ P ((norm_div_absNorm_cpow_le_half
      ((hχ P.asIdeal).trans_eq (Real.rpow_zero _).symm) (by linarith)).trans_lt one_half_lt_one)
  have hprod := D.hasProd_eulerFactor hsum
  simp only [hfac] at hprod
  rw [(hasProd_primeEulerProduct (fun 𝔭 ↦ hχ 𝔭.asIdeal) hs).unique hprod,
    LSeries_normCoeff K hsum]
  exact hsum.hasSum.congr_fun fun I ↦ by
    simp [idealTerm_def, D, eulerProductDataOf]

end TauCeti
