/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.OfLocalPowerSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.LocalBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Data
import TauCeti.NumberTheory.ArithmeticFunction.LFunction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# The Euler product of the `L`-series of a Weierstrass curve

Let `W` be a Weierstrass curve over a number field `K`. Mathlib's `WeierstrassCurve.LFunction` is
the formal Dirichlet series `∑ aₙ n⁻ˢ` obtained by multiplying out, over the height-one primes `𝔭`
of `𝓞 K`, the local factors `1 / f_𝔭(N𝔭⁻ˢ)`, where `f_𝔭` is the local polynomial
`1 - a_𝔭 T + N𝔭 T²`, `1 - T`, `1 + T` or `1` according to the reduction type of `W` at `𝔭`. Its
`L`-series `WeierstrassCurve.LSeries` converges absolutely on `Re s > 3/2`. This file proves that
on this half-plane the `L`-series *is* the analytic Euler product
`L(W, s) = ∏_𝔭 f_𝔭(N𝔭⁻ˢ)⁻¹`, unconditionally over the primes, and deduces that it does not vanish
there, and that it is a positive real number at real `s > 3/2`.

The coefficients are first regrouped by ideals: `WeierstrassCurve.eulerProductData` is the
multiplicative ideal arithmetic function whose local power series at `𝔭` is `1 / f_𝔭(T)`, and its
norm-regrouped coefficients are those of `WeierstrassCurve.LFunction`. The Hasse bound on the
inverse roots of `f_𝔭` bounds its value at a nonzero ideal `I` by `d(I) √N(I)`, where `d(I)` is
the number of ideal divisors of `I`, so its ideal-indexed Dirichlet series converges absolutely on
`Re s > 3/2`, and the analytic Euler product of `TauCeti.EulerProductData` applies.

The local factor at `𝔭` is `1 / ((1 - α N𝔭⁻ˢ)(1 - β N𝔭⁻ˢ))` with `|α|, |β| ≤ √N𝔭`, which is finite
and nonzero as soon as `Re s > 1/2`. An absolutely convergent product of nonzero factors that tend
to `1` is nonzero, which gives the nonvanishing. At real `s` each local polynomial value is real,
and positive because it does not vanish on the segment from `T = 0`, where it is `1`, to
`T = N𝔭⁻ˢ`; a limit of products of positive numbers that is nonzero is positive.

No ellipticity is assumed: all three statements hold for the formal `L`-function of every
Weierstrass equation over a number field.

## Main definitions

* `WeierstrassCurve.eulerProductData`: the ideal coefficients of the `L`-function of `W`.

## Main results

* `WeierstrassCurve.normCoeff_eulerProductData`: their norm-regrouped coefficients are those of
  `WeierstrassCurve.LFunction`.
* `WeierstrassCurve.norm_eulerProductData_apply_le`: `|a(I)| ≤ d(I) √N(I)` for every nonzero ideal.
* `WeierstrassCurve.eulerFactor_eulerProductData`: the local Euler factor is `f_𝔭(N𝔭⁻ˢ)⁻¹`.
* `WeierstrassCurve.aeval_localPolynomial_ne_zero` and `WeierstrassCurve.aeval_localPolynomial_pos`:
  `f_𝔭(N𝔭⁻ˢ)` is nonzero on `Re s > 1/2`, and positive at real `s > 1/2`.
* `WeierstrassCurve.hasProd_LSeries` and `WeierstrassCurve.LSeries_eq_tprod`: the Euler product
  on `Re s > 3/2`.
* `WeierstrassCurve.LSeries_ne_zero`: the `L`-series does not vanish on `Re s > 3/2`.
* `WeierstrassCurve.LSeries_pos`: it is a positive real number at real `s > 3/2`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Appendix C, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII.
-/

public section

open Polynomial IsDedekindDomain NumberField TauCeti

open scoped nonZeroDivisors ComplexOrder

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)

/-! ### The ideal coefficients -/

/-- The **ideal coefficients of the `L`-function** of `W`: the Euler-product data over `K` whose
local power series at a height-one prime `𝔭` is the local power series `1 / f_𝔭(T)` of `W` over the
completion at `𝔭`, with integer coefficients regarded as complex numbers. Its norm-regrouped
coefficients are those of `WeierstrassCurve.LFunction`
(`WeierstrassCurve.normCoeff_eulerProductData`). -/
noncomputable def eulerProductData : EulerProductData K :=
  .ofLocalPowerSeries
    (fun P ↦ PowerSeries.map (Int.castRingHom ℂ)
      ((W.baseChange (P.adicCompletion K)).localPowerSeries (P.adicCompletionIntegers K)))
    fun P ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_localPowerSeries, map_one]

/-- The local power series of `W.eulerProductData` at `𝔭` is the local power series of `W` over the
completion at `𝔭`. -/
@[simp]
theorem localPowerSeries_eulerProductData (P : HeightOneSpectrum (𝓞 K)) :
    W.eulerProductData.localPowerSeries P = PowerSeries.map (Int.castRingHom ℂ)
      ((W.baseChange (P.adicCompletion K)).localPowerSeries (P.adicCompletionIntegers K)) :=
  EulerProductData.localPowerSeries_ofLocalPowerSeries _ P

/-- The value of `W.eulerProductData` at the prime power `𝔭 ^ n` is the `n`-th coefficient of the
local power series of `W` at `𝔭`. -/
@[simp]
theorem eulerProductData_primeIdealPow (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    W.eulerProductData (P.primeIdealPow n) =
      PowerSeries.coeff n
        ((W.baseChange (P.adicCompletion K)).localPowerSeries (P.adicCompletionIntegers K)) := by
  rw [← EulerProductData.coeff_localPowerSeries, localPowerSeries_eulerProductData,
    PowerSeries.coeff_map, eq_intCast]

/-- **The ideal coefficients regroup to the `L`-function**: summing `W.eulerProductData` over the
ideals of norm `n` gives the `n`-th coefficient of `WeierstrassCurve.LFunction`. -/
theorem normCoeff_eulerProductData (n : ℕ) :
    normCoeff K W.eulerProductData.toIdealArithmeticFunction n = W.LFunction n := by
  have hcard (P : HeightOneSpectrum (𝓞 K)) :
      Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers K)) =
        Ideal.absNorm P.asIdeal :=
    P.natCard_residueField_adicCompletionIntegers_eq_absNorm
  have : Northcott fun P : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers K)) := by
    simp_rw [hcard]
    infer_instance
  rw [EulerProductData.normCoeff_eq_eulerProduct, LFunction]
  refine ((Int.castRingHom ℂ).map_arithmeticFunction_eulerProduct_apply (fun P m ↦ ?_)
    (ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries _ _
      fun _ ↦ constantCoeff_localPowerSeries _ _) n).symm
  -- Both local factors are `ofPowerSeries (N𝔭)` of the same series, up to the cast `ℤ → ℂ`.
  have hq := NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [EulerProductData.localArithmeticFactor_def, localPowerSeries_eulerProductData, hcard]
  by_cases hm : ∃ k, Ideal.absNorm P.asIdeal ^ k = m
  · obtain ⟨k, rfl⟩ := hm
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hq,
      ArithmeticFunction.ofPowerSeries_apply_pow hq, PowerSeries.coeff_map]
  · rw [ArithmeticFunction.ofPowerSeries_apply_eq_zero_of_not_exists_pow_eq hq _ hm,
      ArithmeticFunction.ofPowerSeries_apply_eq_zero_of_not_exists_pow_eq hq _ hm, map_zero]

/-- The `L`-series of the norm-regrouped ideal coefficients is the `L`-series of `W`. -/
theorem LSeries_normCoeff_eulerProductData :
    LSeries (normCoeff K W.eulerProductData.toIdealArithmeticFunction) = W.LSeries := by
  funext s
  rw [WeierstrassCurve.LSeries]
  congr 1
  funext n
  exact W.normCoeff_eulerProductData n

/-! ### Absolute convergence over ideals -/

/-- **The coefficient bound over ideals**: `|a(I)| ≤ d(I) √N(I)`, where `d(I)` is the number of
ideal divisors of `I`. This is the ideal form of `WeierstrassCurve.abs_LFunction_apply_le`. -/
theorem norm_eulerProductData_apply_le (I : (Ideal (𝓞 K))⁰) :
    ‖W.eulerProductData I‖ ≤
      (Ideal.divisorsAntidiagonal I).card * √(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
  -- The majorant `d(I) N(I) ^ (1 / 2)` is multiplicative: compare at prime powers.
  set g : IdealArithmeticFunction K :=
    (IdealArithmeticFunction.convolution 1 1 : IdealArithmeticFunction K) *
      (MultiplicativeIdealWeight.normTwist (-(1 / 2)) 1).toIdealArithmeticFunction with hg_def
  have hg : g.IsMultiplicative :=
    (IdealArithmeticFunction.isMultiplicative_one.convolution
      IdealArithmeticFunction.isMultiplicative_one).mul
      (MultiplicativeIdealWeight.isMultiplicative_toIdealArithmeticFunction _)
  have hsqrt (J : (Ideal (𝓞 K))⁰) :
      ‖(MultiplicativeIdealWeight.normTwist (-(1 / 2)) 1).toIdealArithmeticFunction J‖ =
        √(Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    have hJ : (J : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
    simp only [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.normTwist_apply, MultiplicativeIdealWeight.one_apply, hJ,
      ↓reduceIte, one_mul, neg_neg]
    rw [Complex.norm_natCast_cpow_of_pos (Ideal.absNorm_pos_of_nonZeroDivisors J),
      Real.sqrt_eq_rpow]
    norm_num
  have hnorm (J : (Ideal (𝓞 K))⁰) :
      ‖g J‖ = (Ideal.divisorsAntidiagonal J).card * √(Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    rw [hg_def, Pi.mul_apply, norm_mul, IdealArithmeticFunction.convolution_one_one_apply,
      Complex.norm_natCast, hsqrt]
  rw [← hnorm]
  refine W.eulerProductData.isMultiplicative.norm_apply_le hg (fun P n ↦ ?_) I
  -- At `𝔭 ^ n` the majorant is `(n + 1) √N𝔭 ^ n`, the local Hasse bound.
  have hgP : ‖g (P.primeIdealPow n)‖ = (n + 1) * √(Ideal.absNorm P.asIdeal : ℝ) ^ n := by
    rw [hg_def, Pi.mul_apply, norm_mul, IdealArithmeticFunction.convolution_primeIdealPow, hsqrt,
      HeightOneSpectrum.absNorm_primeIdealPow]
    simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
      Complex.norm_natCast]
    simp [Real.sqrt_eq_rpow, Real.rpow_pow_comm]
  rw [eulerProductData_primeIdealPow, Complex.norm_intCast, hgP,
    ← P.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := K)]
  exact (W.baseChange (P.adicCompletion K)).abs_coeff_localPowerSeries_le _ n

/-- **The ideal-indexed Dirichlet series of `W` converges absolutely on `Re s > 3/2`.** It is
dominated by the series of `ζ_K(s - 1/2)²`. -/
theorem summable_idealTerm_eulerProductData {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable (idealTerm K W.eulerProductData.toIdealArithmeticFunction s) := by
  have h₁ : Summable (idealTerm K (1 : IdealArithmeticFunction K) (s - 1 / 2)) :=
    summable_idealTerm_one_iff.mpr (by
      rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
      linarith)
  refine Summable.of_norm_bounded (summable_idealTerm_convolution h₁ h₁).norm fun I ↦ ?_
  have hN : (0 : ℝ) < Ideal.absNorm (I : Ideal (𝓞 K)) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  rw [norm_idealTerm, norm_idealTerm, IdealArithmeticFunction.convolution_one_one_apply,
    Complex.norm_natCast, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
    Real.rpow_sub hN, div_div_eq_mul_div, Real.rpow_div_two_eq_sqrt _ hN.le, Real.rpow_one]
  exact div_le_div_of_nonneg_right (W.norm_eulerProductData_apply_le I) (by positivity)

/-! ### The local Euler factors -/

/-- For `Re s > 1/2` the parameter `N𝔭⁻ˢ` has modulus less than `1 / √N𝔭`, so it lies inside the
disc on which the inverse local polynomial, with inverse roots of modulus at most `√N𝔭`,
converges. -/
private theorem norm_mul_absNorm_cpow_neg_lt_one (P : HeightOneSpectrum (𝓞 K)) {s : ℂ}
    (hs : 1 / 2 < s.re) {γ : ℂ} (hγ : ‖γ‖ ≤ √(Ideal.absNorm P.asIdeal : ℝ)) :
    ‖γ * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hP := NumberField.HeightOneSpectrum.one_lt_absNorm P
  have hP' : (1 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast hP
  have hlt : √(Ideal.absNorm P.asIdeal : ℝ) * ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hP), Complex.neg_re,
      Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hP' (by linarith)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hγ (norm_nonneg _)).trans_lt hlt

/-- At real `s = σ` the parameter `N ^ (-s)` is the real number `N ^ (-σ)`. -/
private theorem natCast_cpow_neg_ofReal (N : ℕ) (σ : ℝ) :
    (N : ℂ) ^ (-(σ : ℂ)) = (((N : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]

/-- The real values of an integer polynomial are its complex values at real arguments. -/
private theorem ofReal_aeval (p : ℤ[X]) (t : ℝ) : ((aeval t p : ℝ) : ℂ) = aeval (t : ℂ) p := by
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply]

/-- The real-variable form of `norm_mul_absNorm_cpow_neg_lt_one`: for real `σ > 1/2` and
`t ∈ [0, N𝔭 ^ (-σ)]`, `‖γ t‖ < 1` whenever `‖γ‖ ≤ √N𝔭`. -/
private theorem norm_mul_ofReal_lt_one (P : HeightOneSpectrum (𝓞 K)) {σ : ℝ} (hσ : 1 / 2 < σ)
    {γ : ℂ} (hγ : ‖γ‖ ≤ √(Ideal.absNorm P.asIdeal : ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))) : ‖γ * t‖ < 1 := by
  have hγx := norm_mul_absNorm_cpow_neg_lt_one P (s := σ) (by simpa using hσ) hγ
  rw [natCast_cpow_neg_ofReal] at hγx
  refine lt_of_le_of_lt ?_ hγx
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (abs_le_abs_of_nonneg ht.1 ht.2) (norm_nonneg γ)

/-- The factorization `f_𝔭 = (1 - α T)(1 - β T)` of the local polynomial of `W` at `𝔭` over `ℂ`,
with `|α|, |β| ≤ √N𝔭`. -/
private theorem exists_map_localPolynomial_eq_mul_of_absNorm (P : HeightOneSpectrum (𝓞 K)) :
    ∃ α β : ℂ, ‖α‖ ≤ √(Ideal.absNorm P.asIdeal : ℝ) ∧ ‖β‖ ≤ √(Ideal.absNorm P.asIdeal : ℝ) ∧
      ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)).map
        (Int.castRingHom ℂ) = (1 - C α * X) * (1 - C β * X) := by
  simpa only [P.natCard_residueField_adicCompletionIntegers_eq_absNorm] using
    (W.baseChange (P.adicCompletion K)).exists_map_localPolynomial_eq_mul
      (P.adicCompletionIntegers K)

/-- If the local polynomial is `(1 - α T)(1 - β T)` over `ℂ`, its value at `z` is
`(1 - α z)(1 - β z)`. -/
private theorem aeval_localPolynomial_eq_mul (P : HeightOneSpectrum (𝓞 K)) {α β : ℂ}
    (hf : ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)).map
      (Int.castRingHom ℂ) = (1 - C α * X) * (1 - C β * X)) (z : ℂ) :
    aeval z ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)) =
      (1 - α * z) * (1 - β * z) := by
  rw [← eval_map_algebraMap, algebraMap_int_eq, hf]
  simp

/-- **The local Euler factor of `W` at `𝔭`** is `f_𝔭(N𝔭⁻ˢ)⁻¹` on `Re s > 1/2`, where `f_𝔭` is the
local polynomial of `W` over the completion at `𝔭`. -/
theorem eulerFactor_eulerProductData (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 / 2 < s.re) :
    W.eulerProductData.eulerFactor P s = (aeval ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
      ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)))⁻¹ := by
  obtain ⟨α, β, hα, hβ, hf⟩ := W.exists_map_localPolynomial_eq_mul_of_absNorm P
  set x := (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)
  have hαx : ‖α * x‖ < 1 := norm_mul_absNorm_cpow_neg_lt_one P hs hα
  have hβx : ‖β * x‖ < 1 := norm_mul_absNorm_cpow_neg_lt_one P hs hβ
  -- The local series is the product of the geometric series in `α x` and `β x`.
  have hcoeff (e : ℕ) : W.eulerProductData.toIdealArithmeticFunction (P.primeIdealPow e) =
      ∑ p ∈ Finset.antidiagonal e, α ^ p.1 * β ^ p.2 := by
    rw [← EulerProductData.coeff_localPowerSeries, localPowerSeries_eulerProductData,
      map_localPowerSeries_eq_mk_pow_mul_mk_pow _ _ hf, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
  rw [EulerProductData.eulerFactor_eq_tsum]
  calc ∑' e, idealTerm K W.eulerProductData.toIdealArithmeticFunction s (P.primeIdealPow e)
      = ∑' e, ∑ p ∈ Finset.antidiagonal e, (α * x) ^ p.1 * (β * x) ^ p.2 := by
        refine tsum_congr fun e ↦ ?_
        rw [IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg, hcoeff e,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.mem_antidiagonal.mp hp]
        ring
    _ = (∑' i, (α * x) ^ i) * ∑' j, (β * x) ^ j :=
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          (summable_norm_geometric_of_norm_lt_one hαx)
          (summable_norm_geometric_of_norm_lt_one hβx)).symm
    _ = _ := by
        rw [tsum_geometric_of_norm_lt_one hαx, tsum_geometric_of_norm_lt_one hβx,
          W.aeval_localPolynomial_eq_mul P hf, mul_inv]

/-- **The local polynomial does not vanish at `N𝔭⁻ˢ`** for `Re s > 1/2`: its inverse roots have
modulus at most `√N𝔭`. -/
theorem aeval_localPolynomial_ne_zero (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 / 2 < s.re) :
    aeval ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
      ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)) ≠ 0 := by
  obtain ⟨α, β, hα, hβ, hf⟩ := W.exists_map_localPolynomial_eq_mul_of_absNorm P
  have h (γ : ℂ) (hγ : ‖γ‖ ≤ √(Ideal.absNorm P.asIdeal : ℝ)) :
      1 - γ * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) ≠ 0 := fun h0 ↦ by
    simpa [← sub_eq_zero.mp h0] using norm_mul_absNorm_cpow_neg_lt_one P hs hγ
  rw [W.aeval_localPolynomial_eq_mul P hf]
  exact mul_ne_zero (h α hα) (h β hβ)

/-- **The local polynomial is positive at `N𝔭⁻ˢ` for real `s > 1/2`.** It is `1` at `T = 0` and
does not vanish on the segment from `0` to `N𝔭⁻ˢ`. -/
theorem aeval_localPolynomial_pos (P : HeightOneSpectrum (𝓞 K)) {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 < aeval ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ))
      ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)) := by
  set f := (W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)
  obtain ⟨α, β, hα, hβ, hf⟩ := W.exists_map_localPolynomial_eq_mul_of_absNorm P
  have hN : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm P).trans' zero_lt_one
  set x := (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)
  -- The real values of `f` are the complex values `(1 - α t)(1 - β t)`.
  have hreal (t : ℝ) : ((aeval t f : ℝ) : ℂ) = (1 - α * t) * (1 - β * t) := by
    rw [ofReal_aeval, W.aeval_localPolynomial_eq_mul P hf]
  -- On `[0, x]` the factors `1 - α t`, `1 - β t` stay away from `0`.
  have hne (t : ℝ) (ht : t ∈ Set.Icc 0 x) : aeval t f ≠ 0 := by
    have hx (γ : ℂ) (hγ : ‖γ‖ ≤ √(Ideal.absNorm P.asIdeal : ℝ)) : 1 - γ * t ≠ 0 := fun h0 ↦ by
      simpa [← sub_eq_zero.mp h0] using norm_mul_ofReal_lt_one P hσ hγ ht
    intro h0
    have := hreal t
    rw [h0, Complex.ofReal_zero] at this
    exact mul_ne_zero (hx α hα) (hx β hβ) this.symm
  have hf0 : aeval (0 : ℝ) f = 1 := by exact_mod_cast (by simpa using hreal 0)
  -- A sign change on `[0, x]` would produce a zero there.
  by_contra hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (Real.rpow_nonneg hN.le _)
    (Polynomial.continuous_aeval f).continuousOn
    (⟨not_lt.mp hle, hf0 ▸ zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  exact hne t ht ht0

/-! ### The Euler product and its consequences -/

/-- **The Euler product of the `L`-series of a Weierstrass curve.** On `Re s > 3/2` the product of
the local factors `f_𝔭(N𝔭⁻ˢ)⁻¹` over all height-one primes `𝔭` converges unconditionally to
`L(W, s)`. -/
theorem hasProd_LSeries {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (aeval ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
      ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)))⁻¹)
      (W.LSeries s) := by
  rw [← LSeries_normCoeff_eulerProductData]
  convert W.eulerProductData.hasProd_eulerFactor (W.summable_idealTerm_eulerProductData hs)
    using 1
  funext P
  exact (W.eulerFactor_eulerProductData P (s := s) (by linarith)).symm

/-- **The `L`-series of a Weierstrass curve is its Euler product** on `Re s > 3/2`:
`L(W, s) = ∏_𝔭 f_𝔭(N𝔭⁻ˢ)⁻¹`. -/
theorem LSeries_eq_tprod {s : ℂ} (hs : 3 / 2 < s.re) :
    W.LSeries s = ∏' P : HeightOneSpectrum (𝓞 K), (aeval ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
      ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)))⁻¹ :=
  (W.hasProd_LSeries hs).tprod_eq.symm

/-- **The `L`-series of a Weierstrass curve does not vanish on `Re s > 3/2`.** -/
theorem LSeries_ne_zero {s : ℂ} (hs : 3 / 2 < s.re) : W.LSeries s ≠ 0 := by
  rw [← LSeries_normCoeff_eulerProductData]
  refine W.eulerProductData.LSeries_ne_zero_of_forall_eulerFactor_ne_zero
    (W.summable_idealTerm_eulerProductData hs) fun P ↦ ?_
  rw [W.eulerFactor_eulerProductData P (s := s) (by linarith)]
  exact inv_ne_zero (W.aeval_localPolynomial_ne_zero P (s := s) (by linarith))

/-- **The `L`-series of a Weierstrass curve is positive at real `s > 3/2`**: it is a positive real
number. -/
theorem LSeries_pos {σ : ℝ} (hσ : 3 / 2 < σ) : 0 < W.LSeries σ := by
  have hs : 3 / 2 < (σ : ℂ).re := by simpa using hσ
  -- Each local factor is the image of a positive real number.
  have hfac (P : HeightOneSpectrum (𝓞 K)) : 0 < (aeval ((Ideal.absNorm P.asIdeal : ℂ) ^ (-σ : ℂ))
      ((W.baseChange (P.adicCompletion K)).localPolynomial (P.adicCompletionIntegers K)))⁻¹ := by
    rw [natCast_cpow_neg_ofReal, ← ofReal_aeval, ← Complex.ofReal_inv, Complex.zero_lt_real]
    exact inv_pos.mpr (W.aeval_localPolynomial_pos P (by linarith))
  -- A nonzero limit of products of positive numbers is positive.
  refine lt_of_le_of_ne (isClosed_Ici.mem_of_tendsto (W.hasProd_LSeries hs)
    (Filter.Eventually.of_forall fun S ↦ Finset.prod_nonneg fun P _ ↦ (hfac P).le))
    (W.LSeries_ne_zero hs).symm

end WeierstrassCurve
