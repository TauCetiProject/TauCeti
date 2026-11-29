/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.LFunction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Inverse

/-!
# Absolute convergence of the `L`-series of a Weierstrass curve

For a Weierstrass curve `W` over a number field `K`, Mathlib's `WeierstrassCurve.LFunction` is the
Euler product over the primes `𝔭` of `𝓞 K` of the inverses of the local polynomials
`WeierstrassCurve.localPolynomial`. This file proves that its Dirichlet series converges
absolutely on the half-plane `Re s > 3/2`, with no modularity input.

The local input is the Hasse bound. At a prime of good reduction with residue field of order `q`
the local polynomial is `1 - a T + q T²` with `a² ≤ 4 q`, so its inverse has `m`-th coefficient of
absolute value at most `(m + 1) q^{m/2}`; at a prime of bad reduction it is `1 - T`, `1 + T` or
`1`, whose inverses have coefficients of absolute value at most `1`. The same bound
`(m + 1) √q ^ m` therefore holds at every prime (`WeierstrassCurve.abs_coeff_localPowerSeries_le`).
Taking the Euler product, the `n`-th coefficient is at most `√n` times the `n`-th coefficient of
`ζ_K(s)²`, which counts the ordered pairs of integral ideals whose norms multiply to `n`
(`WeierstrassCurve.abs_LFunction_le`). Over `ℚ` this is the bound `|a_n(E)| ≤ d(n) √n` by the
number of divisors (`WeierstrassCurve.abs_LFunction_le_card_divisors_mul_sqrt`). Since
`ζ_K(s)²` converges absolutely for `Re s > 1`, the series `∑ a_n n⁻ˢ` converges absolutely for
`Re s > 3/2` (`WeierstrassCurve.LFunction_LSeriesSummable`).

No ellipticity hypothesis is needed: the local polynomial is defined through a minimal model,
and the bound holds for each of its four shapes.

## Main results

* `WeierstrassCurve.abs_coeff_localPowerSeries_le`: the local bound `(m + 1) √q ^ m`.
* `WeierstrassCurve.abs_LFunction_le`: `|a_n(W)| ≤ √n ∑_{b c = n} #{𝔟 : N 𝔟 = b} #{𝔠 : N 𝔠 = c}`.
* `WeierstrassCurve.abs_LFunction_le_card_divisors_mul_sqrt`: over `ℚ`, `|a_n(E)| ≤ d(n) √n`.
* `WeierstrassCurve.LFunction_LSeriesSummable`: the `L`-series converges absolutely for
  `Re s > 3/2`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.1.1 (the Hasse bound)
  and Appendix C, §16 (the `L`-series of an elliptic curve and its convergence for `Re s > 3/2`).
* J. E. Cremona, *Algorithms for modular elliptic curves*, second edition, §2.6, (2.6.1)–(2.6.2)
  (the coefficient recurrences over `ℚ`).
-/

public section

open ArithmeticFunction IsDedekindDomain NumberField TauCeti

namespace WeierstrassCurve

section LocalField

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
  [Finite (IsLocalRing.ResidueField R)]

/-- **The local coefficient bound.** Over the fraction field of a discrete valuation ring with
finite residue field of order `q`, the `m`-th coefficient of the inverse of the local polynomial
of a Weierstrass curve is at most `(m + 1) √q ^ m` in absolute value. At good reduction this is
the Hasse bound for the reduction; at bad reduction the coefficients are `1`, `(-1) ^ m` or `0`. -/
theorem abs_coeff_localPowerSeries_le (m : ℕ) :
    |((PowerSeries.coeff m (W.localPowerSeries R) : ℤ) : ℝ)| ≤
      (m + 1) * √(Nat.card (IsLocalRing.ResidueField R)) ^ m := by
  set q := Nat.card (IsLocalRing.ResidueField R)
  set a := ((W.minimal R).reduction R).frobeniusTrace with ha_def
  have hinv (P : Polynomial ℤ) (hP : P.coeff 0 = 1) :
      PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 * (P : PowerSeries ℤ) = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_invOfUnit _ _ (by simp [hP])
  by_cases hg : (W.minimal R).HasGoodReduction R
  · -- the Hasse bound `a² ≤ 4 q` for the reduction, read over `ℝ`
    have ha : (a : ℝ) ^ 2 ≤ 4 * q := by exact_mod_cast frobeniusTrace_sq_le_four_mul_card _
    have hf := congrArg (PowerSeries.map (Int.castRingHom ℝ)) <|
      hinv (1 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ) * Polynomial.X ^ 2) (by simp)
    simp only [map_mul, map_one, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, map_add,
      map_sub, PowerSeries.map_C, PowerSeries.map_X, map_pow, Int.coe_castRingHom,
      Int.cast_natCast] at hf
    have := PowerSeries.abs_coeff_le_of_mul_eq_one_of_sq_le ha hf m
    rw [PowerSeries.coeff_map, Int.coe_castRingHom] at this
    simpa only [localPowerSeries, localPolynomial_eq_of_hasGoodReduction R W hg,
      Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] using this
  · -- at bad reduction the trace is `1`, `-1` or `0`
    have ha : |a| ≤ 1 := by
      rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction R
        (W := W.minimal R) with hg' | hm | had
      · exact absurd hg' hg
      · by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
        · rw [ha_def, hs.frobeniusTrace_reduction_eq_one R, abs_one]
        · rw [ha_def, hm.frobeniusTrace_reduction_eq_neg_one R hs, abs_neg, abs_one]
      · rw [ha_def, had.frobeniusTrace_reduction_eq_zero R, abs_zero]
        exact zero_le_one
    have hq : (1 : ℝ) ≤ √q := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.card_pos)
    have hf := hinv (1 - Polynomial.C a * Polynomial.X) (by simp)
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X] at hf
    -- the linear polynomial `1 - a T` is the quadratic `(1 - a T) (1 - 0 T)`
    have := PowerSeries.norm_coeff_le_of_mul_eq_one (β := 0) (r := √q)
      (f := PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1)
      (by rw [Int.norm_eq_abs]; exact (by exact_mod_cast ha : |(a : ℝ)| ≤ 1).trans hq)
      (by simp [zero_le_one.trans hq]) (by rwa [_root_.map_zero, zero_mul, sub_zero, mul_one]) m
    rw [Int.norm_eq_abs] at this
    simpa only [localPowerSeries, localPolynomial_eq_of_not_hasGoodReduction R W hg,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X] using this

end LocalField

section NumberField

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)

/-- The square root on `ℕ`, as a completely multiplicative weight: Mathlib's `NNReal.sqrtHom`
restricted to `ℕ`. -/
private noncomputable def sqrtHom : ℕ →* ℝ :=
  (NNReal.toRealHom : NNReal →* ℝ).comp
    ((NNReal.sqrtHom : NNReal →* NNReal).comp (Nat.castRingHom NNReal))

private theorem sqrtHom_apply (n : ℕ) : sqrtHom n = √n := by
  simp [sqrtHom, NNReal.sqrtHom, Real.coe_sqrt]

/-- The local factor of the majorant at `𝔭`: the Dirichlet series of `∑ (m + 1) Tᵐ = (1 - T)⁻²`
at `T = N𝔭⁻ˢ`. -/
private noncomputable def majorantFactor (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ArithmeticFunction ℝ :=
  ofPowerSeries (Ideal.absNorm 𝔭.asIdeal) (PowerSeries.mk fun m ↦ (m + 1 : ℝ))

/-- The Euler product of the majorant factors is the square of the Dedekind zeta coefficients. -/
private theorem eulerProduct_majorantFactor_apply (n : ℕ) :
    eulerProduct (majorantFactor (K := K)) n =
      ∑ x ∈ n.divisorsAntidiagonal, (dedekindZetaCoeff K x.1 * dedekindZetaCoeff K x.2 : ℝ) := by
  have h1 (m : ℕ) :
      ∀ᶠ 𝔮 : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        majorantFactor 𝔮 m = (1 : ArithmeticFunction ℝ) m :=
    eventually_ofPowerSeries_apply_eq_one_apply (fun 𝔮 : HeightOneSpectrum (𝓞 K) ↦
      Ideal.absNorm 𝔮.asIdeal) _ (fun _ ↦ by simp) m
  have hL (m : ℕ) : ∀ᶠ 𝔮 : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (1 : IdealArithmeticFunction K).localArithmeticFactor 𝔮 m = (1 : ArithmeticFunction ℂ) m := by
    simp_rw [IdealArithmeticFunction.localArithmeticFactor_def]
    exact eventually_ofPowerSeries_apply_eq_one_apply (fun 𝔮 : HeightOneSpectrum (𝓞 K) ↦
      Ideal.absNorm 𝔮.asIdeal) _ (fun _ ↦ by simp) m
  -- over `ℂ`, each factor is the square of the local factor of the trivial ideal weight
  have hsq (𝔭 : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
      Complex.ofRealHom (majorantFactor 𝔭 m) =
        ((1 : IdealArithmeticFunction K).localArithmeticFactor 𝔭 *
          (1 : IdealArithmeticFunction K).localArithmeticFactor 𝔭) m := by
    rw [majorantFactor, map_ofPowerSeries_apply, ← sq,
      IdealArithmeticFunction.localArithmeticFactor_def,
      IdealArithmeticFunction.localPowerSeries_one, ← map_pow, PowerSeries.mk_one_sq]
    congr 2
    ext m
    simp
  apply Complex.ofReal_injective
  rw [← Complex.ofRealHom_eq_coe, map_eulerProduct_apply Complex.ofRealHom (hsq ·) (h1 ·) n,
    eulerProduct_mul hL hL, ← IdealArithmeticFunction.normCoeff_eq_eulerProduct
      IdealArithmeticFunction.isMultiplicative_one, normCoeff_one_mul_normCoeff_one_apply]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- **The coefficient bound for the `L`-function over a number field.** The `n`-th coefficient
of the `L`-function of a Weierstrass curve over a number field `K` is at most `√n` times the
`n`-th coefficient of `ζ_K(s)²`, the number of ordered pairs of integral ideals whose norms
multiply to `n`. -/
theorem abs_LFunction_le (n : ℕ) :
    |(W.LFunction n : ℝ)| ≤
      √n * ∑ x ∈ n.divisorsAntidiagonal,
        (dedekindZetaCoeff K x.1 * dedekindZetaCoeff K x.2 : ℝ) := by
  have hq (𝔭 : HeightOneSpectrum (𝓞 K)) :
      Nat.card (IsLocalRing.ResidueField (𝔭.adicCompletionIntegers K)) =
        Ideal.absNorm 𝔭.asIdeal :=
    𝔭.natCard_residueField_adicCompletionIntegers_eq_absNorm
  -- the factor at `𝔭` is bounded by the majorant factor, by the local coefficient bound
  have hfg (𝔭 : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
      ‖(W.baseChange (𝔭.adicCompletion K)).localEulerFactor (𝔭.adicCompletionIntegers K) m‖ ≤
        sqrtHom m * majorantFactor 𝔭 m := by
    rw [localEulerFactor, majorantFactor, ← hq]
    refine norm_ofPowerSeries_apply_le sqrtHom _ (fun k ↦ ?_) m
    rw [PowerSeries.coeff_mk, sqrtHom_apply, Int.norm_eq_abs, mul_comm]
    exact_mod_cast abs_coeff_localPowerSeries_le _ _ k
  have hf (m : ℕ) : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (W.baseChange (𝔭.adicCompletion K)).localEulerFactor (𝔭.adicCompletionIntegers K) m =
        (1 : ArithmeticFunction ℤ) m := by
    simp_rw [localEulerFactor, hq]
    exact eventually_ofPowerSeries_apply_eq_one_apply (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      Ideal.absNorm 𝔭.asIdeal) _ (fun _ ↦ WeierstrassCurve.constantCoeff_localPowerSeries _ _) m
  have hg (m : ℕ) : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      majorantFactor 𝔭 m = (1 : ArithmeticFunction ℝ) m :=
    eventually_ofPowerSeries_apply_eq_one_apply (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      Ideal.absNorm 𝔭.asIdeal) _ (fun _ ↦ by simp) m
  have := norm_eulerProduct_apply_le sqrtHom hfg hf hg n
  rwa [eulerProduct_majorantFactor_apply, sqrtHom_apply, Int.norm_eq_abs] at this

/-- **The rational coefficient bound** `|a_n(E)| ≤ d(n) √n`: over `ℚ`, the `n`-th coefficient
of the `L`-function of a Weierstrass curve is at most the number of divisors of `n` times `√n`. -/
theorem abs_LFunction_le_card_divisors_mul_sqrt (E : WeierstrassCurve ℚ) (n : ℕ) :
    |(E.LFunction n : ℝ)| ≤ n.divisors.card * √n := by
  have h := E.abs_LFunction_le n
  rw [← Nat.map_div_right_divisors, Finset.sum_map] at h
  simpa [mul_comm] using h

/-- **Absolute convergence of the `L`-series of a Weierstrass curve** over a number field: its
Dirichlet series `∑ aₙ n⁻ˢ` converges absolutely for `Re s > 3/2`. -/
theorem LFunction_LSeriesSummable {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (W.LFunction n : ℂ)) s := by
  -- `ζ_K(s)²` converges absolutely at `s - 1/2`, whose real part exceeds `1`
  have hZ : LSeriesSummable (normCoeff K 1) (s - 1 / 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re <| by
      rw [abscissaOfAbsConv_normCoeff_one]
      norm_num
      exact_mod_cast (by linarith : (1 : ℝ) < s.re - 1 / 2)
  have hZZ := (LSeriesSummable_mul hZ hZ).norm
  refine .of_norm <| hZZ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [LSeries.norm_term_eq, hn, ↓reduceIte]
  rw [normCoeff_one_mul_normCoeff_one_apply, Complex.norm_intCast, div_le_div_iff₀
      (Real.rpow_pos_of_pos hn' _) (Real.rpow_pos_of_pos hn' _)]
  -- `|aₙ| n^{σ - 1/2} ≤ √n (ζ_K²)ₙ n^{σ - 1/2} = (ζ_K²)ₙ n^σ`
  have hsqrt : √(n : ℝ) * (n : ℝ) ^ (s - 1 / 2).re = (n : ℝ) ^ s.re := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn']
    norm_num
  have hnorm : ‖∑ x ∈ n.divisorsAntidiagonal,
      (dedekindZetaCoeff K x.1 * dedekindZetaCoeff K x.2 : ℂ)‖ =
      ∑ x ∈ n.divisorsAntidiagonal, (dedekindZetaCoeff K x.1 * dedekindZetaCoeff K x.2 : ℝ) := by
    exact_mod_cast Complex.norm_natCast _
  rw [hnorm, ← hsqrt, ← mul_assoc]
  gcongr
  rw [mul_comm]
  exact W.abs_LFunction_le n

end NumberField

end WeierstrassCurve
