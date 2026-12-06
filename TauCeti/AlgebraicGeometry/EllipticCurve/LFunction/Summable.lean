/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.LSeries.Convergence
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.LFunction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Absolute convergence of the `L`-series of a Weierstrass curve

Let `W` be a Weierstrass curve over a number field `K`. Mathlib's `WeierstrassCurve.LFunction`
is the formal Euler product, over the height-one primes `𝔭` of `𝓞 K`, of the local factors
`1 / f_𝔭(N𝔭⁻ˢ)`. This file proves that its Dirichlet series converges absolutely on `Re s > 3/2`.

*Local bound.* At a prime with finite residue field of order `q`, the local polynomial factors
over `ℂ` as `(1 - α T)(1 - β T)` with `|α|, |β| ≤ √q`: at good reduction `α` and `β` are the
complex-conjugate roots of `T² - a T + q`, and the Hasse bound `a² ≤ 4q` gives `|α| = |β| = √q`;
at bad reduction the polynomial is `1 - T`, `1 + T` or `1`. The `m`-th coefficient of the inverse
`1 / f(T)` is `∑_{i + j = m} αⁱ βʲ`, of modulus at most `(m + 1) q^{m/2}`.

*Global bound.* The coefficient `(m + 1)` at `q^m` is that of the local factor of `ζ_K(s)²` at
`𝔭`. Comparing Euler products factor by factor, with weight `√n`, gives
`|a_n(W)| ≤ √n ∑_{N𝔞 = n} d_K(𝔞)`, where `d_K(𝔞)` is the number of integral ideal divisors of
`𝔞`. The majorant is the Dirichlet series of `ζ_K(s - 1/2)²`, which converges absolutely for
`Re s > 3/2`. No ellipticity or modularity is used: the bound holds for the formal `L`-function of
every Weierstrass equation, singular reductions having traces `0` and `±1`.

## Main results

* `WeierstrassCurve.exists_map_localPolynomial_eq_mul`: the factorization of the local polynomial
  with inverse roots of modulus at most `√q`.
* `WeierstrassCurve.abs_coeff_localPowerSeries_le`: the local coefficient bound
  `|c_m| ≤ (m + 1) q^{m/2}`.
* `WeierstrassCurve.abs_LFunction_le`: `|a_n(W)| ≤ √n ∑_{N𝔞 = n} d_K(𝔞)`.
* `WeierstrassCurve.LSeriesSummable_LFunction`: the `L`-series converges absolutely on
  `Re s > 3/2`.
* `WeierstrassCurve.abscissaOfAbsConv_LFunction_le`: its abscissa of absolute convergence is at
  most `3/2`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Theorem V.1.1 and
  Appendix C, §16.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., §2.6.
-/

public section

open Polynomial IsDedekindDomain NumberField TauCeti

namespace WeierstrassCurve

section LocalField

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
  [Finite (IsLocalRing.ResidueField R)]

/-- **The inverse roots of the local polynomial have modulus at most `√q`.** Over a discrete
valuation ring whose residue field is finite of order `q`, the local polynomial of a Weierstrass
curve factors over `ℂ` as `(1 - α T)(1 - β T)` with `|α|, |β| ≤ √q`. At good reduction this is
the Hasse bound; at bad reduction the polynomial is `1 - T`, `1 + T` or `1`. -/
theorem exists_map_localPolynomial_eq_mul :
    ∃ α β : ℂ, ‖α‖ ≤ √(Nat.card (IsLocalRing.ResidueField R)) ∧
      ‖β‖ ≤ √(Nat.card (IsLocalRing.ResidueField R)) ∧
      (W.localPolynomial R).map (Int.castRingHom ℂ) = (1 - C α * X) * (1 - C β * X) := by
  set q := Nat.card (IsLocalRing.ResidueField R)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.card_pos
  have h1 : (1 : ℝ) ≤ √q := Real.one_le_sqrt.mpr hq
  by_cases hg : (W.minimal R).HasGoodReduction R
  · rw [localPolynomial_eq_of_hasGoodReduction R W hg]
    set a := ((W.minimal R).reduction R).frobeniusTrace
    have ha : (a : ℝ) ^ 2 ≤ 4 * q := by
      exact_mod_cast ((W.minimal R).reduction R).frobeniusTrace_sq_le_four_mul_card
    -- the roots `a / 2 ± i √(q - a² / 4)` of `T² - a T + q`, of modulus `√q`
    set t := √(q - a ^ 2 / 4)
    have ht : t ^ 2 = q - a ^ 2 / 4 := Real.sq_sqrt (by linarith)
    have hnorm (y : ℝ) (hy : y ^ 2 = t ^ 2) : ‖(⟨a / 2, y⟩ : ℂ)‖ ≤ √q := by
      rw [Complex.norm_def, Complex.normSq_mk]
      exact Real.sqrt_le_sqrt (by nlinarith)
    refine ⟨⟨a / 2, t⟩, ⟨a / 2, -t⟩, hnorm t rfl, hnorm (-t) (neg_sq t), ?_⟩
    have hsum : (⟨a / 2, t⟩ : ℂ) + ⟨a / 2, -t⟩ = a := by
      apply Complex.ext <;> simp
    have hprod : (⟨a / 2, t⟩ : ℂ) * ⟨a / 2, -t⟩ = q := by
      apply Complex.ext <;> simp <;> nlinarith
    calc _ = 1 - C (a : ℂ) * X + C (q : ℂ) * X ^ 2 := by simp [q]
      _ = _ := by
        rw [← hsum, ← hprod, C_add, C_mul]
        ring
  · rw [localPolynomial]
    simp only [ite_eq_right hg]
    split_ifs
    · exact ⟨1, 0, by simp [h1], by simp, by simp⟩
    · exact ⟨-1, 0, by simp [h1], by simp, by simp⟩
    · exact ⟨0, 0, by simp, by simp, by simp⟩

/-- **The local coefficient bound.** Over a discrete valuation ring whose residue field is finite of
order `q`, the `m`-th coefficient of the local power series `1 / f(T)` of a Weierstrass curve has
absolute value at most `(m + 1) q^{m/2}`. -/
theorem abs_coeff_localPowerSeries_le (m : ℕ) :
    |((PowerSeries.coeff m (W.localPowerSeries R) : ℤ) : ℝ)| ≤
      (m + 1) * √(Nat.card (IsLocalRing.ResidueField R)) ^ m := by
  obtain ⟨α, β, hα, hβ, hf⟩ := W.exists_map_localPolynomial_eq_mul R
  have hinv : PowerSeries.map (Int.castRingHom ℂ) (W.localPowerSeries R) *
      ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)) = 1 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ))
      (PowerSeries.invOfUnit_mul (W.localPolynomial R : PowerSeries ℤ) 1 ?_)
    · rwa [map_mul, map_one, ← Polynomial.polynomial_map_coe, hf, Polynomial.coe_mul,
        Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X] at h
    · have h0 := congrArg (Polynomial.eval 0) hf
      simp only [eval_map, eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_zero,
        sub_zero, mul_one, eval₂_at_zero, eq_intCast] at h0
      rw [Polynomial.constantCoeff_coe, Units.val_one]
      exact_mod_cast h0
  have hc := congrArg (PowerSeries.coeff m)
    (TauCeti.powerSeries_eq_mk_pow_mul_mk_pow_of_mul_eq_one hinv)
  rw [PowerSeries.coeff_map, eq_intCast, PowerSeries.coeff_mul] at hc
  simp only [PowerSeries.coeff_mk] at hc
  rw [← Complex.norm_intCast, hc]
  calc ‖∑ p ∈ Finset.antidiagonal m, α ^ p.1 * β ^ p.2‖
      ≤ ∑ _p ∈ Finset.antidiagonal m, √(Nat.card (IsLocalRing.ResidueField R)) ^ m := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
        rw [← Finset.mem_antidiagonal.mp hp, pow_add, norm_mul, norm_pow, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα _)
          (pow_le_pow_left₀ (norm_nonneg _) hβ _) (by positivity) (by positivity)
    _ = (m + 1) * √(Nat.card (IsLocalRing.ResidueField R)) ^ m := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring

/-- The local factor of `ζ(s)²` at a prime power `q`, as a real arithmetic function: the
coefficient at `q ^ m` is `m + 1`, all others vanish. It majorizes the local Euler factors of
Weierstrass curves with residue field of order `q`, up to the weight `√n`. -/
private noncomputable def localMajorant (q : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.ofPowerSeries q (PowerSeries.mk fun m ↦ (m + 1 : ℝ))

/-- The local Euler factor is dominated by `√n` times the local factor of `ζ(s)²`. -/
private theorem norm_localEulerFactor_le (n : ℕ) :
    ‖W.localEulerFactor R n‖ ≤
      √n * localMajorant (Nat.card (IsLocalRing.ResidueField R)) n := by
  have hq : 1 < Nat.card (IsLocalRing.ResidueField R) := Finite.one_lt_card
  by_cases hn : ∃ m, Nat.card (IsLocalRing.ResidueField R) ^ m = n
  · obtain ⟨m, rfl⟩ := hn
    rw [localEulerFactor, localMajorant, ArithmeticFunction.ofPowerSeries_apply_pow hq,
      ArithmeticFunction.ofPowerSeries_apply_pow hq, PowerSeries.coeff_mk, Int.norm_eq_abs,
      Nat.cast_pow, mul_comm]
    have hs : √((Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ m) =
        √(Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ m := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) m), ← pow_mul, mul_comm m, pow_mul,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hs]
    exact_mod_cast W.abs_coeff_localPowerSeries_le R m
  · rw [localEulerFactor, localMajorant, ArithmeticFunction.ofPowerSeries_apply hq,
      ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ (by simpa using hn),
      Function.extend_apply' _ _ _ (by simpa using hn)]
    simp

end LocalField

section NumberField

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)

open ArithmeticFunction IdealArithmeticFunction in
/-- The real local majorants at the primes of `K` have the Dirichlet convolution of the ideal
counting function with itself as their Euler product: at every `n`, the formal Euler product of
the majorants is `∑_{N𝔞 = n} d_K(𝔞)`. -/
private theorem ofReal_eulerProduct_localMajorant (n : ℕ) :
    ((eulerProduct fun P : HeightOneSpectrum (𝓞 K) ↦ localMajorant (Ideal.absNorm P.asIdeal)) n
        : ℂ) = normCoeff K (convolution 1 1) n := by
  set L := fun P : HeightOneSpectrum (𝓞 K) ↦ (1 : IdealArithmeticFunction K).localArithmeticFactor P
  -- each majorant is the square of the local factor of `ζ_K`
  have hsq (P : HeightOneSpectrum (𝓞 K)) : L P * L P = ofPowerSeries (Ideal.absNorm P.asIdeal)
      (PowerSeries.mk 1 * PowerSeries.mk 1) := by
    simp only [L, localArithmeticFactor_def, localPowerSeries_one, _root_.map_mul]
  have hL : ∀ n, ∀ᶠ s in Filter.atTop, (∏ P ∈ s, L P) n = eulerProduct L n :=
    tendsTo_eulerProduct_localArithmeticFactor 1 rfl
  rw [normCoeff_convolution, normCoeff_eq_eulerProduct isMultiplicative_one,
    ← eulerProduct_mul hL hL]
  · refine map_eulerProduct_apply Complex.ofRealHom (fun P m ↦ ?_) ?_ ?_ n
    · have hq := NumberField.HeightOneSpectrum.one_lt_absNorm P
      rw [hsq, localMajorant, Complex.ofRealHom_eq_coe, ofPowerSeries_apply hq,
        ofPowerSeries_apply hq]
      by_cases hm : ∃ k, Ideal.absNorm P.asIdeal ^ k = m
      · obtain ⟨k, rfl⟩ := hm
        rw [(Nat.pow_right_injective hq).extend_apply, (Nat.pow_right_injective hq).extend_apply,
          ← sq, PowerSeries.mk_one_sq]
        simp
      · rw [Function.extend_apply' _ _ _ (by simpa using hm),
          Function.extend_apply' _ _ _ (by simpa using hm)]
        simp
    · exact tendsTo_eulerProduct_ofPowerSeries _ _ (fun _ ↦ by simp)
    · simp_rw [hsq]
      exact tendsTo_eulerProduct_ofPowerSeries _ _ (fun _ ↦ by simp)
  · simp_rw [hsq]
    exact tendsTo_eulerProduct_ofPowerSeries _ _ (fun _ ↦ by simp)

open ArithmeticFunction IdealArithmeticFunction in
/-- **The coefficient bound for the `L`-function of a Weierstrass curve over a number field**:
`|a_n(W)| ≤ √n ∑_{N𝔞 = n} d_K(𝔞)`, where `𝔞` runs over the nonzero integral ideals of norm `n`
and `d_K(𝔞)` is the number of integral ideal divisors of `𝔞` (`convolution 1 1`). -/
theorem abs_LFunction_le (n : ℕ) :
    |(W.LFunction n : ℝ)| ≤ √n * ‖normCoeff K (convolution 1 1) n‖ := by
  have hcard (P : HeightOneSpectrum (𝓞 K)) :
      Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers K)) =
        Ideal.absNorm P.asIdeal :=
    P.natCard_residueField_adicCompletionIntegers_eq_absNorm
  have : Northcott fun P : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers K)) := by
    simp_rw [hcard]
    infer_instance
  have hbound := norm_eulerProduct_apply_le (w := fun n ↦ √(n : ℝ)) (by simp)
    (fun a b ↦ by push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _)
    (f := fun P : HeightOneSpectrum (𝓞 K) ↦
      (W.baseChange (P.adicCompletion K)).localEulerFactor (P.adicCompletionIntegers K))
    (g := fun P ↦ localMajorant (Ideal.absNorm P.asIdeal))
    (fun P m ↦ hcard P ▸ norm_localEulerFactor_le _ _ m)
    (tendsTo_eulerProduct_ofPowerSeries _ _ fun _ ↦
      WeierstrassCurve.constantCoeff_localPowerSeries _ _)
    (tendsTo_eulerProduct_ofPowerSeries _ _ fun _ ↦ by simp) n
  rw [← ofReal_eulerProduct_localMajorant, Complex.norm_real, Real.norm_eq_abs]
  exact (Int.norm_eq_abs _ ▸ hbound).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _))

open IdealArithmeticFunction in
/-- **The `L`-series of a Weierstrass curve converges absolutely on `Re s > 3/2`**, over every
number field and for every Weierstrass equation, singular or not. -/
theorem LSeriesSummable_LFunction {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (W.LFunction n : ℂ)) s := by
  have hZ : LSeriesSummable (normCoeff K 1) (s - 1 / 2) :=
    (LSeriesSummable_normCoeff_one_iff K).mpr (by simp; linarith)
  have hmaj := ArithmeticFunction.LSeriesSummable_mul hZ hZ
  rw [← normCoeff_convolution] at hmaj
  refine Summable.of_norm_bounded hmaj.norm fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn,
    Complex.norm_intCast, Complex.sub_re, show ((1 : ℂ) / 2).re = 1 / 2 by norm_num,
    Real.rpow_sub hn', div_div_eq_mul_div, ← Real.sqrt_eq_rpow, mul_comm _ √_]
  exact div_le_div_of_nonneg_right (W.abs_LFunction_le n) (by positivity)

/-- The abscissa of absolute convergence of the `L`-series of a Weierstrass curve over a number
field is at most `3/2`. -/
theorem abscissaOfAbsConv_LFunction_le :
    LSeries.abscissaOfAbsConv (fun n ↦ (W.LFunction n : ℂ)) ≤ 3 / 2 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦
    W.LSeriesSummable_LFunction (by rw [Complex.ofReal_re]; exact_mod_cast hy)

/-- **The coefficient bound over `ℚ`**: `|a_n(E)| ≤ d(n) √n`, where `d(n)` is the number of divisors
of `n`. This is `abs_LFunction_le` over `ℚ`, where every positive integer is the norm of exactly one
ideal. -/
theorem abs_LFunction_le_card_divisors_mul_sqrt (E : WeierstrassCurve ℚ) (n : ℕ) :
    |(E.LFunction n : ℝ)| ≤ n.divisors.card * √n := by
  have h := E.abs_LFunction_le n
  -- over `ℚ` the ideal counting function is `1` at every positive integer
  have hone (x : ℕ × ℕ) (hx : x ∈ n.divisorsAntidiagonal) :
      normCoeff ℚ 1 x.1 * normCoeff ℚ 1 x.2 = 1 := by
    rw [normCoeff_one_rat_apply (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal
      hx)), normCoeff_one_rat_apply (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hx)), mul_one]
  rw [normCoeff_convolution, ArithmeticFunction.mul_apply, Finset.sum_congr rfl hone] at h
  rw [mul_comm]
  simpa [← Nat.map_div_right_divisors] using h

end NumberField

end WeierstrassCurve
