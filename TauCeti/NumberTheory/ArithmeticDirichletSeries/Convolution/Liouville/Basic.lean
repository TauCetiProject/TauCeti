/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Liouville
public import TauCeti.NumberTheory.ArithmeticFunction.DilateSq
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
import TauCeti.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.DilateSq

/-!
# Ideal convolution of the ideal Liouville weight

Let `λ_K = TauCeti.MultiplicativeIdealWeight.liouville K` be the ideal Liouville weight (`-1` at
every height-one prime). This file collects exact convolution and series identities for `1 * λ_K`:
* `(1 * λ_K)(A) = 1` if `A` is a square ideal `B ^ 2` and `0` otherwise;
* `normCoeff K (1 * λ_K) = (normCoeff K 1).dilateSq`;
* `L(1 * λ_K, s) = ζ_K(2s)` for all `s : ℂ`, converging absolutely iff `1 / 2 < s.re`, so the
  abscissa of absolute convergence is `1 / 2`.

For the local continuation counterexample across `s = 1`, see
`Convolution/Liouville/Continuation.lean`.

## Main results

* `TauCeti.convolution_one_liouville_apply`,
  `TauCeti.convolution_one_liouville_apply_sq`,
  `TauCeti.convolution_one_liouville_apply_of_not_isSquare`,
  `TauCeti.convolution_mul_liouville_apply`,
  `TauCeti.normCoeff_convolution_mul_liouville_eq_dilateSq`,
  `TauCeti.LSeries_normCoeff_convolution_mul_liouville`,
  `TauCeti.normCoeff_convolution_one_liouville_eq_dilateSq`
* `TauCeti.LSeries_normCoeff_convolution_one_liouville_eq_dedekindZeta_two_mul`,
  `TauCeti.LSeriesSummable_normCoeff_convolution_one_liouville_iff`,
  `TauCeti.abscissaOfAbsConv_normCoeff_convolution_one_liouville`

## References

* E. Landau, *Über die zu einem algebraischen Zahlkörper gehörige Zetafunction...*,
  J. Reine Angew. Math. 125 (1903), 64–188.
* H. Davenport, *Multiplicative Number Theory*, Chapter 4; G. Tenenbaum, Chapter II.1.
* M. Stoll, D. Loeffler, T. Tao, `zetaMul` in `Mathlib/NumberTheory/LSeries/Nonvanishing.lean`.
-/

public section

namespace TauCeti

open Complex IsDedekindDomain NumberField
open scoped ComplexOrder nonZeroDivisors NumberField

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- **Ideal convolution with the Liouville weight detects square ideals.** For every nonzero
integral ideal `A`, `(1 * λ_K)(A) = 1` if `A = B ^ 2` for some nonzero ideal `B`, and `0`
otherwise. -/
theorem convolution_one_liouville_apply (A : (Ideal (𝓞 K))⁰) :
    IdealArithmeticFunction.convolution 1
        (MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction A =
      if ∃ B : (Ideal (𝓞 K))⁰, A = B ^ 2 then 1 else 0 := by
  obtain ⟨S, e, hA⟩ := Ideal.exists_eq_prod_pow (mem_nonZeroDivisors_iff_ne_zero.mp A.property)
  rw [(IdealArithmeticFunction.isMultiplicative_one.convolution
      (MultiplicativeIdealWeight.liouville K).isMultiplicative_toIdealArithmeticFunction
      ).map_prod_pow S e A hA,
    Finset.prod_congr rfl fun P _ ↦ convolution_one_primeIdealPow_of_apply_eq_neg_one
      (MultiplicativeIdealWeight.liouville_prime K P) (e P)]
  by_cases hall : ∀ P ∈ S, Even (e P)
  · have hA' : A = ∏ P ∈ S, P.primeIdealPow 1 ^ e P := Subtype.ext <| by
      rw [hA, Submonoid.coe_finsetProd]
      exact Finset.prod_congr rfl fun P _ ↦ by
        rw [SubmonoidClass.coe_pow, HeightOneSpectrum.coe_primeIdealPow, pow_one]
    have hsq : ∃ B : (Ideal (𝓞 K))⁰, A = B ^ 2 := by
      simpa only [← hA'] using
        (Finset.isSquare_prod (s := S) (f := fun P ↦ P.primeIdealPow 1 ^ e P) fun P hP ↦
          (hall P hP).isSquare_pow (P.primeIdealPow 1)).exists_sq
    rw [ite_eq_left hsq]
    exact Finset.prod_eq_one fun P hP ↦ ite_eq_left (hall P hP)
  · push Not at hall
    obtain ⟨P, hPS, hPodd⟩ := hall
    have hPne : ¬ Even (e P) := Nat.not_even_iff_odd.mpr hPodd
    have hnsq : ¬ ∃ B : (Ideal (𝓞 K))⁰, A = B ^ 2 := fun ⟨B, hB⟩ ↦ hPne <|
      even_of_sq_eq_prod_pow (by simpa [hB, SubmonoidClass.coe_pow] using hA) hPS
    rw [ite_eq_right hnsq]
    exact Finset.prod_eq_zero hPS (ite_eq_right hPne)

/-- At a square ideal `B ^ 2`, `(1 * λ_K)(B ^ 2) = 1`. -/
theorem convolution_one_liouville_apply_sq (B : (Ideal (𝓞 K))⁰) :
    IdealArithmeticFunction.convolution 1
        (MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction (B ^ 2) = 1 := by
  classical
  rw [convolution_one_liouville_apply, ite_eq_left ⟨B, rfl⟩]

/-- At a nonsquare ideal `A`, `(1 * λ_K)(A) = 0`. -/
theorem convolution_one_liouville_apply_of_not_isSquare {A : (Ideal (𝓞 K))⁰}
    (hA : ¬ IsSquare A) :
    IdealArithmeticFunction.convolution 1
        (MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction A = 0 := by
  classical
  rw [convolution_one_liouville_apply, ite_eq_right]
  rintro ⟨B, rfl⟩
  exact hA ⟨B, sq B⟩

/-- **Twisted Liouville convolution.** For any completely multiplicative ideal weight `χ`,
`((χ * λ_K) * χ)(A) = χ A * (1 * λ_K)(A)` at every nonzero ideal `A`. -/
theorem convolution_mul_liouville_apply (χ : MultiplicativeIdealWeight K)
    (A : (Ideal (𝓞 K))⁰) :
    IdealArithmeticFunction.convolution
        (χ * MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction
        χ.toIdealArithmeticFunction A =
      χ A * IdealArithmeticFunction.convolution 1
        (MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction A := by
  rw [IdealArithmeticFunction.convolution_apply, IdealArithmeticFunction.convolution_comm,
    IdealArithmeticFunction.convolution_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpA : ((p.1 : Ideal (𝓞 K)) * p.2) = A := by
    simpa [Submonoid.coe_mul] using congrArg Subtype.val (Ideal.mem_divisorsAntidiagonal.mp hp)
  simp only [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.mul_apply, Pi.one_apply, mul_one]
  rw [← hpA, map_mul]
  ring

open Classical in
/-- **Norm coefficients of `(χ * λ_K) * χ` are the square dilation of `normCoeff K (χ ^ 2)`.** -/
theorem normCoeff_convolution_mul_liouville_eq_dilateSq (χ : MultiplicativeIdealWeight K) :
    normCoeff K (IdealArithmeticFunction.convolution
        (χ * MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction
        χ.toIdealArithmeticFunction) =
      ArithmeticFunction.dilateSq (normCoeff K (χ ^ 2).toIdealArithmeticFunction) := by
  ext n
  by_cases hn : IsSquare n
  · obtain ⟨m, rfl⟩ := hn
    rw [← sq, ArithmeticFunction.dilateSq_apply_sq,
      normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber,
      ← Finset.sum_filter_of_ne (p := IsSquare) fun A _ hne ↦ by_contra fun hnsq ↦ hne (by
        rw [convolution_mul_liouville_apply, convolution_one_liouville_apply_of_not_isSquare hnsq,
          mul_zero]),
      sum_normFiber_sq_filter_isSquare]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [convolution_mul_liouville_apply, convolution_one_liouville_apply_sq, mul_one]
    simp [SubmonoidClass.coe_pow]
  · rw [ArithmeticFunction.dilateSq_apply_of_not_isSquare _ hn, normCoeff_eq_sum_normFiber]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    have hnsq : ¬ IsSquare A := by
      rintro ⟨B, rfl⟩
      exact hn ⟨Ideal.absNorm (B : Ideal (𝓞 K)), by
        rw [← (mem_normFiber K).mp hA, Submonoid.coe_mul, map_mul]⟩
    rw [convolution_mul_liouville_apply, convolution_one_liouville_apply_of_not_isSquare hnsq,
      mul_zero]

/-- **Product identity for `L(χ * λ_K, s) * L(χ, s)`.** Whenever both norm-regrouped series
converge absolutely at `s`, their product is `L(χ ^ 2, 2 * s)`. -/
theorem LSeries_normCoeff_convolution_mul_liouville (χ : MultiplicativeIdealWeight K) {s : ℂ}
    (hψ : LSeriesSummable
      (normCoeff K (χ * MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction) s)
    (hχ : LSeriesSummable (normCoeff K χ.toIdealArithmeticFunction) s) :
    LSeries (normCoeff K (χ * MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction) s *
        LSeries (normCoeff K χ.toIdealArithmeticFunction) s =
      LSeries (normCoeff K (χ ^ 2).toIdealArithmeticFunction) (2 * s) := by
  rw [← LSeries_normCoeff_convolution hψ hχ, normCoeff_convolution_mul_liouville_eq_dilateSq,
    ArithmeticFunction.LSeries_dilateSq]

/-- **Norm coefficients of `1 * λ_K` are the square dilation of `normCoeff K 1`.** -/
theorem normCoeff_convolution_one_liouville_eq_dilateSq :
    normCoeff K (IdealArithmeticFunction.convolution 1
        (MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction) =
      ArithmeticFunction.dilateSq (normCoeff K (1 : IdealArithmeticFunction K)) := by
  rw [IdealArithmeticFunction.convolution_comm]
  simpa using normCoeff_convolution_mul_liouville_eq_dilateSq (1 : MultiplicativeIdealWeight K)

/-- **Totalized `LSeries` identity for `1 * λ_K`.** For every `s : ℂ`, the `tsum`-defined
`LSeries` of `1 * λ_K` at `s` equals `ζ_K(2s)` (both sides being totalized by `0` outside
their half-plane of convergence `Re s > 1 / 2`, where `LSeries` is the convergent Dirichlet series
by `LSeriesSummable_normCoeff_convolution_one_liouville_iff`). -/
theorem LSeries_normCoeff_convolution_one_liouville_eq_dedekindZeta_two_mul (s : ℂ) :
    LSeries (normCoeff K (IdealArithmeticFunction.convolution 1
      (MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction)) s =
      dedekindZeta K (2 * s) := by
  rw [dedekindZeta_eq_LSeries_normCoeff_one, normCoeff_convolution_one_liouville_eq_dilateSq,
    ArithmeticFunction.LSeries_dilateSq]

/-- The Dirichlet series of `1 * λ_K` converges absolutely exactly on `Re s > 1 / 2`. -/
theorem LSeriesSummable_normCoeff_convolution_one_liouville_iff {s : ℂ} :
    LSeriesSummable (normCoeff K (IdealArithmeticFunction.convolution 1
      (MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction)) s ↔ 1 / 2 < s.re := by
  rw [normCoeff_convolution_one_liouville_eq_dilateSq,
    ArithmeticFunction.LSeriesSummable_dilateSq_iff, LSeriesSummable_normCoeff_one_iff]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  constructor <;> intro h <;> linarith

/-- **Sharpness of the lower bound `1 / 2`.** The ideal Liouville weight satisfies
`((liouville K) ^ 2).IsTrivialOnGood` and its convolution `1 * λ_K` has exact abscissa of absolute
convergence `1 / 2`. -/
theorem abscissaOfAbsConv_normCoeff_convolution_one_liouville :
    LSeries.abscissaOfAbsConv (normCoeff K (IdealArithmeticFunction.convolution 1
      (MultiplicativeIdealWeight.liouville K).toIdealArithmeticFunction)) =
        ((1 / 2 : ℝ) : EReal) :=
  TauCeti.LSeries.abscissaOfAbsConv_eq_of_LSeriesSummable_iff fun _ ↦
    LSeriesSummable_normCoeff_convolution_one_liouville_iff

end TauCeti
