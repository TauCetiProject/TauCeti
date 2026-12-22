/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.ContentIdeal
import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# Bivariate specialization

In the bivariate polynomial ring `R[X][Y]`, a coefficient homomorphism `evalRingHom b : R[X] →+* R`
evaluates the inner variable `X` at `b`, yielding the univariate fiber `P(b, Y)`. Over a
nontrivial commutative ring, this inner-variable specialization of any primitive bivariate
polynomial `F : R[X][Y]` is nonzero for every `b : R`
(`Polynomial.IsPrimitive.map_evalRingHom_ne_zero`).

## Main results

* `Polynomial.IsPrimitive.map_evalRingHom_ne_zero`: over a nontrivial commutative ring,
  specializing the inner variable `X` of a primitive bivariate polynomial `F : R[X][Y]` at any
  `b : R` yields a nonzero polynomial `F(b, Y)`.
* `Polynomial.IsPrimitive.isAlgebraic_of_aevalAeval_eq_zero`: in a primitive bivariate relation,
  algebraicity of the inner value implies algebraicity of the outer value.
* `Polynomial.ker_aevalAeval_eq_span_of_map_eq_minpoly`: a polynomial that specializes to a
  minimal polynomial generates the kernel of bivariate evaluation when specialization on the
  coefficients is injective.

## Provenance

The kernel criterion generalizes Xiangmiao Yin's modular-polynomial argument in
[`evalJLevel_eq_zero_iff` and `definingIdeal_eq_ker`](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Test/ModularPolynomialCurve/PlaneModel.lean#L33-L47).
-/

public section

open scoped IntermediateField Polynomial.Bivariate

namespace Polynomial

/-- Over a nontrivial commutative ring, specializing the inner variable `X` (i.e. evaluating the
coefficient polynomials in `R[X]`) of a primitive bivariate polynomial `F : R[X][Y]` at any scalar
`b : R` yields a nonzero univariate polynomial `F(b, Y)` (unlike specializing the outer variable
`Y`, which can vanish). -/
theorem IsPrimitive.map_evalRingHom_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {F : R[X][Y]} (hF : F.IsPrimitive) (b : R) :
    F.map (evalRingHom b) ≠ 0 := by
  intro h0
  have hdvd : C (X - C b) ∣ F := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [dvd_iff_isRoot, IsRoot]
    have hi : (F.map (evalRingHom b)).coeff i = 0 := by rw [h0, coeff_zero]
    simpa [coeff_map] using hi
  exact not_isUnit_X_sub_C b (hF _ hdvd)

/-- In a primitive bivariate relation over a field, algebraicity of the inner value implies
algebraicity of the outer value. -/
theorem IsPrimitive.isAlgebraic_of_aevalAeval_eq_zero
    {k K : Type*} [Field k] [Field K] [Algebra k K] {P : k[X][Y]} (hP : P.IsPrimitive)
    {w z : K} (h : aevalAeval w z P = 0) (hw : IsAlgebraic k w) : IsAlgebraic k z := by
  let Q : Polynomial k⟮w⟯ := P.map (aeval (IntermediateField.AdjoinSimple.gen k w)).toRingHom
  have hQ : Q ≠ 0 := by
    intro h0
    have h := P.contentIdeal_map_eq_map_contentIdeal
      (aeval (IntermediateField.AdjoinSimple.gen k w)).toRingHom
    dsimp only [Q] at h0
    rw [h0, contentIdeal_zero, (isPrimitive_iff_contentIdeal_eq_top P).mp hP,
      Ideal.map_top] at h
    exact bot_ne_top h
  have hroot : aeval z Q = 0 := by
    simpa only [Q, aeval_map_aeval, IntermediateField.algebraMap_apply,
      IntermediateField.AdjoinSimple.coe_gen] using h
  have : Algebra.IsAlgebraic k k⟮w⟯ := IntermediateField.isAlgebraic_adjoin_simple hw.isIntegral
  have hz : IsAlgebraic k⟮w⟯ z := ⟨Q, hQ, hroot⟩
  exact hz.restrictScalars k

/-- If specialization at `x` embeds the coefficient ring and takes `P` to the minimal
polynomial of `y`, then `P` generates all bivariate relations between `x` and `y`. -/
theorem ker_aevalAeval_eq_span_of_map_eq_minpoly {R A B : Type*}
    [CommRing R] [Field A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] (x : A) (y : B) {P : R[X][Y]}
    (hx : Function.Injective (aeval x : R[X] →ₐ[R] A))
    (hm : P.map (aeval x : R[X] →ₐ[R] A).toRingHom = minpoly A y) :
    RingHom.ker (aevalAeval (R := R) (algebraMap A B x) y).toRingHom = Ideal.span {P} := by
  ext q
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Ideal.mem_span_singleton]
  calc
    aevalAeval (algebraMap A B x) y q = 0 ↔
        aeval y (q.map (aeval x : R[X] →ₐ[R] A).toRingHom) = 0 := by rw [aeval_map_aeval]
    _ ↔ minpoly A y ∣ q.map (aeval x : R[X] →ₐ[R] A).toRingHom := minpoly.dvd_iff.symm
    _ ↔ P ∣ q := by
      by_cases hy : IsIntegral A y
      · have hP : P.Monic := Polynomial.monic_of_injective hx (hm.symm ▸ minpoly.monic hy)
        rw [← hm, map_dvd_map _ hx hP]
      · have hzero := minpoly.eq_zero hy
        have hP : P = 0 := (Polynomial.map_eq_zero_iff hx).mp (hm.trans hzero)
        rw [hzero, hP, zero_dvd_iff, zero_dvd_iff, Polynomial.map_eq_zero_iff hx]

end Polynomial
