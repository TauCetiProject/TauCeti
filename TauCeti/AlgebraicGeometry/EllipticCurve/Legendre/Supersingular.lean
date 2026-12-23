/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.HassePolynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
-- The coefficient criterion and finite-field descent.
import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.HasseCoefficient
-- The formal-group Hasse invariant over an arbitrary field of characteristic `p`.
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Supersingular Legendre curves

Over a finite field `F` of odd characteristic `p`, the Legendre curve `y² = x (x - 1) (x - λ)` is
supersingular exactly when the coefficient of `X ^ (p - 1)` in
`(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes. This is the normal-form criterion of Silverman
V.4.1(a) for the cubic `X (X - 1) (X - λ)`; the coefficient is the polynomial in `λ` whose roots
are the supersingular Legendre parameters (Silverman V.4.1(b)). Finite-field descent gives
the same criterion for parameters integral over the prime field.

Over an arbitrary field of characteristic `p` the criterion holds for every parameter.
Supersingularity is the vanishing of the coefficient of `T ^ (p - 1)` in the invariant
differential of the formal group, and for the Legendre curve this coefficient is the value at `λ`
of a polynomial over `𝔽_p`: the coefficient for the generic Legendre curve over `𝔽_p[T]`. That
polynomial is nonzero, because it does not vanish at an ordinary parameter over an algebraic
closure of `𝔽_p`, so a parameter transcendental over `𝔽_p` gives an ordinary curve; it is not a
root of the Hasse polynomial either. In odd characteristic the Hasse polynomial supplies a
supersingular Legendre curve over any algebraically closed field.

## Main results

* `TauCeti.isSupersingular_legendre_iff`: the Legendre curve `y² = x (x - 1) (x - λ)` is
  supersingular exactly when the coefficient of `X ^ (p - 1)` in
  `(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes.

* `TauCeti.isSupersingular_legendre_iff_eval_legendreHassePolynomial_eq_zero`: the
  Hasse-polynomial criterion over any field of odd characteristic `p`.
* `TauCeti.exists_isSupersingular_legendre`: in odd characteristic an algebraically closed
  field has an elliptic supersingular Legendre curve.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.4.1.
-/

public section

open IntermediateField Polynomial WeierstrassCurve

namespace TauCeti

section FiniteField

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [CharP F p]

/-- **Supersingular Legendre curves** (the coefficient form of Silverman V.4.1(b), over a finite
field): over a finite field of odd characteristic `p`, the elliptic curve `y² = x (x - 1) (x - λ)`
is supersingular exactly when the coefficient of `X ^ (p - 1)` in
`(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes. -/
theorem isSupersingular_legendre_iff (l : F) [(legendre l).IsElliptic] (hp : p ≠ 2) :
    (legendre l).IsSupersingular p ↔
      ((X * (X - 1) * (X - C l)) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  -- the cubic of `legendre l` is `X³ - (1 + l) X² + l X = X (X - 1) (X - l)`
  have hf : X ^ 3 + C (legendre l).a₂ * X ^ 2 + C (legendre l).a₄ * X + C (legendre l).a₆ =
      X * (X - 1) * (X - C l) := by
    simp only [legendre_a₂, legendre_a₄, legendre_a₆, map_neg, map_add, map_one, map_zero]
    ring
  rw [isSupersingular_iff_coeff_pow_eq_zero_of_isCharNeTwoNF _ hp, hf]

end FiniteField

section PrimeCharacteristic

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

/-- At a Legendre parameter integral over the prime field, supersingularity is equivalent to
vanishing of the Legendre Hasse polynomial, by descent to the finite field the parameter
generates. -/
private theorem isSupersingular_legendre_iff_of_isIntegral
    [Algebra (ZMod p) K] (l : K) [(legendre l).IsElliptic] (hl : IsIntegral (ZMod p) l)
    (hp : p ≠ 2) :
    (legendre l).IsSupersingular p ↔
      (legendreHassePolynomial K ((p - 1) / 2)).eval l = 0 := by
  let F := (ZMod p)⟮l⟯
  let t : F := ⟨l, IntermediateField.mem_adjoin_simple_self (ZMod p) l⟩
  let : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hl
  let : Finite F := Module.finite_of_finite (ZMod p)
  let : CharP F p := IntermediateField.charP F p
  have ht : algebraMap F K t = l := IntermediateField.algebraMap_apply F t
  have hmap : (legendre t).baseChange K = legendre l := by
    rw [WeierstrassCurve.baseChange, map_legendre, ht]
  let : (legendre t).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, ← isUnit_map_iff (algebraMap F K),
      WeierstrassCurve.algebraMap_Δ_of_baseChange_eq hmap]
    exact (legendre l).isUnit_Δ
  have hindex : p - 1 = 2 * ((p - 1) / 2) := by
    obtain ⟨n, hn⟩ := (Fact.out : p.Prime).even_sub_one hp
    omega
  have hcriterion : (legendre t).IsSupersingular p ↔
      (legendreHassePolynomial F ((p - 1) / 2)).eval t = 0 := by
    have hcoeff := congrArg (fun i =>
      ((X * (X - 1) * (X - C t)) ^ ((p - 1) / 2)).coeff i) hindex
    rw [isSupersingular_legendre_iff t hp, hcoeff, coeff_legendre_cubic_pow]
    simp
  have heval :
      (legendreHassePolynomial K ((p - 1) / 2)).eval l =
        algebraMap F K ((legendreHassePolynomial F ((p - 1) / 2)).eval t) := by
    rw [← map_legendreHassePolynomial (algebraMap F K), ← ht, eval_map_apply]
  rw [← hmap, WeierstrassCurve.isSupersingular_baseChange_iff, hcriterion, heval,
    map_eq_zero_iff _ (algebraMap F K).injective]

/-- The Hasse invariant of a Legendre curve in characteristic `p` is the value at its parameter
of the Hasse invariant of the generic Legendre curve over `𝔽_p[T]`, the coefficient of `T ^ (p - 1)`
in the invariant differential of its formal group. -/
private theorem isSupersingular_legendre_iff_aeval_eq_zero [CharP K p] [Algebra (ZMod p) K]
    (l : K) [(legendre l).IsElliptic] :
    (legendre l).IsSupersingular p ↔
      aeval l (PowerSeries.coeff (p - 1)
        (formalGroup (legendre (X : (ZMod p)[X]))).invariantDifferential) = 0 := by
  have hmap : (legendre (X : (ZMod p)[X])).map (aeval l).toRingHom = legendre l := by
    rw [map_legendre, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
  rw [isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero, ← hmap,
    map_formalGroup, FormalGroup.coeff_invariantDifferential_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

/-- In odd characteristic `p`, the Hasse invariant of the generic Legendre curve over `𝔽_p[T]` is
a nonzero polynomial: it does not vanish at an ordinary Legendre parameter over an algebraic
closure of `𝔽_p`. -/
private theorem coeff_invariantDifferential_formalGroup_legendre_X_ne_zero (hp : p ≠ 2) :
    PowerSeries.coeff (p - 1)
      (formalGroup (legendre (X : (ZMod p)[X]))).invariantDifferential ≠ 0 := by
  let L := AlgebraicClosure (ZMod p)
  -- an algebraic closure of `𝔽_p` is infinite, so some parameter is neither `0`, `1` nor a root
  -- of the Hasse polynomial
  obtain ⟨t, ht⟩ : ∃ t : L,
      (X * (X - C 1) * legendreHassePolynomial L ((p - 1) / 2)).eval t ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1))
      (monic_legendreHassePolynomial _).ne_zero (zero_of_eval_zero _ h)
  simp only [eval_mul, eval_X, eval_sub, eval_C, mul_ne_zero_iff, sub_ne_zero] at ht
  obtain ⟨⟨h0, h1⟩, hH⟩ := ht
  have h2 : (2 : L) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq L p])
  let : (legendre t).IsElliptic := (isElliptic_legendre_iff_ne_zero t h2).mpr ⟨h0, h1⟩
  intro hc
  refine hH ((isSupersingular_legendre_iff_of_isIntegral t (Algebra.IsIntegral.isIntegral t)
    hp).mp ?_)
  rw [isSupersingular_legendre_iff_aeval_eq_zero, hc, map_zero]

/-- **Supersingular Legendre curves** (Silverman V.4.1(b)). Over any field of odd prime
characteristic `p`, the elliptic curve `y² = x (x - 1) (x - λ)` is supersingular exactly when `λ`
is a root of the Legendre Hasse polynomial `∑ᵢ ((p - 1) / 2).choose i ^ 2 Tⁱ`. A parameter
transcendental over `𝔽_p` gives an ordinary curve. -/
theorem isSupersingular_legendre_iff_eval_legendreHassePolynomial_eq_zero [CharP K p] (l : K)
    [(legendre l).IsElliptic] (hp : p ≠ 2) :
    (legendre l).IsSupersingular p ↔
      (legendreHassePolynomial K ((p - 1) / 2)).eval l = 0 := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  by_cases hl : IsIntegral (ZMod p) l
  · exact isSupersingular_legendre_iff_of_isIntegral l hl hp
  -- a parameter that is not algebraic over `𝔽_p` is neither supersingular nor a root
  refine iff_of_false (fun h ↦ hl (IsAlgebraic.isIntegral ⟨_,
    coeff_invariantDifferential_formalGroup_legendre_X_ne_zero hp,
      (isSupersingular_legendre_iff_aeval_eq_zero l).mp h⟩)) fun h ↦ hl ?_
  refine ⟨_, monic_legendreHassePolynomial ((p - 1) / 2), ?_⟩
  rwa [eval₂_eq_eval_map, map_legendreHassePolynomial]

/-- Over any algebraically closed field of odd prime characteristic, there is an elliptic
supersingular Legendre curve. -/
theorem exists_isSupersingular_legendre [CharP K p] [IsAlgClosed K] (hp : p ≠ 2) :
    ∃ (l : K) (_ : (legendre l).IsElliptic), (legendre l).IsSupersingular p := by
  obtain ⟨l, hroot, h0, h1⟩ :=
    exists_root_legendreHassePolynomial_ne_zero_ne_one (K := K) hp
  let : (legendre l).IsElliptic :=
    (isElliptic_legendre_iff_ne_zero l (Ring.two_ne_zero (by rwa [ringChar.eq K p]))).mpr ⟨h0, h1⟩
  exact ⟨l, inferInstance,
    (isSupersingular_legendre_iff_eval_legendreHassePolynomial_eq_zero l hp).mpr hroot⟩

end PrimeCharacteristic

end TauCeti
