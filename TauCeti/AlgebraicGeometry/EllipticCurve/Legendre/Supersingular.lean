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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Supersingular Legendre curves

Over a finite field `F` of odd characteristic `p`, the Legendre curve `y² = x (x - 1) (x - λ)` is
supersingular exactly when the coefficient of `X ^ (p - 1)` in
`(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes. This is the normal-form criterion of Silverman
V.4.1(a) for the cubic `X (X - 1) (X - λ)`; the coefficient is the polynomial in `λ` whose roots
are the supersingular Legendre parameters (Silverman V.4.1(b)). Finite-field descent gives
the same criterion for parameters integral over the prime field. In odd characteristic the Hasse
polynomial supplies a supersingular Legendre curve over any algebraically closed field.

## Main results

* `TauCeti.isSupersingular_legendre_iff`: the Legendre curve `y² = x (x - 1) (x - λ)` is
  supersingular exactly when the coefficient of `X ^ (p - 1)` in
  `(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes.

* `TauCeti.isSupersingular_legendre_iff_eval_hassePolynomial_eq_zero_of_isIntegral`:
  the Hasse-polynomial criterion for a parameter integral over the prime field.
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
vanishing of the Legendre Hasse polynomial. This applies in particular to all elliptic Legendre
parameters over the algebraic closure of `ZMod p`. -/
theorem isSupersingular_legendre_iff_eval_hassePolynomial_eq_zero_of_isIntegral
    [Algebra (ZMod p) K] (l : K) [(legendre l).IsElliptic] (hl : IsIntegral (ZMod p) l)
    (hp : p ≠ 2) :
    (legendre l).IsSupersingular p ↔
      (legendreHassePolynomial K ((p - 1) / 2)).eval l = 0 := by
  let F := (ZMod p)⟮l⟯
  let t : F := ⟨l, IntermediateField.mem_adjoin_simple_self (ZMod p) l⟩
  let : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hl
  let : Finite F := Module.finite_of_finite (ZMod p)
  let : CharP F p := IntermediateField.charP F p
  have ht : algebraMap F K t = l := rfl
  have hmap : (legendre t).baseChange K = legendre l := by
    rw [WeierstrassCurve.baseChange, map_legendre, ht]
  let : (legendre t).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    intro h
    have hΔ : (legendre l).Δ = 0 := by
      rw [← hmap, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h, map_zero]
    exact (legendre l).isUnit_Δ.ne_zero hΔ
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

/-- Over any algebraically closed field of odd prime characteristic, there is an elliptic
supersingular Legendre curve. A Hasse-polynomial root is integral over the prime field because
the polynomial is monic and obtained by mapping coefficients from that field. -/
theorem exists_isSupersingular_legendre [CharP K p] [IsAlgClosed K] (hp : p ≠ 2) :
    ∃ (l : K) (_ : (legendre l).IsElliptic), (legendre l).IsSupersingular p := by
  obtain ⟨l, hroot, h0, h1⟩ :=
    exists_root_legendreHassePolynomial_ne_zero_ne_one (K := K) hp
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hdvd := (CharP.cast_eq_zero_iff K p 2).mp h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)
  let : (legendre l).IsElliptic := (isElliptic_legendre_iff_ne_zero l h2).mpr ⟨h0, h1⟩
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  have hl : IsIntegral (ZMod p) l := by
    refine ⟨_, monic_legendreHassePolynomial ((p - 1) / 2), ?_⟩
    rwa [eval₂_eq_eval_map, map_legendreHassePolynomial]
  exact ⟨l, inferInstance,
    (isSupersingular_legendre_iff_eval_hassePolynomial_eq_zero_of_isIntegral l hl hp).mpr hroot⟩

end PrimeCharacteristic

end TauCeti
