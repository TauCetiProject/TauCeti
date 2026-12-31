/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MonoidAlgebra.UniqueFactorization
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The generic ring of the Birman–Murakami–Wenzl algebras

The Birman–Murakami–Wenzl algebras and Kauffman's tangle algebras have three parameters: the
eigenvalue `λ` of a crossing on the cap-cup of its two strands, which is a unit, the skein
parameter `z`, and the value `δ` of a closed loop. Multiplying the skein relation by a cap-cup shows
that they should satisfy `λ⁻¹ - λ = z (δ - 1)`, and the generic ring

`Λ = ℤ[λ^{±1}, z, δ] / (λ⁻¹ - λ - z (δ - 1))`

of Morton and Wassermann is the universal commutative ring with such parameters. This file
constructs `Λ` with its universal property, and proves that it is an integral domain which embeds
into the ring `ℤ[λ^{±1}, z^{±1}]` of Laurent polynomials in two variables by solving the relation
for `δ`.

The relation is linear in `δ`: over the unique factorization domain `ℤ[λ^{±1}, z]` it is the
polynomial `z δ - (z + λ⁻¹ - λ)`, whose coefficients are relatively prime, so it is prime.

## Main definitions

* `TauCeti.BMWAlgebra.GenericRing`: the generic ring `Λ`, with its parameters
  `GenericRing.lam` (a unit), `GenericRing.z` and `GenericRing.δ`.
* `TauCeti.BMWAlgebra.GenericRing.lift`: the ring homomorphism from `Λ` given by parameters that
  satisfy the relation. It is unique by `GenericRing.hom_ext`.
* `TauCeti.BMWAlgebra.GenericRing.toLaurent`: the homomorphism `Λ → ℤ[λ^{±1}, z^{±1}]` with
  `δ ↦ 1 + (λ⁻¹ - λ) z⁻¹`.

## Main results

* `TauCeti.BMWAlgebra.GenericRing.inv_lam_sub_lam`: the defining relation of `Λ`.
* `TauCeti.BMWAlgebra.GenericRing.isDomain`: `Λ` is an integral domain.
* `TauCeti.BMWAlgebra.GenericRing.toLaurent_injective`: `Λ` embeds into `ℤ[λ^{±1}, z^{±1}]`.

## References

* H. R. Morton and A. J. Wassermann, *A basis for the Birman–Wenzl algebra*,
  [arXiv:1012.3116](https://arxiv.org/abs/1012.3116), §2.2.
-/

public section

open LaurentPolynomial (T genericUnit)
open scoped LaurentPolynomial Polynomial

namespace TauCeti.BMWAlgebra

/-- The defining relation `z δ - (z + (λ⁻¹ - λ))` of the generic ring, as a polynomial in `δ` over
the polynomials in `z` over the Laurent polynomials in `λ`. -/
private noncomputable def genericRelation : ℤ[T;T⁻¹][X][X] :=
  .C .X * .X - .C (.X + .C (T (-1) - T 1))

/-- **The generic ring** `Λ = ℤ[λ^{±1}, z, δ] / (λ⁻¹ - λ - z (δ - 1))` of Morton and Wassermann,
the ring of parameters of the Birman–Murakami–Wenzl algebras. -/
def GenericRing : Type :=
  AdjoinRoot genericRelation

namespace GenericRing

@[no_expose] noncomputable instance : CommRing GenericRing :=
  inferInstanceAs (CommRing (AdjoinRoot genericRelation))

/-- The quotient map onto the generic ring. -/
private noncomputable def mk : ℤ[T;T⁻¹][X][X] →+* GenericRing :=
  AdjoinRoot.mk genericRelation

private theorem mk_surjective : Function.Surjective mk :=
  AdjoinRoot.mk_surjective

private theorem mk_genericRelation : mk genericRelation = 0 :=
  AdjoinRoot.mk_self

/-- The parameter `λ` of the generic ring, a unit: the eigenvalue of a crossing on the cap-cup of
its two strands. -/
noncomputable def lam : GenericRingˣ :=
  Units.map (mk.comp (Polynomial.C.comp Polynomial.C)).toMonoidHom (genericUnit ℤ)

/-- The skein parameter `z` of the generic ring. -/
noncomputable def z : GenericRing :=
  mk (.C .X)

/-- The loop parameter `δ` of the generic ring: the value of a closed loop. -/
noncomputable def δ : GenericRing :=
  mk .X

private theorem val_lam : (lam : GenericRing) = mk (.C (.C (T 1))) := by
  simp [lam]

private theorem z_eq_mk : z = mk (.C .X) := by
  simp [z]

private theorem δ_eq_mk : δ = mk .X := by
  simp [δ]

private theorem val_inv_lam : (↑lam⁻¹ : GenericRing) = mk (.C (.C (T (-1)))) := by
  simp [lam, ← map_inv]

/-- **The defining relation of the generic ring**: `λ⁻¹ - λ = z (δ - 1)`. -/
theorem inv_lam_sub_lam : (↑lam⁻¹ - ↑lam : GenericRing) = z * (δ - 1) := by
  have h := mk_genericRelation
  simp only [genericRelation, map_sub, map_add, map_mul] at h
  rw [val_lam, val_inv_lam, z_eq_mk, δ_eq_mk]
  linear_combination -h

section Lift

variable {R : Type*} [CommRing R] (l : Rˣ) (s d : R) (h : (↑l⁻¹ - ↑l : R) = s * (d - 1))

/-- **The universal property of the generic ring**: parameters `l`, `s` and `d` of a commutative
ring, with `l` a unit and `l⁻¹ - l = s (d - 1)`, define a ring homomorphism with `λ ↦ l`, `z ↦ s`
and `δ ↦ d`. -/
noncomputable def lift : GenericRing →+* R :=
  AdjoinRoot.lift
      (Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) l) s) d <| by
    simp only [genericRelation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, map_sub,
      LaurentPolynomial.eval₂_T, zpow_one, zpow_neg]
    linear_combination -h

private theorem lift_mk (f : ℤ[T;T⁻¹][X][X]) : lift l s d h (mk f) =
    f.eval₂ (Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) l) s) d :=
  AdjoinRoot.lift_mk _ _

@[simp]
theorem lift_lam : lift l s d h lam = l := by
  simp [val_lam, lift_mk]

@[simp]
theorem lift_inv_lam : lift l s d h ↑lam⁻¹ = ↑l⁻¹ := by
  simp [val_inv_lam, lift_mk]

@[simp]
theorem lift_z : lift l s d h z = s := by
  simp [z_eq_mk, lift_mk]

@[simp]
theorem lift_δ : lift l s d h δ = d := by
  simp [δ_eq_mk, lift_mk]

end Lift

/-- Ring homomorphisms out of the generic ring that agree at `λ`, `z` and `δ` are equal. -/
@[ext]
theorem hom_ext {R : Type*} [Semiring R] {f g : GenericRing →+* R} (hlam : f lam = g lam)
    (hz : f z = g z) (hδ : f δ = g δ) : f = g := by
  rw [← RingHom.cancel_right mk_surjective]
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext'
    (LaurentPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) hz) hδ
  simpa [val_lam] using hlam

/-- The relation of the generic ring is a prime polynomial in `δ`. -/
private theorem prime_genericRelation : Prime genericRelation := by
  rw [genericRelation, sub_eq_add_neg, ← Polynomial.C_neg]
  refine (Polynomial.irreducible_C_mul_X_add_C Polynomial.X_ne_zero ?_).prime
  -- `z` is prime, and it does not divide the constant coefficient since `λ⁻¹ ≠ λ`.
  rw [Polynomial.irreducible_X.isRelPrime_iff_not_dvd, dvd_neg, dvd_add_right dvd_rfl,
    Polynomial.X_dvd_iff, Polynomial.coeff_C_zero]
  exact LaurentPolynomial.T_sub_T_ne_zero (by decide)

/-- **The generic ring is an integral domain.** -/
instance isDomain : IsDomain GenericRing :=
  AdjoinRoot.isDomain_of_prime prime_genericRelation

/-- **The generic ring in Laurent polynomials**: the homomorphism `Λ → ℤ[λ^{±1}, z^{±1}]` that
solves the relation for `δ`, with `δ ↦ 1 + (λ⁻¹ - λ) z⁻¹`. The inner Laurent variable is `λ`, the
outer one is `z`. -/
noncomputable def toLaurent : GenericRing →+* ℤ[T;T⁻¹][T;T⁻¹] :=
  lift (Units.map LaurentPolynomial.C.toMonoidHom (genericUnit ℤ)) (T 1)
    (1 + LaurentPolynomial.C (T (-1) - T 1) * T (-1)) <| by
    rw [add_sub_cancel_left, mul_left_comm, ← LaurentPolynomial.T_add]
    simp

@[simp]
theorem toLaurent_lam : toLaurent lam = LaurentPolynomial.C (T 1) := by
  simp [toLaurent]

@[simp]
theorem toLaurent_inv_lam : toLaurent ↑lam⁻¹ = LaurentPolynomial.C (T (-1)) := by
  simp [toLaurent]

@[simp]
theorem toLaurent_z : toLaurent z = T 1 := by
  simp [toLaurent]

@[simp]
theorem toLaurent_δ : toLaurent δ = 1 + LaurentPolynomial.C (T (-1) - T 1) * T (-1) := by
  simp [toLaurent]

/-- The skein parameter `z` of the generic ring is not zero. -/
theorem z_ne_zero : z ≠ 0 :=
  ne_zero_of_map (f := toLaurent) <| by
    simpa using (LaurentPolynomial.isUnit_T (R := ℤ[T;T⁻¹]) 1).ne_zero

/-- On the polynomials in `λ^{±1}` and `z`, the map `toLaurent` is the inclusion into the Laurent
polynomials. -/
private theorem toLaurent_mk_C (p : ℤ[T;T⁻¹][X]) :
    toLaurent (mk (.C p)) = Polynomial.toLaurent p := by
  have h : (toLaurent.comp mk).comp Polynomial.C = Polynomial.toLaurent := by
    refine Polynomial.ringHom_ext' (LaurentPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) ?_
    · simpa [val_lam] using toLaurent_lam
    · simpa [z_eq_mk] using toLaurent_z
  exact congr($h p)

/-- A power of `z` clears `δ` from every element of the generic ring. -/
private theorem exists_z_pow_mul_eq_mk_C (x : GenericRing) :
    ∃ (n : ℕ) (p : ℤ[T;T⁻¹][X]), z ^ n * x = mk (.C p) := by
  -- `GenericRing` is by definition `AdjoinRoot genericRelation`, where `genericRelation` has the
  -- form `C a * X - C g` with `a = X`, and `mk ∘ C` is by definition `AdjoinRoot.of`.
  obtain ⟨n, p, hp⟩ : ∃ (n : ℕ) (p : ℤ[T;T⁻¹][X]), mk (.C (.X ^ n)) * x = mk (.C p) :=
    AdjoinRoot.exists_of_pow_mul_eq_of_C_mul_X_sub_C x
  exact ⟨n, p, by rwa [map_pow, map_pow, ← z_eq_mk] at hp⟩

/-- **The generic ring embeds into the Laurent polynomials** in `λ` and `z`. -/
theorem toLaurent_injective : Function.Injective toLaurent := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, p, hp⟩ := exists_z_pow_mul_eq_mk_C x
  have h : Polynomial.toLaurent p = 0 := by
    rw [← toLaurent_mk_C, ← hp, map_mul, hx, mul_zero]
  rw [Polynomial.toLaurent_eq_zero.mp h, map_zero, map_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero n z_ne_zero)

end GenericRing

end TauCeti.BMWAlgebra
