/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.GroupTheory.FiniteAbelian.EulerFactor
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Local Euler factors of finite abelian extensions

At a prime of the base number field, the product of the rank-one Artin Euler polynomials over
the characters of the abelian Galois group equals the product of the Dedekind zeta Euler
polynomials over primes above it. A character contributes a linear factor when it is trivial
on inertia and contributes one otherwise.

The proof adapts Axiom Math's `localEulerPolynomial` in *DedekindZetaZeroFree* to the native
Frobenius relation and proves the comparison as a polynomial identity.
-/

public section

open scoped NumberField IsMulCommutative
open Polynomial

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- The order of the quotient by inertia is the number of primes above the base prime times
the residue degree. -/
private theorem card_quotient_inertia [IsGalois K L]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver p.asIdeal] :
    Nat.card ((L ≃ₐ[K] L) ⧸ Q.inertia (L ≃ₐ[K] L)) =
      (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L)).card * Q.inertiaDeg (𝓞 K) := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := { to_finiteDimensional := Module.Finite.left ℚ K L }
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := L ≃ₐ[K] L) p.asIdeal Q
  rw [← IsDedekindDomain.coe_primesOverFinset p.ne_bot (𝓞 L), Set.ncard_coe_finset] at h
  have hi := (Q.inertia (L ≃ₐ[K] L)).card_eq_card_quotient_mul_card_subgroup
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Q.inertia (L ≃ₐ[K] L)))
  calc
    _ = Nat.card (L ≃ₐ[K] L) := hi.symm
    _ = _ := by simpa only [mul_assoc, mul_comm, mul_left_comm] using h.symm

/-- At every prime of an abelian extension of number fields, the product of the Dedekind zeta
Euler polynomials is the product of the one-dimensional Artin Euler polynomials. The
Frobenius can be any arithmetic Frobenius at a chosen prime above the base prime. -/
theorem prod_primesOver_one_sub_X_pow_eq_prod_abelianCharacter
    [IsAbelianGalois K L] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) [W.asIdeal.LiesOver p.asIdeal]
    {R : Type*} [CommRing R] [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent ((L ≃ₐ[K] L) ⧸ W.asIdeal.inertia (L ≃ₐ[K] L)))]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ W.asIdeal) :
    (∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
      (1 - (X : R[X]) ^ Q.inertiaDeg (𝓞 K))) =
      ∏ᶠ χ : {χ : (L ≃ₐ[K] L) →* Rˣ // W.asIdeal.inertia (L ≃ₐ[K] L) ≤ χ.ker},
        (1 - C ((χ.val σ : Rˣ) : R) * X) := by
  classical
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := { to_finiteDimensional := Module.Finite.left ℚ K L }
  rw [CommGroup.finprod_one_sub_C_monoidHom_mul_X_of_inertia,
    Ideal.orderOf_mk_inertia_eq_inertiaDeg_of_isArithFrobAt W.asIdeal hσ,
    card_quotient_inertia p W.asIdeal,
    Nat.mul_div_cancel _ (Ideal.inertiaDeg_pos W.asIdeal (𝓞 K)), ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro Q hQ
  obtain ⟨hprime, hover⟩ := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).mp hQ
  let : Q.IsPrime := hprime
  let : Q.LiesOver p.asIdeal := hover
  rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal Q W.asIdeal (L ≃ₐ[K] L)]

end TauCeti
