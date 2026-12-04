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

/-!
# Local Euler factors of finite abelian extensions

At a prime `p` of the base number field, choose a prime `W` above `p` and an arithmetic
Frobenius `σ` at `W`. For each character `χ` trivial on the inertia subgroup of `W`, take the
linear Euler polynomial `1 - C (χ σ) * X`. Their product equals the product of the Dedekind
zeta Euler polynomials over the primes above `p`.

The proof adapts Axiom Math's `localEulerPolynomial` in *DedekindZetaZeroFree* to the native
Frobenius relation and proves the comparison as a polynomial identity.
-/

public section

open scoped NumberField IsMulCommutative
open Polynomial

namespace IsDedekindDomain.HeightOneSpectrum

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- At every prime of an abelian extension of number fields, the product of the Dedekind zeta
Euler polynomials equals the product of the linear Artin Euler polynomials over characters
trivial on the inertia subgroup of a chosen prime above it. The characters are evaluated at
any arithmetic Frobenius at that prime. -/
theorem prod_primesOverFinset_one_sub_X_pow_eq_finprod_inertia_le_ker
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
  rw [Subgroup.finprod_le_ker_one_sub_C_monoidHom_mul_X,
    Ideal.orderOf_mk_inertia_eq_inertiaDeg_of_isArithFrobAt W.asIdeal hσ,
    W.asIdeal.card_quotient_inertia_eq_ncard_primesOver_mul_inertiaDeg p.asIdeal (L ≃ₐ[K] L),
    ← IsDedekindDomain.coe_primesOverFinset p.ne_bot (𝓞 L), Set.ncard_coe_finset,
    Nat.mul_div_cancel _ (Ideal.inertiaDeg_pos W.asIdeal (𝓞 K)), ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro Q hQ
  obtain ⟨hprime, hover⟩ := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).mp hQ
  let : Q.IsPrime := hprime
  let : Q.LiesOver p.asIdeal := hover
  rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal Q W.asIdeal (L ≃ₐ[K] L)]

end IsDedekindDomain.HeightOneSpectrum
