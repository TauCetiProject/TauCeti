/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.FrobeniusRiesz.Host.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Subfield

/-!
# Cyclotomic coordinates on the Galois group of a dyadic host

The Galois group of the host is the group of cyclotomic residue units modulo the
subgroup fixing the host. This identifies the arithmetic Frobenii used in restricted
prime sums with residue classes at all primes away from the ambient level.

The host coordinates are those of Levent Alpöge's `UpperTheory.Top.KerChi` in the
[published formalization][source].

[source]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open IntermediateField
open scoped NumberField

namespace TauCeti.FrobeniusRiesz

variable {N n : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] {M : IntermediateField ℚ L} {Q : Finset ℕ}
  (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : Q, (p : ℕ) ∣ N)

/-- The Artin map in the ambient cyclotomic residue coordinates has kernel exactly the
subgroup defining the host. -/
@[simp] theorem ker_cyclotomicArtin_dyadicHost :
    ((dyadicHost M Q h₂ hQ).cyclotomicArtin N).ker = dyadicHostSubgroup M Q h₂ hQ := by
  rw [ker_cyclotomicArtin, fixingSubgroup_dyadicHost]
  ext a
  simp

/-- The Artin map induces an isomorphism from the quotient of residue units by the dyadic
host subgroup onto the Galois group of the host over `ℚ`. -/
noncomputable def quotientDyadicHostSubgroupEquivGal :
    (ZMod N)ˣ ⧸ dyadicHostSubgroup M Q h₂ hQ ≃* Gal(dyadicHost M Q h₂ hQ/ℚ) :=
  QuotientGroup.liftEquiv _ (dyadicHost M Q h₂ hQ).cyclotomicArtin_surjective
    (ker_cyclotomicArtin_dyadicHost h₂ hQ).symm

/-- The quotient equivalence sends a residue class to its Artin image. -/
@[simp] theorem quotientDyadicHostSubgroupEquivGal_mk (a : (ZMod N)ˣ) :
    quotientDyadicHostSubgroupEquivGal (M := M) h₂ hQ (QuotientGroup.mk a) =
      (dyadicHost M Q h₂ hQ).cyclotomicArtin N a :=
  QuotientGroup.liftEquiv_mk ..

/-- For a rational prime coprime to the level, the residue class of the prime gives arithmetic
Frobenius at each prime of the host lying over it. -/
theorem isArithFrobAt_quotientDyadicHostSubgroupEquivGal {p : ℕ}
    (hp : p.Coprime N) (P : Ideal (𝓞 (dyadicHost M Q h₂ hQ))) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] :
    IsArithFrobAt ℤ (quotientDyadicHostSubgroupEquivGal (M := M) h₂ hQ
      (QuotientGroup.mk (ZMod.unitOfCoprime p hp))) P := by
  rw [quotientDyadicHostSubgroupEquivGal_mk]
  have hN : 2 ∣ N := (dvd_pow_self 2 (by omega : n + 2 ≠ 0)).trans h₂
  have hp₀ : p ≠ 0 := by
    rintro rfl
    have h := (Nat.coprime_zero_left _).mp hp
    simp [h] at hN
  have hprime : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime := by
    rw [P.over_def (Ideal.span {(p : ℤ)})]
    exact Ideal.IsPrime.under ℤ P
  have : Fact p.Prime := ⟨by
    simpa using Int.prime_iff_natAbs_prime.mp
      ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp₀)).mp hprime)⟩
  exact (dyadicHost M Q h₂ hQ).isArithFrobAt_cyclotomicArtin hp P

end TauCeti.FrobeniusRiesz
