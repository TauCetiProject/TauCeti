/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Invertible integers and the residue characteristic of a local ring

A natural number is invertible in a commutative local ring exactly when the characteristic of the
residue field does not divide it, since an element of a local ring is a unit exactly when its
residue is nonzero. A local ring of prime characteristic has a residue field of the same
characteristic, since the residue characteristic divides it and is not `1`. This applies in
particular to a local domain of positive characteristic. When the residue field has exponential
characteristic `p`, elements with equal `p^k`-th powers have equal residues modulo the maximal
ideal because iterated Frobenius on the residue field is injective.

## Main results

* `IsLocalRing.isUnit_natCast_iff_not_dvd`: `n` is a unit of a local ring `R` exactly when
  the residue characteristic of `R` does not divide `n`.
* `IsLocalRing.natCast_dvd_natCast_iff_ordProj_dvd`: in a local domain of characteristic `0` and
  residue characteristic `p`, a nonzero natural number `N` divides `n` in `R` exactly when the
  `p`-part of `N` divides `n` in `ℕ`.
* `IsLocalRing.natCast_ringChar_mem_maximalIdeal`: the residue characteristic lies in the
  maximal ideal.
* `IsLocalRing.charP_residueField_iff`: for a prime `p`, the residue field has characteristic `p`
  exactly when `p` lies in the maximal ideal.
* `IsLocalRing.ringChar_residueField_of_prime_ringChar`: a local ring of prime characteristic
  has a residue field of the same characteristic.
* `IsLocalRing.residue_eq_of_pow_eq`: in a local ring of residue exponential characteristic `p`,
  elements with equal `p^k`-th powers have equal residues.
* `IsLocalRing.residue_units_eq_of_exists_pow_eq`: in a local ring of residue exponential
  characteristic `p`, units with equal `p^k`-th powers for some `k` have equal residues.
-/

public section

namespace IsLocalRing

/-- A natural number is invertible in a commutative local ring exactly when the residue
characteristic does not divide it. -/
theorem isUnit_natCast_iff_not_dvd {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} :
    IsUnit (n : R) ↔ ¬ ringChar (IsLocalRing.ResidueField R) ∣ n := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, ne_eq, ← ringChar.spec]

/-- In a local domain `R` of characteristic `0` whose residue field has characteristic `p`, a
nonzero natural number `N` divides `n` in `R` exactly when the `p`-part of `N` divides `n` in
`ℕ`. -/
theorem natCast_dvd_natCast_iff_ordProj_dvd {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    [CharZero R] (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] {N n : ℕ} (hN : N ≠ 0) :
    (N : R) ∣ (n : R) ↔ ordProj[p] N ∣ n := by
  have hunit (m : ℕ) : IsUnit (m : R) ↔ ¬ p ∣ m := by
    rw [isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField R) p]
  constructor
  · rintro ⟨c, hc⟩
    replace hc : c * N = n := by rw [hc, mul_comm]
    obtain ⟨N', n', hcop, h1, h2⟩ := Nat.exists_coprime N n
    generalize N.gcd n = d at h1 h2
    subst h1 h2
    have hc' : c * N' = n' := by
      refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (right_ne_zero_of_mul hN) : (d : R) ≠ 0) ?_
      rw [mul_assoc]
      exact_mod_cast hc
    have hp : ¬ p ∣ N' := by
      intro hpN
      have hpn : IsUnit (n' : R) := (hunit n').2 fun h ↦
        Nat.not_coprime_of_dvd_of_dvd (Fact.out : p.Prime).one_lt hpN h hcop
      rw [← hc'] at hpn
      exact (hunit N').1 (isUnit_of_mul_isUnit_right hpn) hpN
    refine Dvd.dvd.mul_left (Nat.Coprime.dvd_of_dvd_mul_left ?_ (Nat.ordProj_dvd (N' * d) p)) n'
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hp)
  · rintro ⟨d, rfl⟩
    obtain ⟨u, hu⟩ := (hunit (ordCompl[p] N)).2 (Nat.not_dvd_ordCompl Fact.out hN)
    refine ⟨d * ↑u⁻¹, ?_⟩
    have hN' : (N : R) = (ordProj[p] N : ℕ) * u := by
      rw [hu, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
    rw [hN', Nat.cast_mul]
    linear_combination (-((ordProj[p] N : ℕ) * d : R)) * u.inv_mul

variable (R) in
/-- The residue characteristic of a commutative local ring lies in its maximal ideal. -/
theorem natCast_ringChar_mem_maximalIdeal [CommRing R] [IsLocalRing R] :
    (ringChar (IsLocalRing.ResidueField R) : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_natCast_iff_not_dvd, not_not]

/-- For a prime `p`, the residue field of a local ring has characteristic `p` exactly when `p` lies
in the maximal ideal. -/
theorem charP_residueField_iff {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ} (hp : p.Prime) :
    CharP (ResidueField R) p ↔ (p : R) ∈ maximalIdeal R := by
  rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (residue R), residue_eq_zero_iff]

/-- A local ring of prime characteristic has a residue field of the same characteristic. -/
theorem ringChar_residueField_of_prime_ringChar {R : Type*} [CommRing R]
    [IsLocalRing R] (h : (ringChar R).Prime) :
    ringChar (IsLocalRing.ResidueField R) = ringChar R :=
  ((Nat.dvd_prime h).1 (CharP.dvd_of_ringHom (IsLocalRing.residue R) _ _)).resolve_left
    CharP.ringChar_ne_one

/-- In a local ring whose residue field has exponential characteristic `p`, elements with equal
`p ^ k`-th powers have equal residues modulo the maximal ideal. -/
theorem residue_eq_of_pow_eq {R : Type*} [CommRing R] [IsLocalRing R]
    (p : ℕ) [ExpChar (IsLocalRing.ResidueField R) p] {k : ℕ} {x y : R}
    (h : x ^ p ^ k = y ^ p ^ k) :
    IsLocalRing.residue R x = IsLocalRing.residue R y := by
  refine iterateFrobenius_inj (IsLocalRing.ResidueField R) p k ?_
  simpa only [iterateFrobenius_def, ← map_pow] using congrArg (IsLocalRing.residue R) h

/-- In a local ring whose residue field has exponential characteristic `p`, units with equal
`p ^ k`-th powers for some `k` have equal residues modulo the maximal ideal. -/
theorem residue_units_eq_of_exists_pow_eq {R : Type*} [CommRing R] [IsLocalRing R]
    (p : ℕ) [ExpChar (IsLocalRing.ResidueField R) p] {u v : Rˣ}
    (h : ∃ k : ℕ, u ^ p ^ k = v ^ p ^ k) :
    IsLocalRing.residue R u = IsLocalRing.residue R v :=
  let ⟨_, hk⟩ := h
  residue_eq_of_pow_eq p (by simpa using congrArg Units.val hk)

end IsLocalRing
