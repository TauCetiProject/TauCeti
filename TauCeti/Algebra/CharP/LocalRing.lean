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
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.Jacobson.Basic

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
* `IsLocalRing.isUnit_natCast_of_coprime_of_not_isUnit`: if `p` is not a unit of `R`, every
  natural number coprime to `p` is.
* `IsLocalRing.natCast_ne_zero_of_not_isUnit`: if moreover `p ≠ 0` in an `R`-algebra without
  zero divisors, every nonzero natural number is nonzero there.
* `IsLocalRing.exists_intCast_div_natCast_eq_algebraMap`: if `p` is not a unit of `R`, an integer
  divided by a natural number coprime to `p` lies in the image of `R` in every `R`-algebra that
  is a division ring.
* `IsLocalRing.natCast_ne_zero_of_residueField_natCast_ne_zero`: a natural number that is nonzero in
  the residue field of `R` is nonzero in every nontrivial `R`-algebra.
* `IsLocalRing.natCast_dvd_natCast_iff_ordProj_dvd`: in a local ring `R` of characteristic `0`
  and residue characteristic `p`, a nonzero natural number `N` divides `n` in `R` exactly when the
  `p`-part of `N` divides `n` in `ℕ`.
* `IsLocalRing.natCast_ringChar_mem_maximalIdeal`: the residue characteristic lies in the
  maximal ideal.
* `IsLocalRing.charP_residueField_iff`: for a prime `p`, the residue field has characteristic `p`
  exactly when `p` lies in the maximal ideal.
* `IsLocalRing.charP_residueField_of_charP`,
  `IsLocalRing.ringChar_residueField_of_prime_ringChar`: a local ring of prime characteristic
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

/-- If a natural number `p` is not a unit of a commutative local ring `R`, every natural number
coprime to `p` is a unit: `p` lies in the maximal ideal, which is the Jacobson radical of `R`. -/
theorem isUnit_natCast_of_coprime_of_not_isUnit {R : Type*} [CommRing R] [IsLocalRing R]
    {p n : ℕ} (hp : ¬IsUnit (p : R)) (hn : p.Coprime n) : IsUnit (n : R) :=
  TauCeti.Ring.isUnit_natCast_of_coprime_of_mem_jacobson
    (by rw [ringJacobson_eq_maximalIdeal]; exact (mem_maximalIdeal _).2 hp) hn

/-- If a natural number `p` is not a unit of a commutative local ring `R` but is nonzero in an
`R`-algebra `A` without zero divisors, then every nonzero natural number is nonzero in `A`: the
residue characteristic `q` divides `p`, so it is nonzero in `A`, and the prime-to-`q` part is a unit
of `R`. -/
theorem natCast_ne_zero_of_not_isUnit {R A : Type*} [CommRing R] [IsLocalRing R] [Semiring A]
    [NoZeroDivisors A] [Algebra R A] {p : ℕ} (h : ¬IsUnit (p : R)) (hpA : (p : A) ≠ 0) {n : ℕ}
    (hn : n ≠ 0) : (n : A) ≠ 0 := by
  have : Nontrivial A := ⟨⟨p, 0, hpA⟩⟩
  rw [isUnit_natCast_iff_not_dvd, not_not] at h
  obtain ⟨c, rfl⟩ := h
  have hq : (ringChar (ResidueField R) : A) ≠ 0 := fun hq ↦ hpA (by rw [Nat.cast_mul, hq, zero_mul])
  obtain ⟨k, o, ho, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn _
    (CharP.ringChar_ne_one (R := ResidueField R))
  have hu := (isUnit_natCast_iff_not_dvd.2 ho).map (algebraMap R A)
  rw [map_natCast] at hu
  push_cast
  exact mul_ne_zero (pow_ne_zero _ hq) hu.ne_zero

/-- If a natural number `p` is not a unit of a commutative local ring `R`, then in an `R`-algebra
`K` that is a division ring, an integer divided by a natural number coprime to `p` is the image of
an element of `R`. -/
theorem exists_intCast_div_natCast_eq_algebraMap {R K : Type*} [CommRing R] [IsLocalRing R]
    [DivisionRing K] [Algebra R K] {p : ℕ} (hp : ¬IsUnit (p : R)) (N : ℤ) {D : ℕ}
    (hD : p.Coprime D) : ∃ c : R, (N : K) / D = algebraMap R K c := by
  obtain ⟨u, hu⟩ := isUnit_natCast_of_coprime_of_not_isUnit hp hD
  refine ⟨N * ↑u⁻¹, ?_⟩
  have h : (D : K) * algebraMap R K ↑u⁻¹ = 1 := by
    rw [← map_natCast (algebraMap R K), ← hu, ← map_mul, Units.mul_inv, map_one]
  rw [map_mul, map_intCast, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h]

/-- A natural number that is nonzero in the residue field of a local ring `R` is a unit of `R`, so
it is nonzero in every nontrivial `R`-algebra. For `R` the valuation ring of a field, this applies
to the field and its extensions. -/
theorem natCast_ne_zero_of_residueField_natCast_ne_zero {R A : Type*} [CommRing R]
    [IsLocalRing R] [Semiring A] [Nontrivial A] [Algebra R A] {n : ℕ}
    (hn : (n : ResidueField R) ≠ 0) : (n : A) ≠ 0 :=
  IsUnit.natCast_ne_zero_of_algebra (K := R)
    ((residue_ne_zero_iff_isUnit _).1 (by rwa [map_natCast]))

/-- In a local ring `R` of characteristic `0` whose residue field has characteristic `p`, a
nonzero natural number `N` divides `n` in `R` exactly when the `p`-part of `N` divides `n` in
`ℕ`. -/
theorem natCast_dvd_natCast_iff_ordProj_dvd {R : Type*} [CommRing R] [IsLocalRing R]
    [CharZero R] (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] {N n : ℕ} (hN : N ≠ 0) :
    (N : R) ∣ (n : R) ↔ ordProj[p] N ∣ n := by
  have hp : p.Prime := Fact.out
  have hunit (m : ℕ) : IsUnit (m : R) ↔ ¬ p ∣ m := by
    rw [isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField R) p]
  have hassoc {m : ℕ} (hm : m ≠ 0) : Associated ((ordProj[p] m : ℕ) : R) (m : R) := by
    obtain ⟨u, hu⟩ := (hunit (ordCompl[p] m)).2 (Nat.not_dvd_ordCompl hp hm)
    exact ⟨u, by rw [hu, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]⟩
  rw [← (hassoc hN).dvd_iff_dvd_left]
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.cast_dvd_cast h⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  rw [← (hassoc hn).dvd_iff_dvd_right] at h
  by_contra hdvd
  rw [hp.pow_dvd_iff_le_factorization hn, not_le] at hdvd
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hdvd
  obtain ⟨c, hc⟩ := h
  -- Here `p ^ b = p ^ b * (p ^ (k + 1) * c)` for `b` the multiplicity of `p` in `n`, and
  -- `1 - p ^ (k + 1) * c` is a unit, so `p ^ b = 0` in `R`.
  have hmem : (p : R) ^ (k + 1) * c ∈ nonunits R := fun h ↦
    (hunit p).1 (isUnit_pow_succ_iff.1 (isUnit_of_mul_isUnit_left h)) dvd_rfl
  refine Nat.cast_ne_zero.2 (pow_ne_zero (n.factorization p) hp.ne_zero)
    ((isUnit_one_sub_self_of_mem_nonunits _ hmem).mul_left_eq_zero.1 ?_)
  rw [hk] at hc
  push_cast at hc ⊢
  linear_combination hc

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

/-- The residue field of a local ring of prime characteristic `p` has characteristic `p`. -/
instance charP_residueField_of_charP {R : Type*} [CommRing R] [IsLocalRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] : CharP (ResidueField R) p :=
  (charP_residueField_iff Fact.out).2 (by simp)

/-- A local ring of prime characteristic has a residue field of the same characteristic. -/
theorem ringChar_residueField_of_prime_ringChar {R : Type*} [CommRing R]
    [IsLocalRing R] (h : (ringChar R).Prime) :
    ringChar (IsLocalRing.ResidueField R) = ringChar R :=
  have : Fact (ringChar R).Prime := ⟨h⟩
  ringChar.eq _ _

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
