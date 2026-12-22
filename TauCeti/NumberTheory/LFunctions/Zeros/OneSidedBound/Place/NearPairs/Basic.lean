/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SparsePlaces

/-!
# Near pairs of sparse cyclotomic places

At a nonsplit prime, a near pair is a short signed prime-power step between large-weight places,
with odd exponent required at inert primes. For each fixed prime in the sparsity range, the
matching results in `SparsePlaces` apply via `IsNearPair.val_partner`. Near-pair endpoints
with equal base class cannot occur at the ramified prime.

The conventions and classification adapt `New.Data.IsNearPair` and
`New.Data.IsNearPair.inert_and_odd` in `New/Derivatives/Sharpness/NearPairs.lean` of
[lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

namespace TauCeti.OneSidedBound.Parameters

/-- For a prime `p`, a near pair is a step of positive length `e` with `2 * e < l₀ s` from
`v` to its partner `[-p^e] * v`, with both ends in `S`. Subject to the length cutoff,
there is no parity restriction at the ramified prime, only odd exponents at inert primes,
and no exponents at split primes. -/
def IsNearPair (P : Parameters) (s : ℕ) (S : Set (ZMod (P.q₁ s))ˣ) (p : ℕ)
    (v : (ZMod (P.q₁ s))ˣ) (e : ℕ) : Prop :=
  (p = P.d ∨ legendreSym P.d p = -1 ∧ Odd e) ∧ 0 < e ∧ 2 * e < l₀ s ∧
    v ∈ S ∧ P.placeOfInt s (-(p : ℤ) ^ e) * v ∈ S

/-- Characterization of a near pair by its exponent and its two endpoints. -/
theorem isNearPair_iff {P : Parameters} {s p e : ℕ} {S : Set (ZMod (P.q₁ s))ˣ}
    {v : (ZMod (P.q₁ s))ˣ} : P.IsNearPair s S p v e ↔
      (p = P.d ∨ legendreSym P.d p = -1 ∧ Odd e) ∧ 0 < e ∧ 2 * e < l₀ s ∧
        v ∈ S ∧ P.placeOfInt s (-(p : ℤ) ^ e) * v ∈ S := (Iff.rfl)

namespace IsNearPair

variable {P : Parameters} {s p e : ℕ} {S : Set (ZMod (P.q₁ s))ˣ}
  {v : (ZMod (P.q₁ s))ˣ}

/-- Construct a near pair from the prime condition, length bounds and endpoint memberships. -/
theorem mk (hχ : p = P.d ∨ legendreSym P.d p = -1 ∧ Odd e) (he : 0 < e)
    (hlt : 2 * e < l₀ s) (hv : v ∈ S) (hend : P.placeOfInt s (-(p : ℤ) ^ e) * v ∈ S) :
    P.IsNearPair s S p v e :=
  isNearPair_iff.mpr ⟨hχ, he, hlt, hv, hend⟩

/-- The exponent of a near pair is positive. -/
@[grind →] theorem pos (h : P.IsNearPair s S p v e) : 0 < e := (isNearPair_iff.mp h).2.1

/-- The exponent of a near pair is less than half the shortness cutoff. -/
@[grind →] theorem two_mul_lt (h : P.IsNearPair s S p v e) : 2 * e < l₀ s :=
  (isNearPair_iff.mp h).2.2.1

/-- The starting place of a near pair belongs to the set. -/
@[grind →] theorem start_mem (h : P.IsNearPair s S p v e) : v ∈ S :=
  (isNearPair_iff.mp h).2.2.2.1

/-- The partner of a near pair belongs to the set. -/
@[grind →] theorem partner_mem (h : P.IsNearPair s S p v e) :
    P.placeOfInt s (-(p : ℤ) ^ e) * v ∈ S := (isNearPair_iff.mp h).2.2.2.2

/-- The prime argument of a near pair has Legendre symbol different from `1`. -/
theorem legendreSym_ne_one (h : P.IsNearPair s S p v e) : legendreSym P.d p ≠ 1 := by
  rcases (isNearPair_iff.mp h).1 with rfl | ⟨hχ, _⟩
  · have hz := (legendreSym.eq_zero_iff P.d (P.d : ℤ)).mpr (by simp)
    simp [hz]
  · simp [hχ]

/-- At a prime, the partner label of a near pair acts by the negative prime power in the
full residue ring. -/
theorem val_partner (h : P.IsNearPair s S p v e) (hp : p.Prime) :
    (↑(P.placeOfInt s (-(p : ℤ) ^ e) * v) : ZMod (P.q₁ s)) =
      -((p : ZMod (P.q₁ s)) ^ e * v) := by
  have hu := (P.isUnit_natCast_of_legendreSym_ne_one hp h.legendreSym_ne_one).pow e
  rw [Units.val_mul, P.val_placeOfInt_of_isUnit s (by simpa only [Int.cast_neg, Int.cast_pow,
    Int.cast_natCast] using hu.neg)]
  simp only [Int.cast_neg, Int.cast_pow, Int.cast_natCast, neg_mul]

/-- A near pair with equal base classes has Legendre symbol `-1` and odd exponent
(in particular, if `p` is prime it is inert). -/
theorem legendreSym_eq_neg_one_and_odd (h : P.IsNearPair s S p v e)
    (hclass : ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ) ^ e) * v) =
      ZMod.unitsMap (P.q₀_dvd_q₁ s) v) : legendreSym P.d p = -1 ∧ Odd e := by
  rcases (isNearPair_iff.mp h).1 with rfl | hinert
  · exact False.elim (P.neg_ramified_pow_mul_ne_of_unitsMap_eq hclass (h.val_partner P.prime_d))
  · exact hinert

end IsNearPair

end TauCeti.OneSidedBound.Parameters
