/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NearPairCouplings
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SparsePlaces

/-!
# Near pairs of sparse cyclotomic places

At a nonsplit prime, a short signed prime-power step that starts and ends among the large-weight
places is a near pair. Sparsity makes the resulting directed edges a matching. When the places
lie over the base class `-1`, the ramified prime has no near pairs. Thus the inert near pairs
supply the unique short couplings used in the valuation estimate for theta derivatives.

The conventions follow `New.Data.IsNearPair` and `New.Data.isCouplingFamily_of_isNearPair` in
`New/Derivatives/Sharpness/{NearPairs,Cases}.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

namespace TauCeti.OneSidedBound.Parameters

/-- A prime that does not split is a unit modulo the base level: every prime dividing the
base level has Legendre symbol `1`. -/
theorem isUnit_natCast_of_legendreSym_ne_one (P : Parameters) {p : ℕ} (hp : p.Prime)
    (hχ : legendreSym P.d p ≠ 1) : IsUnit (p : ZMod P.q₀) := by
  apply (ZMod.isUnit_iff_coprime p P.q₀).mpr (hp.coprime_iff_not_dvd.mpr fun h ↦ ?_)
  exact hχ (P.legendreSym_eq_one_of_dvd_q₁ (s := 0) (h.trans (P.q₀_dvd_q₁ 0)))

/-- A sparse set cannot contain two distinct short positive translates of one of its places
by the label of `-p`, provided `p` is a unit at the base and is in the sparsity range. -/
theorem IsSparse.notMem_placeOfInt_neg_pow_mul {P : Parameters} {s L p : ℕ}
    {S : Set (ZMod (P.q₁ s))ˣ} (hS : P.IsSparse s L S) (hp : p.Prime) (hpL : p ≤ L)
    (hu : IsUnit (p : ZMod P.q₀)) {v : (ZMod (P.q₁ s))ˣ} (hv : v ∈ S)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < l₀ s)
    (hvi : P.placeOfInt s (-(p : ℤ)) ^ i * v ∈ S) :
    P.placeOfInt s (-(p : ℤ)) ^ j * v ∉ S := by
  intro hvj
  have hu' : IsUnit ((-(p : ℤ) : ℤ) : ZMod P.q₀) := by simpa using hu.neg
  have signed (k : ℕ) :
      let w := P.placeOfInt s (-(p : ℤ)) ^ k * v
      (w : ZMod (P.q₁ s)) = (p : ZMod (P.q₁ s)) ^ k * v ∨
      (w : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ k * v) := by
    dsimp only
    rw [Units.val_mul, Units.val_pow_eq_pow_val, P.val_placeOfInt_of_isUnit s hu']
    simp only [Int.cast_neg, Int.cast_natCast]
    rcases Nat.even_or_odd k with hk | hk
    · exact .inl (by rw [hk.neg_pow])
    · exact .inr (by rw [hk.neg_pow, neg_mul])
  exact hij.ne (hS.eq_of_signed_pow_mul hp hpL hv hvi hvj hi (hij.trans hj)
    (hi.trans hij) hj (signed i) (signed j))

/-- For a prime `p`, a near pair is a step of positive length `e` with `2 * e < l₀ s` from
`v` to its partner `[-p^e] * v`, with both ends in `S`. At the ramified prime all positive
exponents are allowed, at inert primes only odd ones, and at split primes none. -/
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

variable {P : Parameters} {s p e j : ℕ} {S : Set (ZMod (P.q₁ s))ˣ}
  {v w : (ZMod (P.q₁ s))ˣ}

private theorem legendreSym_ne_one (h : P.IsNearPair s S p v e) : legendreSym P.d p ≠ 1 := by
  rcases (isNearPair_iff.mp h).1 with rfl | ⟨hχ, _⟩
  · have hz := (legendreSym.eq_zero_iff P.d (P.d : ℤ)).mpr (by simp)
    simp [hz]
  · simp [hχ]

private theorem val_partner (h : P.IsNearPair s S p v e) (hp : p.Prime) :
    (↑(P.placeOfInt s (-(p : ℤ) ^ e) * v) : ZMod (P.q₁ s)) =
      -((p : ZMod (P.q₁ s)) ^ e * v) := by
  have hu := (P.isUnit_natCast_of_legendreSym_ne_one hp h.legendreSym_ne_one).pow e
  rw [Units.val_mul, P.val_placeOfInt_of_isUnit s (by simpa only [Int.cast_neg, Int.cast_pow,
    Int.cast_natCast] using hu.neg)]
  simp only [Int.cast_neg, Int.cast_pow, Int.cast_natCast, neg_mul]

/-- A near pair whose endpoints have the same class at the base level occurs at an inert
prime and has odd exponent. -/
theorem inert_and_odd (h : P.IsNearPair s S p v e)
    (hclass : ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ) ^ e) * v) =
      ZMod.unitsMap (P.q₀_dvd_q₁ s) v) : legendreSym P.d p = -1 ∧ Odd e := by
  rcases (isNearPair_iff.mp h).1 with rfl | hinert
  · rw [map_mul] at hclass
    -- Cancel the common base class; a ramified step cannot have identity base label.
    have hunit := mul_right_cancel (hclass.trans (one_mul _).symm)
    have hlabel := congrArg Units.val hunit
    have hu := (P.isUnit_natCast_of_legendreSym_ne_one P.prime_d h.legendreSym_ne_one).pow e
    rw [P.val_unitsMap_placeOfInt_of_isUnit (P.q₀_dvd_q₁ s) (by
      simpa only [Int.cast_neg, Int.cast_pow, Int.cast_natCast] using hu.neg)] at hlabel
    exact False.elim (P.d_pow_ne_neg_one e (by simpa using congrArg Neg.neg hlabel))
  · exact hinert

/-- Near pairs starting at the same place of a sparse set have the same exponent. -/
theorem exponent_eq (h : P.IsNearPair s S p v e) (h' : P.IsNearPair s S p v j)
    {L : ℕ} (hS : P.IsSparse s L S) (hp : p.Prime) (hpL : p ≤ L) : e = j := by
  obtain ⟨_, he, he₂, hv, hev⟩ := isNearPair_iff.mp h
  obtain ⟨_, hj, hj₂, _, hjv⟩ := isNearPair_iff.mp h'
  exact hS.eq_of_signed_pow_mul hp hpL hv hev hjv he (by omega) hj (by omega)
    (.inr (h.val_partner hp)) (.inr (h'.val_partner hp))

/-- Near pairs ending at the same place of a sparse set have the same start and exponent. -/
theorem pair_eq_of_partner_eq (h : P.IsNearPair s S p v e) (h' : P.IsNearPair s S p w j)
    {L : ℕ} (hS : P.IsSparse s L S) (hp : p.Prime) (hpL : p ≤ L)
    (heq : P.placeOfInt s (-(p : ℤ) ^ e) * v = P.placeOfInt s (-(p : ℤ) ^ j) * w) :
    (v, e) = (w, j) := by
  obtain ⟨_, he, he₂, hv, hv'⟩ := isNearPair_iff.mp h
  obtain ⟨_, hj, hj₂, hw, _⟩ := isNearPair_iff.mp h'
  exact hS.eq_of_neg_pow_mul_eq hp hpL hv hw hv' he (by omega) hj (by omega)
    (h.val_partner hp) ((congrArg Units.val heq).trans (h'.val_partner hp))

/-- The end of a near pair in a sparse set is not the start of another near pair. -/
theorem partner_ne_start (h : P.IsNearPair s S p v e) (h' : P.IsNearPair s S p w j)
    {L : ℕ} (hS : P.IsSparse s L S) (hp : p.Prime) (hpL : p ≤ L) :
    P.placeOfInt s (-(p : ℤ) ^ e) * v ≠ w := by
  intro heq
  subst w
  obtain ⟨_, he, he₂, hv, hv'⟩ := isNearPair_iff.mp h
  obtain ⟨_, hj, hj₂, _, hw'⟩ := isNearPair_iff.mp h'
  exact hS.not_neg_pow_mul_eq_of_neg_pow_mul_eq hp hpL hv hv' hw' he hj (by omega)
    (h.val_partner hp) (h'.val_partner hp)

end IsNearPair

/-- At a prime in the sparsity range, the near pairs in the base class `-1` form a family of
odd couplings, with unique least-exponent arrivals from the selected starting places. -/
theorem isCouplingFamily_of_isNearPair {P : Parameters} {s L p : ℕ}
    {A S : Set (ZMod (P.q₁ s))ˣ} (hS : P.IsSparse s L S) (hp : p.Prime) (hpL : p ≤ L)
    (hclass : ∀ u ∈ S, ZMod.unitsMap (P.q₀_dvd_q₁ s) u = -1)
    {e : A → ℕ} (he : ∀ v, P.IsNearPair s S p v.val (e v)) :
    IsCouplingFamily {j | Odd j} (fun j v ↦ P.placeOfInt s (-(p : ℤ) ^ j) * v.val) e := by
  rcases isEmpty_or_nonempty (↥A) with hA | hA
  · exact ⟨fun v ↦ isEmptyElim v, fun {v} ↦ isEmptyElim v⟩
  obtain ⟨v₀⟩ := hA
  have hu := P.isUnit_natCast_of_legendreSym_ne_one hp (he v₀).legendreSym_ne_one
  refine P.isCouplingFamily_placeOfInt_neg_pow s p e ?_ ?_ ?_ ?_
    (fun v hv _ _ hi hij hj ↦ hS.notMem_placeOfInt_neg_pow_mul hp hpL hu hv hi hij hj)
  · intro v hv
    obtain ⟨_, _, _, hstart, _⟩ := isNearPair_iff.mp (he ⟨v, hv⟩)
    exact hstart
  · intro v
    obtain ⟨_, _, _, hstart, hend⟩ := isNearPair_iff.mp (he v)
    exact ((he v).inert_and_odd ((hclass _ hend).trans (hclass _ hstart).symm)).2
  · intro v
    obtain ⟨_, _, hlen, _, _⟩ := isNearPair_iff.mp (he v)
    omega
  · intro v
    obtain ⟨_, _, _, _, hend⟩ := isNearPair_iff.mp (he v)
    exact hend

end TauCeti.OneSidedBound.Parameters
