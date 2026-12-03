/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt

/-!
# Sparse cyclotomic places

In cyclotomic unit coordinates a set of places is sparse if, starting at one of its places,
at most one short positive exponent of a given small prime, with either sign, reaches a place
of the set after reduction modulo the part of the level coprime to that prime. The places need
not be distinct. Short, negative-sign transitions at the full level have a unique start and
exponent at any given endpoint and cannot be composed in the short range. At the ramified
prime there are no such transitions between places of the same class modulo the base level.

The sparsity condition and its application to near pairs follow `New.Parameters.IsSparse`
and `New.Data.IsNearPair` in `New/Reduction/Data/AdmissibleData.lean` and
`New/Derivatives/Sharpness/NearPairs.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), commit `72fead1`. The short-return and
ramified-exclusion results adapt `New.Data.notMem_bPlaces_of_two_partners` and
`New.Data.ne_d_of_placeClass_eq`; the matching results correspond to
`New.Data.IsNearPair.exponent_unique`, `New.Data.IsNearPair.eq_and_eq_of_partner_eq` and
`New.Data.IsNearPair.end_ne_start`.
-/

public section

namespace TauCeti.OneSidedBound.Parameters

/-- In a sparse set, two short signed powers of the same prime taking one place to places of
that set at the full cyclotomic level must have the same exponent. -/
theorem IsSparse.eq_of_signed_pow_mul {P : Parameters} {s L : ℕ} {S : Set (ZMod (P.q₁ s))ˣ}
    (hS : P.IsSparse s L S) {p i j : ℕ} (hp : p.Prime) (hpL : p ≤ L)
    {σ τ ρ : (ZMod (P.q₁ s))ˣ} (hσ : σ ∈ S) (hτ : τ ∈ S) (hρ : ρ ∈ S)
    (hi : 0 < i) (hi' : i < l₀ s) (hj : 0 < j) (hj' : j < l₀ s)
    (hτi : (τ : ZMod (P.q₁ s)) = (p : ZMod (P.q₁ s)) ^ i * σ ∨
      (τ : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ i * σ))
    (hρj : (ρ : ZMod (P.q₁ s)) = (p : ZMod (P.q₁ s)) ^ j * σ ∨
      (ρ : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ j * σ)) : i = j := by
  let r := ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) (ZMod (ordCompl[p] (P.q₁ s)))
  have reduce {x : (ZMod (P.q₁ s))ˣ} {k : ℕ}
      (hx : (x : ZMod (P.q₁ s)) = (p : ZMod (P.q₁ s)) ^ k * σ ∨
        (x : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ k * σ)) :
      ∃ ε : ℤˣ,
        (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) p) x : ZMod (ordCompl[p] (P.q₁ s))) =
          (ε : ℤ) * (p : ZMod (ordCompl[p] (P.q₁ s))) ^ k *
            (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) p) σ :
              ZMod (ordCompl[p] (P.q₁ s))) := by
    rcases hx with h | h
    · refine ⟨1, ?_⟩
      simpa only [r, map_mul, map_pow, map_natCast, ZMod.unitsMap_val, ZMod.castHom_apply,
        Units.val_one, Int.cast_one, one_mul] using congrArg r h
    · refine ⟨-1, ?_⟩
      simpa only [r, map_neg, map_mul, map_pow, map_natCast, ZMod.unitsMap_val,
        ZMod.castHom_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul, neg_mul, one_mul] using congrArg r h
  obtain ⟨ε, hε⟩ := reduce hτi
  obtain ⟨ε', hε'⟩ := reduce hρj
  rw [isSparse_iff] at hS
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hS hp hpL hi hij hj' σ hσ τ hτ ρ hρ ⟨ε, ε', hε, hε'⟩)
  · exact hij
  · exact False.elim (hS hp hpL hj hij hi' σ hσ ρ hρ τ hτ ⟨ε', ε, hε', hε⟩)

/-- A sparse set cannot contain two distinct short positive translates of one of its places
by the label of `-p`, provided `p` is a prime in the sparsity range and a unit at the base. -/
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

/-- A short negative prime-power transition in a sparse set cannot be followed by another
such transition if the sum of the exponents is still short. -/
theorem IsSparse.not_neg_pow_mul_eq_of_neg_pow_mul_eq {P : Parameters} {s L : ℕ}
    {S : Set (ZMod (P.q₁ s))ˣ} (hS : P.IsSparse s L S) {p i j : ℕ}
    (hp : p.Prime) (hpL : p ≤ L) {σ τ ρ : (ZMod (P.q₁ s))ˣ}
    (hσ : σ ∈ S) (hτ : τ ∈ S) (hρ : ρ ∈ S)
    (hi : 0 < i) (hj : 0 < j) (hij : i + j < l₀ s)
    (hτi : (τ : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ i * σ)) :
    (ρ : ZMod (P.q₁ s)) ≠ -((p : ZMod (P.q₁ s)) ^ j * τ) := by
  intro hρj
  have hρij : (ρ : ZMod (P.q₁ s)) = (p : ZMod (P.q₁ s)) ^ (i + j) * σ := by
    rw [hρj, hτi, mul_neg, neg_neg, pow_add]
    ac_rfl
  have := hS.eq_of_signed_pow_mul hp hpL hσ hτ hρ hi (by omega) (by omega) hij
    (.inr hτi) (.inl hρij)
  omega

/-- A negative prime-power transition into a given place of a sparse set has a unique
starting place and exponent in the short range. -/
theorem IsSparse.eq_of_neg_pow_mul_eq {P : Parameters} {s L : ℕ}
    {S : Set (ZMod (P.q₁ s))ˣ} (hS : P.IsSparse s L S) {p i j : ℕ}
    (hp : p.Prime) (hpL : p ≤ L) {σ τ ρ : (ZMod (P.q₁ s))ˣ}
    (hσ : σ ∈ S) (hτ : τ ∈ S) (hρ : ρ ∈ S)
    (hi : 0 < i) (hi' : i < l₀ s) (hj : 0 < j) (hj' : j < l₀ s)
    (hσi : (ρ : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ i * σ))
    (hτj : (ρ : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ j * τ)) :
    (σ, i) = (τ, j) := by
  have hu : IsUnit (p : ZMod (P.q₁ s)) := by
    apply (isUnit_pow_iff hi.ne').mp
    apply isUnit_of_mul_isUnit_left (y := (σ : ZMod (P.q₁ s)))
    simpa only [hσi, neg_neg] using ρ.isUnit.neg
  have aux {a b c : (ZMod (P.q₁ s))ˣ} {k l : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hk : 0 < k) (hkl : k < l) (hl : l < l₀ s)
      (hak : (c : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ k * a))
      (hbl : (c : ZMod (P.q₁ s)) = -((p : ZMod (P.q₁ s)) ^ l * b)) : False := by
    have h : (a : ZMod (P.q₁ s)) = (p : ZMod (P.q₁ s)) ^ (l - k) * b := by
      apply (hu.pow k).mul_left_cancel
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkl.le]
      exact neg_injective (hak.symm.trans hbl)
    have := hS.eq_of_signed_pow_mul hp hpL hb ha hc (by omega) (by omega) (by omega) hl
      (.inl h) (.inr hbl)
    omega
  have hij : i = j := le_antisymm
    (le_of_not_gt fun h ↦ aux hτ hσ hρ hj h hi' hτj hσi)
    (le_of_not_gt fun h ↦ aux hσ hτ hρ hi h hj' hσi hτj)
  subst j
  have heq := (hu.pow i).mul_left_cancel (neg_injective (hσi.symm.trans hτj))
  exact congrArg (·, i) (Units.ext heq)

/-- Multiplication by minus a power of the ramified prime cannot carry a place to another
place with the same base class modulo `q₀`. -/
theorem neg_ramified_pow_mul_ne_of_unitsMap_eq (P : Parameters) {s i : ℕ}
    {σ τ : (ZMod (P.q₁ s))ˣ}
    (hclass : ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = ZMod.unitsMap (P.q₀_dvd_q₁ s) σ) :
    (τ : ZMod (P.q₁ s)) ≠ -((P.d : ZMod (P.q₁ s)) ^ i * σ) := by
  intro h
  let r := ZMod.castHom (P.q₀_dvd_q₁ s) (ZMod P.q₀)
  have hc : r (τ : ZMod (P.q₁ s)) = r σ := by
    simpa only [r, ZMod.castHom_apply, ZMod.unitsMap_val] using congrArg Units.val hclass
  have hr : r (σ : ZMod (P.q₁ s)) = -((P.d : ZMod P.q₀) ^ i * r σ) := by
    simpa only [map_neg, map_mul, map_pow, map_natCast, hc] using congrArg r h
  apply P.d_pow_ne_neg_one i
  apply (σ.isUnit.map r).mul_right_cancel
  simpa only [neg_neg, neg_one_mul] using congrArg Neg.neg hr.symm

end TauCeti.OneSidedBound.Parameters
