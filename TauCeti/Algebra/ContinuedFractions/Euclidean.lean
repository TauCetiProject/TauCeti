/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Algebra.ContinuedFractions.Translations
public import Mathlib.Data.Rat.Floor

/-!
# Euclidean regular continued fraction of a rational quotient

This file relates the Euclidean algorithm partial quotient list `TauCeti.euclidQuotients n r` of
`(n : ℚ) / r` to Mathlib's `GenContFract.of ((n : ℚ) / r)`.

## Main definitions

* `TauCeti.euclidQuotients`: the finite list of regular continued fraction partial quotients
  `[a₀, a₁, …, aₖ]` of `n / r`, computed by the Euclidean algorithm.

## Main statements

* `TauCeti.euclidQuotients_tail_eq_nil_of_eq_zero_or_mod_eq_zero`: when `r = 0` or `n % r = 0`,
  `(euclidQuotients n r).tail = []`.
* `GenContFract.of_h_eq_headD_euclidQuotients`: the head term of `GenContFract.of ((n : ℚ) / r)`
  equals `(TauCeti.euclidQuotients n r).headD 0`.
* `GenContFract.of_partDens_get?_zero`: for `Int.fract v ≠ 0`, the partial denominator `0` of
  `GenContFract.of v` is `⌊(Int.fract v)⁻¹⌋`.
* `GenContFract.of_partDens_get?_succ`: shifting the index of `(of v).partDens.get?` by one
  corresponds to replacing `v` with `(Int.fract v)⁻¹`.
* `GenContFract.of_partDens_get?_eq_none_of_eq_zero_or_mod_eq_zero`: when `r = 0` or `n % r = 0`,
  all partial denominators of `GenContFract.of ((n : ℚ) / r)` are `none`.
* `GenContFract.of_partDens_get?_eq_tail_euclidQuotients`: the partial denominators of
  `GenContFract.of ((n : ℚ) / r)` agree with `(TauCeti.euclidQuotients n r).tail`.
-/

public section

namespace TauCeti

/-- The finite list of regular continued fraction partial quotients `[a₀, a₁, …, aₖ]` of
`n / r`, computed by the Euclidean algorithm. -/
def euclidQuotients (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => (n / (r + 1)) :: euclidQuotients (r + 1) (n % (r + 1))
termination_by r => r
decreasing_by
  exact Nat.mod_lt n (Nat.succ_pos r)

/-- At `r = 0`, `euclidQuotients n 0` is empty. -/
@[simp]
theorem euclidQuotients_zero (n : ℕ) : euclidQuotients n 0 = [] := by
  rw [euclidQuotients]

/-- Recursive step of `euclidQuotients` for positive `r`. -/
theorem euclidQuotients_of_pos {n r : ℕ} (hr : 0 < r) :
    euclidQuotients n r = (n / r) :: euclidQuotients r (n % r) := by
  rcases r with _ | r
  · exact (Nat.not_lt_zero 0 hr).elim
  · rw [euclidQuotients]

/-- When `r = 0` or `n % r = 0`, `(euclidQuotients n r).tail = []`. -/
theorem euclidQuotients_tail_eq_nil_of_eq_zero_or_mod_eq_zero {n r : ℕ}
    (h : r = 0 ∨ n % r = 0) :
    (euclidQuotients n r).tail = [] := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hm0 : n % r = 0 := h.resolve_left hr.ne'
    rw [euclidQuotients_of_pos hr, List.tail_cons, hm0, euclidQuotients_zero]

end TauCeti

open GenContFract (of)

namespace GenContFract

/-- The head term of Mathlib's `GenContFract.of ((n : ℚ) / r)` agrees with
`(TauCeti.euclidQuotients n r).headD 0`. -/
theorem of_h_eq_headD_euclidQuotients (n r : ℕ) :
    (of ((n : ℚ) / r)).h = ((TauCeti.euclidQuotients n r).headD 0 : ℤ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · simp [Rat.floor_natCast_div_natCast, TauCeti.euclidQuotients_of_pos hr]

/-- For `Int.fract v ≠ 0`, the partial denominator `0` of `GenContFract.of v` is
`⌊(Int.fract v)⁻¹⌋`. -/
theorem of_partDens_get?_zero {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K] {v : K}
    (h : Int.fract v ≠ 0) : (of v).partDens.get? 0 = some (⌊(Int.fract v)⁻¹⌋ : K) := by
  have hs := of_s_head h
  rw [Stream'.Seq.head] at hs
  exact partDen_eq_s_b hs

/-- Shifting the index of `(of v).partDens.get?` by one replaces `v` with `(Int.fract v)⁻¹`. -/
theorem of_partDens_get?_succ {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K]
    (v : K) (k : ℕ) :
    (of v).partDens.get? (k + 1) = (of (Int.fract v)⁻¹).partDens.get? k := by
  simp [partDens, Stream'.Seq.map_get?, of_s_succ]

/-- When `r = 0` or `n % r = 0`, `GenContFract.of ((n : ℚ) / r)` has no partial denominators. -/
theorem of_partDens_get?_eq_none_of_eq_zero_or_mod_eq_zero {n r : ℕ}
    (h : r = 0 ∨ n % r = 0) (k : ℕ) :
    (of ((n : ℚ) / r)).partDens.get? k = none := by
  have hs : (of ((n : ℚ) / r)).s = Stream'.Seq.nil := by
    by_cases hr0 : r = 0
    · subst hr0
      simpa using of_s_of_int ℚ 0
    · have hm0 : n % r = 0 := h.resolve_left hr0
      have hfr : Int.fract ((n : ℚ) / r) = 0 := by
        rw [Int.fract_div_natCast_eq_div_natCast_mod, hm0]
        simp
      have hrat : (n : ℚ) / r = (((n / r : ℕ) : ℤ) : ℚ) := by
        have := eq_of_sub_eq_zero hfr
        rwa [Rat.floor_natCast_div_natCast] at this
      rw [hrat]
      exact of_s_of_int ℚ _
  exact partDen_none_iff_s_none.mpr (by simp [hs])

/-- The partial denominators of Mathlib's `GenContFract.of ((n : ℚ) / r)` are the tail of
`TauCeti.euclidQuotients n r`. -/
theorem of_partDens_get?_eq_tail_euclidQuotients (n r k : ℕ) :
    (of ((n : ℚ) / r)).partDens.get? k =
      ((TauCeti.euclidQuotients n r).tail[k]?.map (Nat.cast : ℕ → ℚ)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [of_partDens_get?_eq_none_of_eq_zero_or_mod_eq_zero (Or.inl rfl) k,
      TauCeti.euclidQuotients_tail_eq_nil_of_eq_zero_or_mod_eq_zero (n := n) (Or.inl rfl)]
    simp
  · have hr : 0 < r := Nat.pos_of_ne_zero hr0
    rcases eq_or_ne (n % r) 0 with hm0 | hm0
    · rw [of_partDens_get?_eq_none_of_eq_zero_or_mod_eq_zero (Or.inr hm0) k,
        TauCeti.euclidQuotients_tail_eq_nil_of_eq_zero_or_mod_eq_zero (Or.inr hm0)]
      simp
    · have hm_pos : 0 < n % r := Nat.pos_of_ne_zero hm0
      have hinv : (Int.fract ((n : ℚ) / r))⁻¹ = (r : ℚ) / (n % r : ℕ) := by
        rw [Int.fract_div_natCast_eq_div_natCast_mod, inv_div]
      cases k with
      | zero =>
        have hfr : Int.fract ((n : ℚ) / r) ≠ 0 := by
          rw [Int.fract_div_natCast_eq_div_natCast_mod]
          exact div_ne_zero (by exact_mod_cast hm0) (by exact_mod_cast hr0)
        rw [of_partDens_get?_zero hfr]
        simp [hinv, Rat.floor_natCast_div_natCast, TauCeti.euclidQuotients_of_pos hr,
          TauCeti.euclidQuotients_of_pos hm_pos]
        norm_cast
      | succ k =>
        rw [of_partDens_get?_succ, hinv, of_partDens_get?_eq_tail_euclidQuotients r (n % r) k,
          TauCeti.euclidQuotients_of_pos hr, TauCeti.euclidQuotients_of_pos hm_pos]
        simp
termination_by k

end GenContFract
