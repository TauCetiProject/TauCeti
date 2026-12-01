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

This file relates the Euclidean algorithm partial quotient list `GenContFract.regCF n r` of
`(n : ℚ) / r` to Mathlib's `GenContFract.of ((n : ℚ) / r)`.

## Main definitions

* `GenContFract.regCF`: the finite list of regular continued fraction partial quotients
  `[a₀, a₁, …, aₖ]` of `n / r`, computed by the Euclidean algorithm.

## Main statements

* `GenContFract.of_h_eq_headD_regCF`: the head term of `GenContFract.of ((n : ℚ) / r)` equals
  `(regCF n r).headD 0`.
* `GenContFract.of_partDens_get?_succ`: shifting the index of `(of v).partDens.get?` by one
  corresponds to replacing `v` with `(Int.fract v)⁻¹`.
* `GenContFract.regCF_tail_eq_nil_of_dvd`: when `r = 0` or `n % r = 0`, `(regCF n r).tail = []`.
* `GenContFract.of_partDens_get?_eq_none_of_dvd`: when `r = 0` or `n % r = 0`, all partial
  denominators of `GenContFract.of ((n : ℚ) / r)` are `none`.
* `GenContFract.of_partDens_get?_eq_tail_regCF`: the partial denominators of
  `GenContFract.of ((n : ℚ) / r)` agree with `(regCF n r).tail`.
-/

public section

open GenContFract (of)

namespace GenContFract

/-- The finite list of regular continued fraction partial quotients `[a₀, a₁, …, aₖ]` of
`n / r`, computed by the Euclidean algorithm. -/
def regCF (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => (n / (r + 1)) :: regCF (r + 1) (n % (r + 1))
termination_by r => r
decreasing_by
  exact Nat.mod_lt n (Nat.succ_pos r)

/-- At `r = 0`, `regCF n 0` is empty. -/
@[simp]
theorem regCF_zero (n : ℕ) : regCF n 0 = [] := by
  rw [regCF]

/-- Recursive step of `regCF` for positive `r`. -/
theorem regCF_of_pos {n r : ℕ} (hr : 0 < r) :
    regCF n r = (n / r) :: regCF r (n % r) := by
  rcases r with _ | r
  · exact (Nat.not_lt_zero 0 hr).elim
  · rw [regCF]

/-- The head term of Mathlib's `GenContFract.of ((n : ℚ) / r)` agrees with
`(regCF n r).headD 0`. -/
theorem of_h_eq_headD_regCF (n r : ℕ) :
    (of ((n : ℚ) / r)).h = ((regCF n r).headD 0 : ℤ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · simp [Rat.floor_natCast_div_natCast, regCF_of_pos hr]

/-- Shifting the index of `(of v).partDens.get?` by one replaces `v` with `(Int.fract v)⁻¹`. -/
theorem of_partDens_get?_succ {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K]
    (v : K) (k : ℕ) :
    (of v).partDens.get? (k + 1) = (of (Int.fract v)⁻¹).partDens.get? k := by
  simp [partDens, Stream'.Seq.map_get?, of_s_succ]

/-- When `r = 0` or `r ∣ n`, `(regCF n r).tail = []`. -/
theorem regCF_tail_eq_nil_of_dvd {n r : ℕ} (h : r = 0 ∨ n % r = 0) :
    (regCF n r).tail = [] := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hm0 : n % r = 0 := h.resolve_left hr.ne'
    rw [regCF_of_pos hr, List.tail_cons, hm0, regCF_zero]

/-- When `r = 0` or `r ∣ n`, `GenContFract.of ((n : ℚ) / r)` has no partial denominators. -/
theorem of_partDens_get?_eq_none_of_dvd {n r : ℕ} (h : r = 0 ∨ n % r = 0) (k : ℕ) :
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
`regCF n r`. -/
theorem of_partDens_get?_eq_tail_regCF (n r k : ℕ) :
    (of ((n : ℚ) / r)).partDens.get? k =
      ((regCF n r).tail[k]?.map (Nat.cast : ℕ → ℚ)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [of_partDens_get?_eq_none_of_dvd (Or.inl rfl) k,
      regCF_tail_eq_nil_of_dvd (n := n) (Or.inl rfl)]
    simp
  · have hr : 0 < r := Nat.pos_of_ne_zero hr0
    rcases eq_or_ne (n % r) 0 with hm0 | hm0
    · rw [of_partDens_get?_eq_none_of_dvd (Or.inr hm0) k,
        regCF_tail_eq_nil_of_dvd (Or.inr hm0)]
      simp
    · have hm_pos : 0 < n % r := Nat.pos_of_ne_zero hm0
      have hinv : (Int.fract ((n : ℚ) / r))⁻¹ = (r : ℚ) / (n % r : ℕ) := by
        rw [Int.fract_div_natCast_eq_div_natCast_mod, inv_div]
      cases k with
      | zero =>
        have hfr : Int.fract ((n : ℚ) / r) ≠ 0 := by
          rw [Int.fract_div_natCast_eq_div_natCast_mod]
          exact div_ne_zero (by exact_mod_cast hm0) (by exact_mod_cast hr0)
        have hs : (of ((n : ℚ) / r)).s.get? 0 =
            some ⟨1, ⌊(Int.fract ((n : ℚ) / r))⁻¹⌋⟩ := of_s_head hfr
        rw [partDen_eq_s_b hs, hinv, Rat.floor_natCast_div_natCast,
          ← Int.natCast_ediv, regCF_of_pos hr, List.tail_cons, regCF_of_pos hm_pos]
        simp only [List.getElem?_cons_zero, Option.map_some, Int.cast_natCast]
      | succ k =>
        rw [of_partDens_get?_succ, hinv, of_partDens_get?_eq_tail_regCF r (n % r) k,
          regCF_of_pos hr, regCF_of_pos hm_pos]
        simp
termination_by k

end GenContFract
