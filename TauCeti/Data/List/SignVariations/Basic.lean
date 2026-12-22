/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Data.List.SignVariations

/-! # Leading signs and variations of lists

The first nonzero sign determines the change in sign variations when a nonzero
entry is prepended to a list. Dually, the last nonzero sign `List.lastSign` and
the first nonzero sign of a second list decide whether concatenation creates one
extra variation at the junction (`List.signVariations_append`). Consequences are
invariance under reversal and splitting the count at any nonzero entry. Finally,
scaling every entry by a nonzero element of an ordered ring, or a list of signs by a nonzero
sign, preserves the count, and a list whose nonzero entries all have the same sign (for instance a
list of nonnegative or of nonpositive entries) has no sign variation. A list of
length `m` has at most `m - 1` variations (`List.signVariations_le_length_sub_one`).

The number of sign variations is even exactly when `firstSign` and `lastSign` agree
(`List.even_signVariations_iff_firstSign_eq_lastSign`).

These are the append and scaling laws for variations of sign sequences used in
the Sturm and Descartes counting arguments; see Basu–Pollack–Roy, *Algorithms
in Real Algebraic Geometry*, Chapter 2.
-/

public section

namespace List

variable {R : Type*} [Zero R] [LinearOrder R]

/-- The sign of the first nonzero entry of a list, or `0` if every entry is zero. -/
def firstSign (l : List R) : SignType :=
  ((l.filter (fun v => decide (v ≠ 0))).head?.map SignType.sign).getD 0

@[simp, grind =]
theorem firstSign_nil : firstSign ([] : List R) = 0 := (rfl)

@[simp, grind =]
theorem firstSign_zero_cons (l : List R) : firstSign (0 :: l) = firstSign l := by
  simp [firstSign]

@[simp, grind =]
theorem firstSign_cons_of_ne_zero {a : R} (l : List R) (ha : a ≠ 0) :
    firstSign (a :: l) = SignType.sign a := by
  simp [firstSign, ha]

/-- Prepending an entry `a` adds one sign variation exactly when its sign is
opposite the sign of the next surviving entry. -/
theorem signVariations_cons {a : R} (l : List R) :
    signVariations (a :: l) =
      (if SignType.sign a * firstSign l = -1 then 1 else 0) + signVariations l := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  induction l with
  | nil => simp
  | cons b l ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simpa only [signVariations_cons_zero_cons, signVariations_zero_cons,
        firstSign_zero_cons] using ih
    · rw [firstSign_cons_of_ne_zero l hb, signVariations_cons_cons_of_ne_zero l ha hb, add_comm]
      rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
        simp [sign_neg, sign_pos, ha, hb]

@[simp, grind =]
theorem firstSign_singleton (a : R) : firstSign [a] = SignType.sign a := by
  rcases eq_or_ne a 0 with rfl | ha <;> simp [*]

/-- A list has leading sign `0` exactly when all its entries vanish. -/
theorem firstSign_eq_zero_iff {l : List R} : firstSign l = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = 0 <;> simp [ha, ih]

/-- The leading sign of a concatenation is that of the first list, unless the
first list vanishes identically. -/
theorem firstSign_append (l₁ l₂ : List R) :
    firstSign (l₁ ++ l₂) = if firstSign l₁ = 0 then firstSign l₂ else firstSign l₁ := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = 0 <;> simp [ha, ih]

/-- A list of length `m` has at most `m - 1` sign variations. -/
theorem signVariations_le_length_sub_one (l : List R) : l.signVariations ≤ l.length - 1 := by
  have h := ((destutter_sublist (· ≠ ·) _).trans
    (filter_sublist (p := (· ≠ 0)) (l := l.map SignType.sign))).length_le
  rw [length_map] at h
  unfold signVariations
  omega

/-- A list whose entries all vanish has no sign variations. -/
theorem signVariations_eq_zero_of_forall_eq_zero {l : List R} (h : ∀ x ∈ l, x = 0) :
    signVariations l = 0 := by
  rw [← signVariations_filter_ne_zero, filter_eq_nil_iff.2 (by simpa), signVariations_nil]

/-- A list whose entries are all nonnegative does not lead with a negative sign. -/
theorem firstSign_ne_neg_one_of_forall_nonneg {l : List R} (h : ∀ x ∈ l, 0 ≤ x) :
    firstSign l ≠ -1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using ih fun x hx ↦ h x (mem_cons_of_mem 0 hx)
    · rw [firstSign_cons_of_ne_zero l ha, ne_eq, sign_eq_neg_one_iff, not_lt]
      exact h a mem_cons_self

/-- A list whose nonzero entries all have the same sign has no sign variation. -/
theorem signVariations_eq_zero_of_forall_sign_eq {l : List R} {s : SignType}
    (h : ∀ x ∈ l, x ≠ 0 → SignType.sign x = s) : l.signVariations = 0 := by
  rw [← signVariations_filter_ne_zero]
  have h' : ∀ x ∈ l.filter (fun x => !decide (x = 0)), x ≠ 0 ∧ SignType.sign x = s := by
    intro x hx
    obtain ⟨hx, hx0⟩ := mem_filter.1 hx
    have hx0 : x ≠ 0 := by simpa using hx0
    exact ⟨hx0, h x hx hx0⟩
  generalize l.filter (fun x => !decide (x = 0)) = l' at h'
  induction l' with
  | nil => simp
  | cons a l ih =>
    rw [signVariations_cons, ih fun x hx => h' x (mem_cons_of_mem _ hx)]
    rcases l with _ | ⟨b, l⟩
    · simp
    · obtain ⟨hb0, hb⟩ := h' b (by simp)
      rw [firstSign_cons_of_ne_zero _ hb0, hb, (h' a mem_cons_self).2]
      cases s <;> decide

/-- A list whose entries are all nonnegative has no sign variations. -/
theorem signVariations_eq_zero_of_forall_nonneg {l : List R} (h : ∀ x ∈ l, 0 ≤ x) :
    signVariations l = 0 :=
  signVariations_eq_zero_of_forall_sign_eq (s := 1) fun x hx hx0 ↦
    sign_pos ((h x hx).lt_of_ne' hx0)

/-- A list whose entries are all nonpositive has no sign variations. -/
theorem signVariations_eq_zero_of_forall_nonpos {l : List R} (h : ∀ x ∈ l, x ≤ 0) :
    signVariations l = 0 :=
  signVariations_eq_zero_of_forall_sign_eq (s := -1) fun x hx hx0 ↦
    sign_neg ((h x hx).lt_of_ne hx0)

/-- The sign of the last nonzero entry of a list, or `0` if every entry is zero. -/
def lastSign (l : List R) : SignType :=
  firstSign l.reverse

@[simp, grind =]
theorem firstSign_reverse (l : List R) : firstSign l.reverse = lastSign l := (rfl)

@[simp, grind =]
theorem lastSign_reverse (l : List R) : lastSign l.reverse = firstSign l := by
  rw [← firstSign_reverse, reverse_reverse]

@[simp, grind =]
theorem lastSign_nil : lastSign ([] : List R) = 0 := (rfl)

@[simp, grind =]
theorem lastSign_singleton (a : R) : lastSign [a] = SignType.sign a := by
  rw [← firstSign_reverse, reverse_singleton, firstSign_singleton]

/-- A list has trailing sign `0` exactly when all its entries vanish. -/
theorem lastSign_eq_zero_iff {l : List R} : lastSign l = 0 ↔ ∀ x ∈ l, x = 0 := by
  simp [← firstSign_reverse, firstSign_eq_zero_iff]

/-- The trailing sign of a concatenation is that of the second list, unless the
second list vanishes identically. -/
theorem lastSign_append (l₁ l₂ : List R) :
    lastSign (l₁ ++ l₂) = if lastSign l₂ = 0 then lastSign l₁ else lastSign l₂ := by
  simp only [← firstSign_reverse, reverse_append, firstSign_append]

/-- Appending an entry `a` makes it the trailing sign, unless `a` vanishes. -/
theorem lastSign_concat (l : List R) (a : R) :
    lastSign (l ++ [a]) = if a = 0 then lastSign l else SignType.sign a := by
  rw [lastSign_append, lastSign_singleton]
  by_cases h : a = 0 <;> simp [h]

/-- Prepending an entry determines the trailing sign only when the rest of the
list vanishes identically. -/
theorem lastSign_cons (a : R) (l : List R) :
    lastSign (a :: l) = if lastSign l = 0 then SignType.sign a else lastSign l := by
  rw [← singleton_append, lastSign_append, lastSign_singleton]

/-- A list has trailing sign `0` exactly when it has leading sign `0`. -/
theorem lastSign_eq_zero_iff_firstSign_eq_zero {l : List R} :
    lastSign l = 0 ↔ firstSign l = 0 := by
  rw [lastSign_eq_zero_iff, firstSign_eq_zero_iff]

/-- Concatenating two lists adds their sign variations, plus one exactly when the
last nonzero entry of the first list and the first nonzero entry of the second
have opposite signs. -/
theorem signVariations_append (l₁ l₂ : List R) :
    signVariations (l₁ ++ l₂) =
      signVariations l₁ + (if lastSign l₁ * firstSign l₂ = -1 then 1 else 0) +
        signVariations l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    by_cases hl : firstSign l = 0
    · simp [signVariations_cons, firstSign_append, lastSign_cons, ih, hl,
        lastSign_eq_zero_iff_firstSign_eq_zero.mpr hl,
        signVariations_eq_zero_of_forall_eq_zero (firstSign_eq_zero_iff.mp hl)]
    · simp [signVariations_cons, firstSign_append, lastSign_cons, ih, hl,
        lastSign_eq_zero_iff_firstSign_eq_zero.not.mpr hl]
      omega

/-- Appending an entry `a` adds one sign variation exactly when its sign is opposite the sign of
the last nonzero entry before it. -/
theorem signVariations_concat (l : List R) (a : R) :
    signVariations (l ++ [a]) =
      signVariations l + if lastSign l * SignType.sign a = -1 then 1 else 0 := by
  rw [signVariations_append]
  simp

/-- Reversing a list does not change its sign variations. -/
@[simp]
theorem signVariations_reverse (l : List R) :
    signVariations l.reverse = signVariations l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [signVariations_append, signVariations_cons, ih, mul_comm]
    omega

/-- A list has an even number of sign variations exactly when its first and last nonzero entries
have the same sign. A list without nonzero entries has no variations, and both signs are `0`. -/
theorem even_signVariations_iff_firstSign_eq_lastSign (l : List R) :
    Even l.signVariations ↔ l.firstSign = l.lastSign := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [signVariations_cons, lastSign_cons]
    rcases eq_or_ne a 0 with rfl | ha
    · by_cases hl : lastSign l = 0 <;> simp [hl, ih]
    rw [firstSign_cons_of_ne_zero _ ha]
    by_cases hl : lastSign l = 0
    · have h0 : firstSign l = 0 := lastSign_eq_zero_iff_firstSign_eq_zero.mp hl
      simp [hl, h0, signVariations_eq_zero_of_forall_eq_zero (firstSign_eq_zero_iff.mp h0)]
    have h0 : firstSign l ≠ 0 := lastSign_eq_zero_iff_firstSign_eq_zero.not.mp hl
    simp only [hl, ↓reduceIte]
    rw [Nat.even_add, ih]
    -- Only the three nonzero signs `sign a`, `firstSign l` and `lastSign l` matter.
    have hs : SignType.sign a ≠ 0 := sign_ne_zero.mpr ha
    generalize SignType.sign a = s at hs ⊢
    generalize firstSign l = t at h0 ⊢
    generalize lastSign l = u at hl ⊢
    cases s <;> cases t <;> cases u <;> simp_all

/-- The sign variations of a list split at any nonzero entry. -/
theorem signVariations_append_cons_of_ne_zero (l₁ l₂ : List R) {a : R} (ha : a ≠ 0) :
    signVariations (l₁ ++ a :: l₂) =
      signVariations (l₁ ++ [a]) + signVariations (a :: l₂) := by
  rw [signVariations_append, signVariations_append, firstSign_cons_of_ne_zero _ ha,
    firstSign_singleton, signVariations_singleton, add_zero]

/-- A run of zero entries at the end of a list does not change its sign variations. -/
@[simp]
theorem signVariations_append_replicate_zero (l : List R) (n : ℕ) :
    signVariations (l ++ replicate n 0) = signVariations l := by
  have h : ∀ x ∈ replicate n (0 : R), x = 0 := fun _ hx ↦ eq_of_mem_replicate hx
  rw [signVariations_append, signVariations_eq_zero_of_forall_eq_zero h,
    firstSign_eq_zero_iff.mpr h]
  simp

end List

namespace List

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Multiplying every entry on the left by a nonzero constant preserves the sign
variations. -/
theorem signVariations_map_mul_left (l : List R) {c : R} (hc : c ≠ 0) :
    signVariations (l.map (c * ·)) = signVariations l := by
  rcases hc.lt_or_gt with hc | hc
  · exact signVariations_map_of_sign_eq_neg (fun x => by rw [sign_mul, sign_neg hc, neg_one_mul]) l
  · exact signVariations_map (fun x => by rw [sign_mul, sign_pos hc, one_mul]) l

/-- Multiplying every entry of a list of signs on the left by a nonzero sign preserves the sign
variations. -/
theorem signVariations_map_signType_mul_left (l : List SignType) {s : SignType} (hs : s ≠ 0) :
    signVariations (l.map (s * ·)) = signVariations l := by
  cases s
  · exact absurd rfl hs
  · exact signVariations_map_of_sign_eq_neg (by decide) l
  · exact signVariations_map (by decide) l

end List
