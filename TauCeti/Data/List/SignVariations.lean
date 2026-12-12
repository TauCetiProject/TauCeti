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
invariance under reversal and splitting the count at any nonzero entry. A sublist has at most as
many variations (`List.Sublist.signVariations_le`), so replacing entries by zero never adds a
variation; conversely the zero entries can always be replaced by nonzero ones without changing
the count (`List.exists_forall₂_signVariations_eq`). Finally,
scaling every entry by a nonzero element of an ordered ring, or a list of signs by a nonzero
sign, preserves the count, and a list of nonnegative entries has no variation.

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

/-- A list whose entries are all nonnegative has no sign variations. -/
theorem signVariations_eq_zero_of_forall_nonneg {l : List R} (h : ∀ x ∈ l, 0 ≤ x) :
    signVariations l = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl : ∀ x ∈ l, 0 ≤ x := fun x hx ↦ h x (mem_cons_of_mem a hx)
    rw [signVariations_cons, ih hl, add_zero, ite_eq_right_iff]
    intro hst
    -- A nonnegative head has sign `0` or `1`; neither multiplies `firstSign l ≠ -1` into `-1`.
    rcases (h a mem_cons_self).eq_or_lt with rfl | ha
    · simp at hst
    · rw [sign_pos ha, one_mul] at hst
      exact absurd hst (firstSign_ne_neg_one_of_forall_nonneg hl)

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

/-- Reversing a list does not change its sign variations. -/
@[simp]
theorem signVariations_reverse (l : List R) :
    signVariations l.reverse = signVariations l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [signVariations_append, signVariations_cons, ih, mul_comm]
    omega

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

/-- Inserting an entry right after the head of a list does not decrease its sign variations. -/
theorem signVariations_cons_le_cons_cons (a b : R) (l : List R) :
    signVariations (a :: l) ≤ signVariations (a :: b :: l) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [signVariations_cons (a := b) l]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [signVariations_cons_cons_of_ne_zero _ ha hb, signVariations_cons, signVariations_cons]
  have ha' : SignType.sign a ≠ 0 := by rwa [ne_eq, sign_eq_zero_iff]
  have hb' : SignType.sign b ≠ 0 := by rwa [ne_eq, sign_eq_zero_iff]
  generalize SignType.sign a = s at ha' ⊢
  generalize SignType.sign b = t at hb' ⊢
  generalize firstSign l = u
  cases s <;> cases t <;> cases u <;> simp_all <;> omega

/-- A sublist has at most as many sign variations as the list. -/
theorem Sublist.signVariations_le {l₁ l₂ : List R} (h : l₁ <+ l₂) :
    signVariations l₁ ≤ signVariations l₂ := by
  suffices ∀ a, signVariations (a :: l₁) ≤ signVariations (a :: l₂) by
    simpa using this 0
  induction h with
  | slnil => simp
  | cons b _ ih => exact fun a => (ih a).trans (signVariations_cons_le_cons_cons a b _)
  | cons_cons b _ ih =>
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using ih b
    rcases eq_or_ne b 0 with rfl | hb
    · simpa using ih a
    rw [signVariations_cons_cons_of_ne_zero _ ha hb, signVariations_cons_cons_of_ne_zero _ ha hb]
    exact Nat.add_le_add_right (ih b) _

/-- Replacing some entries of a list by zero does not increase its sign variations. -/
theorem signVariations_le_of_forall₂ {l₁ l₂ : List R}
    (h : Forall₂ (fun a b => a = 0 ∨ a = b) l₁ l₂) :
    signVariations l₁ ≤ signVariations l₂ := by
  rw [← signVariations_filter_ne_zero l₁]
  refine Sublist.signVariations_le ?_
  induction h with
  | nil => simp
  | @cons a b _ _ hab _ ih =>
    rcases hab with rfl | rfl
    · simpa using ih.cons b
    · by_cases ha : a = 0
      · simpa [ha] using ih.cons a
      · simpa [ha] using ih.cons_cons a

/-- Fills each zero entry of a list with the previous nonzero entry, or with `s` before the
first one. -/
private def fillZeros : R → List R → List R
  | _, [] => []
  | s, a :: l => if a = 0 then s :: fillZeros s l else a :: fillZeros a l

private theorem forall₂_fillZeros {s : R} (hs : s ≠ 0) (l : List R) :
    Forall₂ (fun a b => b ≠ 0 ∧ (a ≠ 0 → b = a)) l (fillZeros s l) := by
  induction l generalizing s with
  | nil => exact Forall₂.nil
  | cons a l ih =>
    by_cases ha : a = 0
    · simpa [fillZeros, ha, hs] using ih hs
    · simpa [fillZeros, ha] using ih ha

private theorem signVariations_cons_fillZeros {s : R} (hs : s ≠ 0) (l : List R) :
    signVariations (s :: fillZeros s l) = signVariations (s :: l) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0
    · simp [fillZeros, ha, signVariations_cons_cons_of_ne_zero _ hs hs, ih hs]
    · simp [fillZeros, ha, signVariations_cons_cons_of_ne_zero _ hs ha, ih ha]

/-- Some nonzero element does not have the sign opposite to the leading sign of a list. -/
private theorem exists_ne_zero_sign_mul_firstSign_ne [Nontrivial R] (l : List R) :
    ∃ s : R, s ≠ 0 ∧ SignType.sign s * firstSign l ≠ -1 := by
  induction l with
  | nil =>
    obtain ⟨s, hs⟩ := exists_ne (0 : R)
    exact ⟨s, hs, by simp⟩
  | cons a l ih =>
    by_cases ha : a = 0
    · simpa [ha] using ih
    · refine ⟨a, ha, ?_⟩
      have ha' : SignType.sign a ≠ 0 := by rwa [ne_eq, sign_eq_zero_iff]
      rw [firstSign_cons_of_ne_zero _ ha]
      generalize SignType.sign a = t at ha' ⊢
      cases t <;> simp_all

/-- The zero entries of a list can be replaced by nonzero entries without changing its sign
variations. -/
theorem exists_forall₂_signVariations_eq [Nontrivial R] (l : List R) :
    ∃ m : List R, Forall₂ (fun a b => b ≠ 0 ∧ (a ≠ 0 → b = a)) l m ∧
      signVariations m = signVariations l := by
  obtain ⟨s, hs, hsl⟩ := exists_ne_zero_sign_mul_firstSign_ne l
  refine ⟨fillZeros s l, forall₂_fillZeros hs l, le_antisymm ?_ ?_⟩
  · have h := signVariations_cons_fillZeros hs l
    rw [signVariations_cons (l := fillZeros s l), signVariations_cons (l := l)] at h
    simp only [hsl, ↓reduceIte, zero_add] at h
    omega
  · refine signVariations_le_of_forall₂ ((forall₂_fillZeros hs l).imp fun a b h => ?_)
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr (h.2 ha).symm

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
