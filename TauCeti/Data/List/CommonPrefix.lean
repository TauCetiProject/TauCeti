/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Infix
public import Mathlib.Order.Comparable

/-!
# The length of the longest common prefix of two lists

`List.commonPrefixLength l₁ l₂` is the length of the longest list that is a prefix of both `l₁`
and `l₂`. It is characterized by `List.le_commonPrefixLength_iff`: a number `n` is at most the
common prefix length exactly when the first `n` entries of the two lists exist and agree.
`List.le_commonPrefixLength_map_range_iff` is the case where one list is `[f 0, …, f (n - 1)]`.

Common prefix lengths satisfy the ultrametric inequality
`min (commonPrefixLength l₁ l₂) (commonPrefixLength l₂ l₃) ≤ commonPrefixLength l₁ l₃`.
For reduced words in a free group, the common prefix length is the Gromov product of word
length, and this inequality is what makes word length a Lyndon length function.

A list determines the entry following each of its prefixes: two extensions `β ++ [a]` and
`β ++ [b]` that are both prefixes of the same list have `a = b`
(`List.IsPrefix.eq_of_append_singleton`). Two prefix-incomparable lists diverge at a common prefix
with distinct next entries (`IncompRel.exists_commonPrefix_concat`), and prefix extensions preserve
prefix incomparability (`IncompRel.of_prefix`).
-/

public section

namespace List

variable {α : Type*} [DecidableEq α]

/-- The length of the longest common prefix of two lists. -/
def commonPrefixLength : List α → List α → ℕ
  | a :: l₁, b :: l₂ => if a = b then commonPrefixLength l₁ l₂ + 1 else 0
  | _, _ => 0

@[simp]
theorem commonPrefixLength_nil_left (l : List α) : commonPrefixLength [] l = 0 := by
  cases l <;> rfl

@[simp]
theorem commonPrefixLength_nil_right (l : List α) : commonPrefixLength l [] = 0 := by
  cases l <;> rfl

@[simp]
theorem commonPrefixLength_cons_cons (a b : α) (l₁ l₂ : List α) :
    commonPrefixLength (a :: l₁) (b :: l₂) =
      if a = b then commonPrefixLength l₁ l₂ + 1 else 0 := by
  rw [commonPrefixLength]

/-- A number `n` is at most the common prefix length of two lists exactly when both lists have at
least `n` entries and their first `n` entries agree. -/
theorem le_commonPrefixLength_iff {l₁ l₂ : List α} {n : ℕ} :
    n ≤ commonPrefixLength l₁ l₂ ↔
      n ≤ l₁.length ∧ n ≤ l₂.length ∧ l₁.take n = l₂.take n := by
  induction l₁ generalizing l₂ n with
  | nil =>
    refine ⟨fun h => ?_, fun h => h.1.trans_eq length_nil⟩
    obtain rfl : n = 0 := by simpa using h
    simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      refine ⟨fun h => ?_, fun h => h.2.1.trans_eq length_nil⟩
      obtain rfl : n = 0 := by simpa using h
      simp
    | cons b l₂ =>
      cases n with
      | zero => simp
      | succ n =>
        by_cases hab : a = b
        · simp [hab, ih]
        · simp [hab]

/-- The common prefix of `[f 0, …, f (n - 1)]` with a list `l` has at least `k` entries if and only
if `k ≤ n` and the first `k` entries of `l` are `f 0, …, f (k - 1)`. -/
theorem le_commonPrefixLength_map_range_iff {f : ℕ → α} {k n : ℕ} {l : List α} :
    k ≤ commonPrefixLength ((range n).map f) l ↔ k ≤ n ∧ ∀ i < k, l[i]? = some (f i) := by
  have hpre : (range k).map f <+: l ↔ ∀ i < k, l[i]? = some (f i) := by
    simp [prefix_iff_getElem?]
  rw [le_commonPrefixLength_iff, length_map, length_range, ← hpre]
  refine and_congr_right fun hk ↦ ?_
  rw [← map_take, take_range, min_eq_left hk]
  exact ⟨fun h ↦ h.2 ▸ take_prefix k l,
    fun h ↦ ⟨by simpa using h.length_le, by simpa using prefix_iff_eq_take.1 h⟩⟩

theorem commonPrefixLength_comm (l₁ l₂ : List α) :
    commonPrefixLength l₁ l₂ = commonPrefixLength l₂ l₁ :=
  le_antisymm (le_commonPrefixLength_iff.2 <| by
      obtain ⟨h₁, h₂, h⟩ := le_commonPrefixLength_iff.1 (le_refl (commonPrefixLength l₁ l₂))
      exact ⟨h₂, h₁, h.symm⟩)
    (le_commonPrefixLength_iff.2 <| by
      obtain ⟨h₁, h₂, h⟩ := le_commonPrefixLength_iff.1 (le_refl (commonPrefixLength l₂ l₁))
      exact ⟨h₂, h₁, h.symm⟩)

@[simp]
theorem commonPrefixLength_self (l : List α) : commonPrefixLength l l = l.length :=
  le_antisymm (le_commonPrefixLength_iff.1 le_rfl).1
    (le_commonPrefixLength_iff.2 ⟨le_rfl, le_rfl, rfl⟩)

theorem commonPrefixLength_le_length_left (l₁ l₂ : List α) :
    commonPrefixLength l₁ l₂ ≤ l₁.length :=
  (le_commonPrefixLength_iff.1 le_rfl).1

theorem commonPrefixLength_le_length_right (l₁ l₂ : List α) :
    commonPrefixLength l₁ l₂ ≤ l₂.length :=
  (le_commonPrefixLength_iff.1 le_rfl).2.1

/-- The two lists agree up to their common prefix length. -/
theorem take_commonPrefixLength_eq (l₁ l₂ : List α) :
    l₁.take (commonPrefixLength l₁ l₂) = l₂.take (commonPrefixLength l₁ l₂) :=
  (le_commonPrefixLength_iff.1 le_rfl).2.2

/-- The common prefix length of `l₁.take n` and `l₂` is the minimum of `n` and the common prefix
length of `l₁` and `l₂`. -/
@[simp, grind =]
theorem commonPrefixLength_take_left (n : ℕ) (l₁ l₂ : List α) :
    commonPrefixLength (l₁.take n) l₂ = min n (commonPrefixLength l₁ l₂) := by
  refine eq_of_forall_le_iff fun k => ?_
  simp only [le_commonPrefixLength_iff, le_min_iff, length_take, take_take]
  by_cases hkn : k ≤ n <;> simp [hkn]

/-- The common prefix length of `l₁` and `l₂.take n` is the minimum of `n` and the common prefix
length of `l₁` and `l₂`. -/
@[simp, grind =]
theorem commonPrefixLength_take_right (n : ℕ) (l₁ l₂ : List α) :
    commonPrefixLength l₁ (l₂.take n) = min n (commonPrefixLength l₁ l₂) := by
  rw [commonPrefixLength_comm, commonPrefixLength_take_left, commonPrefixLength_comm]

/-- The ultrametric inequality for common prefix lengths. -/
theorem min_commonPrefixLength_le (l₁ l₂ l₃ : List α) :
    min (commonPrefixLength l₁ l₂) (commonPrefixLength l₂ l₃) ≤ commonPrefixLength l₁ l₃ := by
  obtain ⟨h₁, -, h₁₂⟩ := le_commonPrefixLength_iff.1 (min_le_left (commonPrefixLength l₁ l₂)
    (commonPrefixLength l₂ l₃))
  obtain ⟨-, h₃, h₂₃⟩ := le_commonPrefixLength_iff.1 (min_le_right (commonPrefixLength l₁ l₂)
    (commonPrefixLength l₂ l₃))
  exact le_commonPrefixLength_iff.2 ⟨h₁, h₃, h₁₂.trans h₂₃⟩

/-- If the second and third words agree beyond the first disagreement with the first
word, replacing the second by the third preserves the common prefix length. -/
theorem commonPrefixLength_eq_of_lt {a b c : List α}
    (h : commonPrefixLength a b < commonPrefixLength b c) :
    commonPrefixLength a c = commonPrefixLength a b := by
  have h₁ := min_commonPrefixLength_le a b c
  rw [min_eq_left h.le] at h₁
  have h₂ := min_commonPrefixLength_le a c b
  rw [commonPrefixLength_comm c b] at h₂
  exact le_antisymm (le_of_not_gt fun h' ↦ (lt_min h' h).not_ge h₂) h₁

omit [DecidableEq α] in
/-- Two extensions of `β` by one entry that are both prefixes of `l` agree: `l` determines the
entry following each of its prefixes. -/
theorem IsPrefix.eq_of_append_singleton {β l : List α} {a b : α} (ha : β ++ [a] <+: l)
    (hb : β ++ [b] <+: l) : a = b := by
  simpa using (prefix_of_prefix_length_le ha hb (by simp)).eq_of_length (by simp)

end List

namespace IncompRel

/-- Two prefix-incomparable lists diverge after a common prefix with distinct next entries. -/
theorem exists_commonPrefix_concat {α : Type*} {σ₁ σ₂ : List α}
    (h : IncompRel (· <+: ·) σ₁ σ₂) :
    ∃ (η : List α) (a b : α), a ≠ b ∧ η ++ [a] <+: σ₁ ∧ η ++ [b] <+: σ₂ := by
  induction σ₁ generalizing σ₂ with
  | nil => exact (h.1 List.nil_prefix).elim
  | cons a σ₁ ih =>
    cases σ₂ with
    | nil => exact (h.2 List.nil_prefix).elim
    | cons b σ₂ =>
      by_cases hab : a = b
      · subst hab
        have h' : IncompRel (· <+: ·) σ₁ σ₂ :=
          ⟨fun hp => h.1 ((List.prefix_cons_inj a).2 hp),
           fun hp => h.2 ((List.prefix_cons_inj a).2 hp)⟩
        obtain ⟨η, x, y, hxy, hx, hy⟩ := ih h'
        exact ⟨a :: η, x, y, hxy, (List.prefix_cons_inj a).2 hx, (List.prefix_cons_inj a).2 hy⟩
      · exact ⟨[], a, b, hab, List.cons_prefix_cons.2 ⟨_root_.rfl, List.nil_prefix⟩,
          List.cons_prefix_cons.2 ⟨_root_.rfl, List.nil_prefix⟩⟩

/-- Prefix extensions of prefix-incomparable lists remain prefix-incomparable. -/
theorem of_prefix {α : Type*} {σ₁ σ₂ τ₁ τ₂ : List α}
    (h : IncompRel (· <+: ·) σ₁ σ₂) (h₁ : σ₁ <+: τ₁) (h₂ : σ₂ <+: τ₂) :
    IncompRel (· <+: ·) τ₁ τ₂ := by
  refine ⟨fun hτ => ?_, fun hτ => ?_⟩
  · rcases le_total σ₁.length σ₂.length with hl | hl
    · exact h.1 (List.prefix_of_prefix_length_le (h₁.trans hτ) h₂ hl)
    · exact h.2 (List.prefix_of_prefix_length_le h₂ (h₁.trans hτ) hl)
  · rcases le_total σ₁.length σ₂.length with hl | hl
    · exact h.1 (List.prefix_of_prefix_length_le h₁ (h₂.trans hτ) hl)
    · exact h.2 (List.prefix_of_prefix_length_le (h₂.trans hτ) h₁ hl)

end IncompRel
