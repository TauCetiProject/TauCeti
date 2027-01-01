/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Shortlex
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Max

/-!
# Lexicographic order on lists

If every partial sum of a list of positive natural numbers is at most the corresponding partial
sum of a different list, then the first list is lexicographically smaller than the second. For
lists of the same length, the lexicographic order for any relation is preserved by appending
arbitrary lists (`List.Lex.append_of_length_eq`), truncating two lists at the same length preserves
their comparison (`List.take_le_take_of_le`), and replacing a prefix by a lexicographically
smaller list of the same length makes long prefixes smaller in the shortlex order
(`List.Lex.shortlex_take_append`). Inserting two lists of the same length after prefixes of the same
length, the smaller one in the smaller list, keeps the lexicographic order
(`List.append_append_le_append_append_of_length_eq`).

Increasing the next letter after a prefix gives a strict upper bound for the original list
and every smaller list (`List.lt_take_append_singleton_of_le`). A comparison with a shorter
list survives truncation beyond that list's length and subsequent extension
(`List.take_append_lt_of_lt_of_length_le`). Padding two lists on the right with a letter below
all their entries keeps their comparison (`List.rightpad_lt_rightpad_iff`).

For a linear order `α`, the lexicographic order on `List α` has least element `[]`
(`List.instOrderBot`), and it is dense as soon as `α` has no least element
(`List.instDenselyOrdered`); in particular `(List ℚ, <)` is a dense linear order with least
element `[]`. The lists strictly between `u` and `u ++ [k]` are the extensions of the lists
`u ++ [m]` with `m < k` (`List.lt_and_lt_append_singleton_iff`). The parent `l.dropLast` of a
nonempty list `l` is definable from the order and the lengths: it is the unique list `p` of length
`l.length - 1` with `p < l` such that every `z` with `p < z < l` has length at least `l.length`
(`List.eq_dropLast_iff`). Hence an order isomorphism `List α ≃o List β` preserving lengths
preserves the parent (`OrderIso.map_dropLast`); an order isomorphism `e : α ≃o β` induces one
entrywise (`OrderIso.listCongr`).

Over a linear order with a top element `⊤`, no word of length at most `m` exceeds `⊤ᵐ`
(`List.not_replicate_top_lt`, `List.le_replicate_top`), and a word above `⊤ᵐ` is longer and begins
with `⊤ᵐ` (`List.replicate_top_prefix_of_lt`). A word with a letter other than `⊤` is `P x ⊤ʲ`
with `x < ⊤` (`List.exists_eq_append_cons_replicate_top`), and a word of the same length strictly
between `P x ⊤ʲ` and `P ⊤ʲ⁺¹` is `P y R` with `x < y` (`List.exists_eq_append_cons_of_lt_of_le`).

## References

* A. Montalbán, *Computable structure theory: within the arithmetic*, author's draft of Part 1
  (2019), Lemma VI.18.
-/

public section

namespace List

/-- If every partial sum of `l₂` is at most the corresponding partial sum of `l₁`, the entries
of `l₂` are positive and the lists differ, then `l₂` is lexicographically smaller than `l₁`. -/
theorem lex_lt_of_sum_take_le {l₁ l₂ : List ℕ} (hpos : ∀ i ∈ l₂, 0 < i)
    (hle : ∀ k : ℕ, (l₂.take k).sum ≤ (l₁.take k).sum) (hne : l₁ ≠ l₂) : l₂ < l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact absurd rfl hne
      | cons b l₂ =>
          have hb := hpos b (by simp)
          have := hle 1
          simp only [take_succ_cons, take_zero, sum_cons, sum_nil, take_nil] at this
          omega
  | cons a l₁ ih =>
      cases l₂ with
      | nil => exact Lex.nil
      | cons b l₂ =>
          have hba : b ≤ a := by simpa using hle 1
          rcases hba.eq_or_lt with rfl | hba
          · exact Lex.cons <| ih (fun i hi => hpos i (by simp [hi]))
              (fun k => by simpa using hle (k + 1)) (by simpa using hne)
          · exact Lex.rel hba

/-- For lists of the same length, the lexicographic order is preserved by appending arbitrary
lists. -/
theorem Lex.append_of_length_eq {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h : Lex r l₁ l₂) (hl : l₁.length = l₂.length) (l₃ l₄ : List α) :
    Lex r (l₁ ++ l₃) (l₂ ++ l₄) := by
  induction h with
  | nil => simp at hl
  | cons _ ih => exact .cons (ih (by simpa using hl))
  | rel h => exact .rel h

/-- Replacing a prefix `l₂` of a list by a lexicographically smaller list `l₁` of the same length
makes every prefix of length at least `l₂.length` smaller in the shortlex order. -/
theorem Lex.shortlex_take_append {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h : Lex r l₁ l₂) (hl : l₁.length = l₂.length) (l₃ : List α) {k : ℕ} (hk : l₂.length ≤ k) :
    Shortlex r ((l₁ ++ l₃).take k) ((l₂ ++ l₃).take k) := by
  refine Shortlex.of_lex (by simp [hl]) ?_
  rw [take_append, take_append, take_of_length_le (hl ▸ hk), take_of_length_le hk, hl]
  exact h.append_of_length_eq hl _ _

/-- Extending the smaller of two lists that is not a prefix of the larger one keeps it smaller. -/
theorem append_lt_of_lt_of_not_prefix {α : Type*} [LT α] {l₁ l₂ l₃ : List α} (h₁ : l₁ < l₂)
    (h₂ : ¬ l₁ <+: l₂) : l₁ ++ l₃ < l₂ := by
  simpa using append_lt_append_of_lt_of_not_prefix (l₃ := l₃) (l₄ := []) h₁ h₂

/-- A list is lexicographically smaller than each of its proper extensions. -/
theorem lt_append_of_ne_nil {α : Type*} [LT α] (l : List α) {m : List α} (hm : m ≠ []) :
    l < l ++ m := by
  simpa using append_left_lt (l₁ := l) (l₂ := []) (nil_lt_iff.2 hm)

/-- A nonempty list is lexicographically larger than its parent `l.dropLast`. -/
theorem dropLast_lt {α : Type*} [LT α] {l : List α} (hl : l ≠ []) : l.dropLast < l := by
  conv_rhs => rw [← dropLast_append_getLast hl]
  exact lt_append_of_ne_nil _ (by simp)

/-- Padding two lists on the right with a letter `c` below all their entries keeps their
lexicographic comparison. -/
theorem rightpad_lt_rightpad_iff {α : Type*} [LT α] [Std.Asymm (α := α) (· < ·)]
    {s t : List α} {n : ℕ} {c : α} (hs : ∀ x ∈ s, c < x) (ht : ∀ x ∈ t, c < x) :
    s.rightpad n c < t.rightpad n c ↔ s < t := by
  have hnil : ∀ e : ℕ, ([] : List α).rightpad (e + 1) c = c :: [].rightpad e c := fun e => by
    simp [rightpad, replicate_succ]
  have hcons : ∀ (e : ℕ) (x : α) (l : List α),
      (x :: l).rightpad (e + 1) c = x :: l.rightpad e c := fun e x l => by
    simp [rightpad]
  induction s generalizing t n with
  | nil =>
    cases t with
    | nil => exact iff_of_false (List.lt_irrefl _) (List.lt_irrefl _)
    | cons y t =>
      refine iff_of_true ?_ (nil_lt_cons _ _)
      cases n with
      | zero => simp [rightpad]
      | succ n =>
        rw [hnil, hcons]
        exact cons_lt_cons_iff.mpr (Or.inl (ht y mem_cons_self))
  | cons x s ih =>
    cases t with
    | nil =>
      refine iff_of_false ?_ (not_lt_nil _)
      cases n with
      | zero => simp [rightpad]
      | succ n =>
        have hx := hs x mem_cons_self
        rw [hcons, hnil, cons_lt_cons_iff]
        rintro (h | ⟨h, -⟩)
        · exact Std.Asymm.asymm _ _ hx h
        · rw [h] at hx
          exact Std.Asymm.asymm _ _ hx hx
    | cons y t =>
      cases n with
      | zero => simp [rightpad]
      | succ n =>
        rw [hcons, hcons, cons_lt_cons_iff, cons_lt_cons_iff]
        have hs' : ∀ z ∈ s, c < z := fun z hz => hs z (mem_cons_of_mem x hz)
        have ht' : ∀ z ∈ t, c < z := fun z hz => ht z (mem_cons_of_mem y hz)
        exact or_congr_right (and_congr_right fun _ => ih (n := n) hs' ht')

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- If `l₁ ++ l₂ ≤ l₁' ++ l₂'`, where `l₁` and `l₁'` have the same length, then inserting `m ≤ m'`
of the same length after `l₁` and `l₁'` keeps the lexicographic order. -/
theorem append_append_le_append_append_of_length_eq
    {l₁ l₁' m m' l₂ l₂' : List α} (hl : l₁.length = l₁'.length) (hm : m.length = m'.length)
    (hmm : m ≤ m') (h : l₁ ++ l₂ ≤ l₁' ++ l₂') : l₁ ++ (m ++ l₂) ≤ l₁' ++ (m' ++ l₂') := by
  rw [← not_lt, append_lt_append_iff_of_length_eq hl.symm] at h ⊢
  rw [append_lt_append_iff_of_length_eq hm.symm]
  rintro (h₁ | ⟨h₁, h₂ | ⟨-, h₂⟩⟩)
  · exact h (.inl h₁)
  · exact hmm.not_gt h₂
  · exact h (.inr ⟨h₁, h₂⟩)

/-- Increasing the next letter of a prefix of an upper bound gives a strict upper bound. -/
theorem lt_take_append_singleton_of_le {u v : List α} (h : u ≤ v) {i : ℕ}
    (hi : i < v.length) {a : α} (ha : v[i] < a) : u < v.take i ++ [a] := by
  apply h.trans_lt
  conv_lhs => rw [← take_append_drop i v, drop_eq_getElem_cons hi]
  exact append_left_lt (Lex.rel ha)

/-- A strict comparison determined before a truncation is preserved by any extension
of the truncated list. -/
theorem take_append_lt_of_lt_of_length_le {u v : List α} (h : u < v) {i : ℕ}
    (hvi : v.length ≤ i) (hvu : v.length ≤ u.length) (t : List α) : u.take i ++ t < v := by
  induction i generalizing u v with
  | zero =>
    have hv : v = [] := length_eq_zero_iff.mp (by omega)
    simp [hv] at h
  | succ i ih =>
    cases u with
    | nil =>
      have hv : v = [] := length_eq_zero_iff.mp (by simpa using hvu)
      simp [hv] at h
    | cons a u =>
      cases v with
      | nil => simp at h
      | cons b v =>
        rcases cons_lt_cons_iff.mp h with hab | ⟨hab, huv⟩
        · exact Lex.rel hab
        · subst b
          exact Lex.cons (ih huv (by simpa using hvi) (by simpa using hvu))

/-- Truncating two lists at the same length preserves their lexicographic comparison. -/
theorem take_le_take_of_le {u v : List α} (h : u ≤ v) (i : ℕ) : u.take i ≤ v.take i := by
  induction i generalizing u v with
  | zero => simp
  | succ i ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact le_rfl
      | cons b v => exact le_of_lt (nil_lt_cons _ _)
    | cons a u =>
      cases v with
      | nil => exact absurd h (not_le.mpr (nil_lt_cons a u))
      | cons b v =>
        rcases h.lt_or_eq with h | h
        · rcases cons_lt_cons_iff.mp h with hab | ⟨rfl, huv⟩
          · exact le_of_lt (Lex.rel hab)
          · exact cons_le_cons a (ih huv.le)
        · rw [h]

/-- A prefix is at most the containing list in Mathlib's lexicographic linear order. -/
theorem IsPrefix.le' {l₁ l₂ : List α} (h : l₁ <+: l₂) : l₁ ≤ l₂ := by
  -- Core and Mathlib list orders have different definitions of ≤; use their lt-or-eq lemmas.
  simpa only [List.le_iff_lt_or_eq, le_iff_lt_or_eq] using h.le

/-- The empty list is the least element of the lexicographic order. -/
instance instOrderBot : OrderBot (List α) where
  bot := []
  bot_le
    | [] => le_rfl
    | _ :: _ => (nil_lt_cons _ _).le

/-- The least element `⊥` of the lexicographic order is the empty list. -/
@[simp]
theorem bot_eq_nil : (⊥ : List α) = [] := rfl

/-- The lexicographic order on lists over a linear order without least element is dense. -/
instance instDenselyOrdered [NoMinOrder α] : DenselyOrdered (List α) where
  dense x y hxy := by
    by_cases hp : x <+: y
    · obtain ⟨t, rfl⟩ := hp
      match t, hxy with
      | [], h => simp at h
      | [b], _ =>
          obtain ⟨c, hc⟩ := exists_lt b
          exact ⟨x ++ [c], lt_append_of_ne_nil x (by simp),
            (append_left_lt_iff x).2 (by simpa [cons_lt_cons_iff] using hc)⟩
      | b :: b' :: t, _ =>
          exact ⟨x ++ [b], lt_append_of_ne_nil x (by simp),
            (append_left_lt_iff x).2 (by simp)⟩
    · obtain ⟨a, x', rfl⟩ : ∃ a x', x = a :: x' :=
        exists_cons_of_ne_nil (by rintro rfl; exact hp nil_prefix)
      exact ⟨a :: x' ++ [a], lt_append_of_ne_nil _ (by simp),
        append_lt_of_lt_of_not_prefix hxy hp⟩

/-- Every list strictly between a nonempty list `l` and its parent `l.dropLast` is at least as
long as `l`. -/
theorem length_le_of_dropLast_lt_of_lt {l z : List α} (h₁ : l.dropLast < z) (h₂ : z < l) :
    l.length ≤ z.length := by
  have hl : l ≠ [] := by rintro rfl; exact List.not_lt.2 (nil_le z) h₂
  by_cases hp : l.dropLast <+: z
  · obtain ⟨t, rfl⟩ := hp
    have ht : t ≠ [] := by rintro rfl; simp at h₁
    have := length_pos_iff.2 ht
    have := length_pos_iff.2 hl
    rw [length_append, length_dropLast]
    omega
  · have := append_lt_of_lt_of_not_prefix (l₃ := [l.getLast hl]) h₁ hp
    rw [dropLast_append_getLast hl] at this
    exact absurd (this.trans h₂) (lt_irrefl l)

/-- The lists strictly between `u` and `u ++ [k]` in the lexicographic order are the extensions
of the lists `u ++ [m]` with `m < k`. -/
theorem lt_and_lt_append_singleton_iff {u x : List α} {k : α} :
    u < x ∧ x < u ++ [k] ↔ ∃ m < k, u ++ [m] <+: x := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hp : u <+: x := by
      by_contra hp
      exact lt_asymm h₂ (append_lt_of_lt_of_not_prefix h₁ hp)
    obtain ⟨_ | ⟨m, z⟩, rfl⟩ := hp
    · simp at h₁
    · rw [append_left_lt_iff, cons_lt_cons_iff] at h₂
      exact ⟨m, by simpa using h₂, z, by simp⟩
  · rintro ⟨m, hm, z, rfl⟩
    rw [append_assoc, singleton_append]
    exact ⟨lt_append_of_ne_nil u (cons_ne_nil m z),
      (append_left_lt_iff u).2 (cons_lt_cons_of_lt hm)⟩

/-- The parent `l.dropLast` of a nonempty list `l` is definable from the lexicographic order
and the lengths: it is the unique list `p` of length `l.length - 1` with `p < l` such that every
`z` with `p < z < l` has length at least `l.length`. -/
theorem eq_dropLast_iff {l p : List α} (hl : l ≠ []) :
    p = l.dropLast ↔
      p.length + 1 = l.length ∧ p < l ∧ ∀ z, p < z → z < l → l.length ≤ z.length := by
  have hlen := length_pos_iff.2 hl
  refine ⟨?_, fun ⟨hp, hpl, hz⟩ => ?_⟩
  · rintro rfl
    exact ⟨by rw [length_dropLast]; omega, dropLast_lt hl, fun z => length_le_of_dropLast_lt_of_lt⟩
  · have hlp : p.length = l.dropLast.length := by rw [length_dropLast, ← hp]; omega
    have h := hpl
    rw [← dropLast_append_getLast hl, ← append_nil p,
      append_lt_append_iff_of_length_eq hlp] at h
    rcases h with h | ⟨h, -⟩
    · have := hz _ h (dropLast_lt hl)
      rw [length_dropLast] at this
      omega
    · exact h

section OrderTop

variable [OrderTop α]

/-! ### Words over an alphabet with a largest letter -/

/-- No word of length at most `m` exceeds the word `⊤ᵐ`. -/
theorem not_replicate_top_lt {B : List α} {m : ℕ} (h : B.length ≤ m) :
    ¬replicate m ⊤ < B := by
  induction B generalizing m with
  | nil => exact not_lt_nil _
  | cons a B ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at h; omega⟩
    rw [replicate_succ, cons_lt_cons_iff]
    rintro (ha | ⟨rfl, hB⟩)
    · exact not_lt_of_ge le_top ha
    · exact ih (by simpa using h) hB

/-- A word is at most the word `⊤ᵐ` of at least its length. -/
theorem le_replicate_top {B : List α} {m : ℕ} (h : B.length ≤ m) : B ≤ replicate m ⊤ :=
  not_lt.mp (not_replicate_top_lt h)

/-- A word larger than `⊤ᵐ` is longer than `m` and begins with `⊤ᵐ`. -/
theorem replicate_top_prefix_of_lt {B : List α} {m : ℕ} (h : replicate m ⊤ < B) :
    m < B.length ∧ replicate m ⊤ <+: B := by
  have hm : m < B.length := by
    by_contra hB
    exact not_replicate_top_lt (not_lt.mp hB) h
  refine ⟨hm, ?_⟩
  have hle : B.take m ≤ replicate m ⊤ := le_replicate_top (by simp)
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    have := take_append_lt_of_lt_of_length_le (i := m) hlt (by simp) (by simp; omega)
      (B.drop m)
    rw [take_take, min_self, take_append_drop] at this
    exact lt_asymm h this
  · exact heq ▸ take_prefix m B

/-- A word containing a letter other than `⊤` is `P ++ x :: ⊤ʲ` with `x < ⊤`. -/
theorem exists_eq_append_cons_replicate_top {l : List α} (h : ∃ a ∈ l, a ≠ ⊤) :
    ∃ P x j, x < ⊤ ∧ l = P ++ x :: replicate j ⊤ := by
  induction l using reverseRecOn with
  | nil => simp at h
  | append_singleton l b ih =>
    by_cases hb : b = ⊤
    · subst hb
      obtain ⟨P, x, j, hx, rfl⟩ := ih (by simpa using h)
      exact ⟨P, x, j + 1, hx, by simp [replicate_succ']⟩
    · exact ⟨l, b, 0, lt_top_iff_ne_top.mpr hb, by simp⟩

/-- **The sandwich lemma.** A word of the same length strictly above `P x ⊤ʲ` and at most
`P ⊤ʲ⁺¹` begins with `P` followed by a letter larger than `x`. -/
theorem exists_eq_append_cons_of_lt_of_le {P B : List α} {x : α} {j : ℕ}
    (hB : B.length = P.length + (j + 1))
    (hlt : P ++ x :: replicate j ⊤ < B) (hle : B ≤ P ++ replicate (j + 1) ⊤) :
    ∃ y R, x < y ∧ B = P ++ y :: R := by
  obtain ⟨B₁, B₂, rfl, hB₁⟩ : ∃ B₁ B₂, B = B₁ ++ B₂ ∧ B₁.length = P.length :=
    ⟨B.take P.length, B.drop P.length, (take_append_drop _ _).symm, by simp [hB]⟩
  obtain _ | ⟨y, R⟩ := B₂
  · simp [hB₁] at hB
  rw [← not_lt, append_lt_append_iff_of_length_eq hB₁.symm, replicate_succ,
    cons_lt_cons_iff] at hle
  rw [append_lt_append_iff_of_length_eq hB₁.symm] at hlt
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · exact absurd (Or.inl hlt) hle
  rw [cons_lt_cons_iff] at hlt
  rcases hlt with hxy | ⟨rfl, hR⟩
  · exact ⟨y, R, hxy, rfl⟩
  · exfalso
    simp only [length_append, length_cons] at hB
    exact not_replicate_top_lt (by omega) hR

end OrderTop

end LinearOrder

end List

namespace OrderIso

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- An order isomorphism `e : α ≃o β`, applied entrywise, as an order isomorphism of the
lexicographic orders on `List α` and `List β`. -/
def listCongr (e : α ≃o β) : List α ≃o List β where
  toEquiv := e.toEquiv.listEquivOfEquiv
  map_rel_iff' := by
    have hmono : StrictMono (List.map e) := fun l l' h ↦ by
      refine (List.lt_iff_lex_lt _ _).2 ?_
      replace h := (List.lt_iff_lex_lt l l').1 h
      induction h with
      | nil => exact List.Lex.nil
      | cons _ ih => exact List.Lex.cons ih
      | rel hab => exact List.Lex.rel (e.strictMono hab)
    exact fun {_ _} ↦ hmono.le_iff_le

/-- `e.listCongr` applies `e` to every entry. -/
@[simp]
theorem listCongr_apply (e : α ≃o β) (l : List α) : e.listCongr l = l.map e := (rfl)

/-- The inverse of `e.listCongr` applies `e.symm` to every entry. -/
@[simp]
theorem listCongr_symm (e : α ≃o β) : e.listCongr.symm = e.symm.listCongr := (rfl)

/-- An order isomorphism of lexicographic orders on lists that preserves lengths preserves the
parent `l.dropLast`, which the order and the lengths determine (`List.eq_dropLast_iff`). -/
theorem map_dropLast (Φ : List α ≃o List β) (hΦ : ∀ l, (Φ l).length = l.length) (l : List α) :
    Φ l.dropLast = (Φ l).dropLast := by
  rcases eq_or_ne l [] with rfl | hl
  · have h0 : Φ [] = [] := by simpa using Φ.map_bot
    simp [h0]
  have hΦl : Φ l ≠ [] := by
    rw [← List.length_pos_iff, hΦ]
    exact List.length_pos_iff.2 hl
  obtain ⟨hlen, hlt, hz⟩ := (List.eq_dropLast_iff hl).1 rfl
  refine (List.eq_dropLast_iff hΦl).2 ⟨by rw [hΦ, hΦ, hlen], Φ.lt_iff_lt.2 hlt, fun z h₁ h₂ ↦ ?_⟩
  rw [← Φ.apply_symm_apply z] at h₁ h₂ ⊢
  rw [Φ.lt_iff_lt] at h₁ h₂
  rw [hΦ, hΦ]
  exact hz _ h₁ h₂

end OrderIso
