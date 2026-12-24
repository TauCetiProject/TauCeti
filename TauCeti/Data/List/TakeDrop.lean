/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.TakeDrop
public import Mathlib.Order.Monotone.Basic

/-!
# Prefixes and suffixes of lists

For `m ≤ n`, the suffix `l.drop m` splits at the position `n` of `l` into the window
`(l.take n).drop m` of the entries `m, …, n - 1` and the suffix `l.drop n`. This is
`List.drop_take_append_drop` with the window written as a suffix of a prefix. For `i ≤ j ≤ k`,
the consecutive windows of the entries `i, …, j - 1` and `j, …, k - 1`, written as prefixes of
suffixes, concatenate to the window of the entries `i, …, k - 1`
(`List.take_drop_append_take_drop`).

Mapping over the prefix `l.take d` while preserving `l.drop d` keeps the length `l.length`
(`List.length_map_take_append_drop`).

For every function `f` from lists to entries and every length `n` there is a list of length `n`
whose entries are the values of `f` at the lists of the earlier entries
(`List.exists_length_eq_forall_getElem_eq`). Given an order on the entries, a property that holds
for all lists `k :: q` with `k` large and `q` dominating, entry by entry, a bound depending on `k`
holds for all lists dominating one bound along their prefixes (`List.exists_bound_of_forall_cons`).

If a predicate `p` holds of an entry whenever it holds of a later one (for instance `· ≤ x` on a
weakly increasing list), the entries satisfying `p` form a prefix of the list: the first
`l.countP p` entries are `l.filter p` (`List.take_countP_eq_filter`), and the remaining ones are
those failing `p` (`List.drop_countP_eq_filter`).

Reading the last `m` entries of `W` followed by `W` reads `W` cyclically from position
`|W| - m` (`List.getElem?_drop_append_self`).

The first `r` entries of `List.finRange n` are the letters below `r`, and the entries after them
are at least `r` (`List.val_lt_of_mem_take_finRange`, `List.le_val_of_mem_drop_finRange`).

The values of a function `f` into a preorder at the prefixes of `l ++ [a]` are monotone in the
prefix length exactly when those at the prefixes of `l` are and `f l ≤ f (l ++ [a])`
(`List.monotone_take_append_singleton_iff`). Likewise, a relation holds between all consecutive
prefixes of `l ++ [a]` exactly when it holds between those of `l` and between `l` and `l ++ [a]`
(`List.forall_rel_take_take_succ_append_singleton_iff`).
-/

public section

namespace List

variable {α : Type*}

/-- For `m ≤ n`, the suffix `l.drop m` is the window `(l.take n).drop m` followed by the suffix
`l.drop n`. -/
theorem drop_take_append_drop_of_le (l : List α) {m n : ℕ} (h : m ≤ n) :
    (l.take n).drop m ++ l.drop n = l.drop m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [drop_take]

/-- For `i ≤ j ≤ k`, the consecutive windows `(l.drop i).take (j - i)` and
`(l.drop j).take (k - j)` concatenate to the window `(l.drop i).take (k - i)`. -/
theorem take_drop_append_take_drop (l : List α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (l.drop i).take (j - i) ++ (l.drop j).take (k - j) = (l.drop i).take (k - i) := by
  rw [show k - i = (j - i) + (k - j) by omega, take_add, drop_drop,
    show i + (j - i) = j by omega]

/-- Mapping over the prefix `l.take d` while keeping the remaining suffix `l.drop d` preserves
the length of `l`. -/
theorem length_map_take_append_drop (f : α → α) (d : ℕ) (l : List α) :
    ((l.take d).map f ++ l.drop d).length = l.length := by
  simp only [length_append, length_map, length_take, length_drop]
  omega

/-- For every function `f` from lists to entries and every length `n` there is a list of length
`n` in which each entry is the value of `f` at the list of the earlier entries. -/
theorem exists_length_eq_forall_getElem_eq (f : List α → α) (n : ℕ) :
    ∃ p : List α, p.length = n ∧ ∀ i (hi : i < p.length), p[i] = f (p.take i) := by
  induction n with
  | zero => exact ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨p, hp, hf⟩ := ih
    refine ⟨p ++ [f p], by simp [hp], fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using hi)) with hi' | rfl
    · simpa [take_append_of_le_length (Nat.le_of_lt hi'), getElem_append_left hi'] using hf i hi'
    · simp

/-- A property of the lists of length `L + 1` holds for all lists dominating some bound function
`N` along their prefixes (each entry at least `N` of the list of the earlier entries) if, for every
first entry `k ≥ K`, it holds for the lists `k :: q` with `q` dominating some bound function
depending on `k`. -/
theorem exists_bound_of_forall_cons [LE α] {P : List α → Prop} {L : ℕ} (K : α)
    (h : ∀ k, K ≤ k → ∃ N : List α → α, ∀ q : List α, q.length = L →
      (∀ i (hi : i < q.length), N (q.take i) ≤ q[i]) → P (k :: q)) :
    ∃ N : List α → α, ∀ p : List α, p.length = L + 1 →
      (∀ i (hi : i < p.length), N (p.take i) ≤ p[i]) → P p := by
  have h' (k : α) : ∃ N : List α → α, K ≤ k → ∀ q : List α, q.length = L →
      (∀ i (hi : i < q.length), N (q.take i) ≤ q[i]) → P (k :: q) := by
    by_cases hk : K ≤ k
    · obtain ⟨N, hN⟩ := h k hk
      exact ⟨N, fun _ => hN⟩
    · exact ⟨fun _ => K, fun h => absurd h hk⟩
  choose N hN using h'
  refine ⟨fun | [] => K | k :: q => N k q, ?_⟩
  rintro (_ | ⟨k, q⟩) hp hdom
  · simp at hp
  · exact hN k (hdom 0 (by simp)) q (by simpa using hp) fun i hi => hdom (i + 1) (by simpa)

/-- If `p` holds of an entry whenever it holds of a later one, the entries satisfying `p` are the
first `l.countP p` entries. -/
theorem take_countP_eq_filter {l : List α} {p : α → Bool}
    (h : l.Pairwise fun a b ↦ p b → p a) : l.take (l.countP p) = l.filter p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [pairwise_cons] at h
    by_cases ha : p a
    · simp [ha, ih h.2]
    · have hl : ∀ b ∈ l, ¬p b := fun b hb hpb ↦ ha (h.1 b hb hpb)
      simp [ha, countP_eq_zero.2 hl, filter_eq_nil_iff.2 hl]

/-- If `p` holds of an entry whenever it holds of a later one, the entries after the first
`l.countP p` are the entries failing `p`. -/
theorem drop_countP_eq_filter {l : List α} {p : α → Bool}
    (h : l.Pairwise fun a b ↦ p b → p a) : l.drop (l.countP p) = l.filter (!p ·) := by
  -- The prefix is `l.filter p`, so it carries every entry satisfying `p` and the suffix none.
  have hl := take_append_drop (l.countP p) l
  have hdrop : (l.drop (l.countP p)).countP p = 0 := by
    simpa [countP_filter, take_countP_eq_filter h] using congrArg (countP p) hl
  conv_rhs => rw [← hl, take_countP_eq_filter h, filter_append, filter_filter]
  rw [filter_eq_nil_iff.2 fun _ _ ↦ by simp, nil_append,
    filter_eq_self.2 fun b hb ↦ by simpa using countP_eq_zero.1 hdrop b hb]

/-- Reading the last `m` letters of `W` followed by `W` is reading `W` cyclically from
position `|W| - m` on. -/
theorem getElem?_drop_append_self {W : List α} {m t : ℕ}
    (hm : m ≤ W.length) (ht : t < m + W.length) :
    (W.drop (W.length - m) ++ W)[t]? = W[(W.length - m + t) % W.length]? := by
  rcases Nat.lt_or_ge t m with h | h
  · rw [getElem?_append_left (by simp only [length_drop]; omega), getElem?_drop,
      Nat.mod_eq_of_lt (by omega)]
  · rw [getElem?_append_right (by simp only [length_drop]; omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), length_drop,
      show t - (W.length - (W.length - m)) = W.length - m + t - W.length by omega]

/-- An entry among the first `r` entries of `List.finRange n` is less than `r`. -/
theorem val_lt_of_mem_take_finRange {n r : ℕ} {j : Fin n} (hj : j ∈ (finRange n).take r) :
    (j : ℕ) < r := by
  obtain ⟨t, ht, rfl⟩ := mem_take_iff_getElem.mp hj
  simp only [getElem_finRange, Fin.val_cast]
  omega

/-- An entry of `List.finRange n` after its first `r` entries is at least `r`. -/
theorem le_val_of_mem_drop_finRange {n r : ℕ} {j : Fin n} (hj : j ∈ (finRange n).drop r) :
    r ≤ (j : ℕ) := by
  obtain ⟨t, ht, rfl⟩ := mem_drop_iff_getElem.mp hj
  simp only [getElem_finRange, Fin.val_cast]
  omega

/-- The values of `f` at the prefixes of `l ++ [a]` are monotone in the prefix length if and
only if those at the prefixes of `l` are and `f l ≤ f (l ++ [a])`. -/
theorem monotone_take_append_singleton_iff {γ : Type*} [Preorder γ] {f : List α → γ}
    {l : List α} {a : α} : (Monotone fun n ↦ f ((l ++ [a]).take n)) ↔
      (Monotone fun n ↦ f (l.take n)) ∧ f l ≤ f (l ++ [a]) := by
  have hlow (n : ℕ) (hn : n ≤ l.length) : (l ++ [a]).take n = l.take n :=
    take_append_of_le_length hn
  have hhigh (n : ℕ) (hn : l.length < n) : (l ++ [a]).take n = l ++ [a] :=
    take_of_length_le (by simp; omega)
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · have hg : (fun n ↦ f (l.take n)) = fun n ↦ f ((l ++ [a]).take (min n l.length)) := by
        ext n
        rw [hlow _ (min_le_right _ _), ← take_take, take_length]
      rw [hg]
      exact fun m n h ↦ hf (by omega)
    · simpa [hlow _ le_rfl, hhigh _ (Nat.lt_succ_self _)] using hf (Nat.le_succ l.length)
  · rintro ⟨hf, hl⟩
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rcases lt_trichotomy n l.length with hn | rfl | hn
    · rw [hlow _ hn.le, hlow _ hn]
      exact hf (Nat.le_succ n)
    · rwa [hlow _ le_rfl, hhigh _ (Nat.lt_succ_self _), take_length]
    · rw [hhigh _ hn, hhigh _ (Nat.lt_succ_of_lt hn)]

/-- A relation `R` holds between all consecutive prefixes of `l ++ [a]` exactly when it holds
between all consecutive prefixes of `l` and between `l` and `l ++ [a]`. -/
theorem forall_rel_take_take_succ_append_singleton_iff {R : List α → List α → Prop}
    {l : List α} {a : α} :
    (∀ j < (l ++ [a]).length, R ((l ++ [a]).take j) ((l ++ [a]).take (j + 1))) ↔
      (∀ j < l.length, R (l.take j) (l.take (j + 1))) ∧ R l (l ++ [a]) := by
  simp only [length_append, length_singleton]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have := h j (by omega)
      rwa [take_append_of_le_length hj.le, take_append_of_le_length hj] at this
    · have := h l.length (by omega)
      rwa [take_append_of_le_length le_rfl, take_length, take_of_length_le (by simp)] at this
  · rintro ⟨h, hl⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [take_append_of_le_length hj.le, take_append_of_le_length hj]
      exact h j hj
    · rwa [take_append_of_le_length le_rfl, take_length, take_of_length_le (by simp)]

end List
