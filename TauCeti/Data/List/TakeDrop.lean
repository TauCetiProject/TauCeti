/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.TakeDrop
public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Prefixes and suffixes of lists

For `m ≤ n`, the suffix `l.drop m` splits at the position `n` of `l` into the window
`(l.take n).drop m` of the entries `m, …, n - 1` and the suffix `l.drop n`. This is
`List.drop_take_append_drop` with the window written as a suffix of a prefix. For `i ≤ j ≤ k`,
the consecutive windows of the entries `i, …, j - 1` and `j, …, k - 1`, written as prefixes of
suffixes, concatenate to the window of the entries `i, …, k - 1`
(`List.take_drop_append_take_drop`). If `i + m ≤ l.length`, reading the entries `i, …, i + m - 1`
with any default gives the window `(l.drop i).take m` (`List.map_getD_range'`). If `u` is a
prefix of `v` with `m + n ≤ u.length`, the window `(u.drop m).take n` agrees with
`(v.drop m).take n` (`List.take_drop_eq_of_prefix`).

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
those failing `p` (`List.drop_countP_eq_filter`). So the entry at position `k` satisfies `p`
exactly when `k < l.countP p` (`List.lt_countP_iff_getElem`).

Reading the last `m` entries of `W` followed by `W` reads `W` cyclically from position
`|W| - m` (`List.getElem?_drop_append_self`).

The first `r` entries of `List.finRange n` are the letters below `r`, and the entries after them
are at least `r` (`List.val_lt_of_mem_take_finRange`, `List.le_val_of_mem_drop_finRange`).

The values of a function `f` into a preorder at the prefixes of `l ++ [a]` are monotone in the
prefix length exactly when those at the prefixes of `l` are and `f l ≤ f (l ++ [a])`
(`List.monotone_take_append_singleton_iff`). A relation holds between every entry of `l ++ [a]` and
the list of the entries before it exactly when it does so for `l` and holds between `l` and `a`
(`List.forall_take_getElem_append_singleton_iff`), and if it does so for `l`, then it does so for
every prefix `l.take n` (`List.forall_take_getElem_take`).

A list `s ++ [a]` is a sublist of `l` exactly when `a` occurs in `l` at a position such that `s` is
a sublist of the prefix before it (`List.append_singleton_sublist_iff`).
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

/-- If `u` is a prefix of `v` with `m + n ≤ u.length`, then the window `(u.drop m).take n`
equals `(v.drop m).take n`. -/
theorem take_drop_eq_of_prefix {u v : List α} (huv : u <+: v) {m n : ℕ}
    (h : m + n ≤ u.length) : (u.drop m).take n = (v.drop m).take n := by
  obtain ⟨t, rfl⟩ := huv
  rw [drop_append_of_le_length (by omega), take_append_of_le_length (by rw [length_drop]; omega)]

/-- The entries `i, …, i + m - 1` of a list with at least `i + m` entries, read with any default,
form the window `(l.drop i).take m`. -/
theorem map_getD_range' (l : List α) (d : α) {i m : ℕ} (h : i + m ≤ l.length) :
    (range' i m).map (l.getD · d) = (l.drop i).take m := by
  refine ext_getElem (by simp only [length_map, length_range', length_take, length_drop]; omega)
    fun j hj _ ↦ ?_
  have hl : i + j < l.length := by
    rw [length_map, length_range'] at hj
    omega
  simp [getElem?_eq_getElem hl]

/-- Mapping over the prefix `l.take d` while keeping the remaining suffix `l.drop d` preserves
the length of `l`. -/
theorem length_map_take_append_drop (f : α → α) (d : ℕ) (l : List α) :
    ((l.take d).map f ++ l.drop d).length = l.length := by
  simp only [length_append, length_map, length_take, length_drop]
  omega

/-- A relation holds between the entries before each position of `l ++ [a]` and the entry there
exactly when it does so for `l` and holds between `l` and `a`. -/
theorem forall_take_getElem_append_singleton_iff {α : Type*} {P : List α → α → Prop} {l : List α}
    {a : α} :
    (∀ (i : ℕ) (hi : i < (l ++ [a]).length), P ((l ++ [a]).take i) (l ++ [a])[i]) ↔
      (∀ (i : ℕ) (hi : i < l.length), P (l.take i) l[i]) ∧ P l a := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨h, ha⟩ i hi ↦ ?_⟩
  · have := h i (by rw [length_append]; omega)
    rwa [take_append_of_le_length hi.le, getElem_append_left hi] at this
  · have := h l.length (by simp)
    rwa [take_left, getElem_concat_length rfl] at this
  · rcases (Nat.lt_succ_iff.1 (by simpa using hi)).lt_or_eq with hlt | rfl
    · rw [take_append_of_le_length hlt.le, getElem_append_left hlt]
      exact h i hlt
    · rwa [take_left, getElem_concat_length rfl]

/-- If `P (l.take k) l[k]` holds at every position `k` of `l`, the same holds for every prefix
`l.take n` of `l`. -/
theorem forall_take_getElem_take {P : List α → α → Prop} {l : List α}
    (h : ∀ k (hk : k < l.length), P (l.take k) l[k]) (n : ℕ) :
    ∀ k (hk : k < (l.take n).length), P ((l.take n).take k) (l.take n)[k] := by
  intro k hk
  simp only [length_take, lt_min_iff] at hk
  simpa only [take_take, min_eq_left hk.1.le, getElem_take] using h k hk.2

/-- For every function `f` from lists to entries and every length `n` there is a list of length
`n` in which each entry is the value of `f` at the list of the earlier entries. -/
theorem exists_length_eq_forall_getElem_eq (f : List α → α) (n : ℕ) :
    ∃ p : List α, p.length = n ∧ ∀ i (hi : i < p.length), p[i] = f (p.take i) := by
  induction n with
  | zero => exact ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨p, hp, hf⟩ := ih
    exact ⟨p ++ [f p], by simp [hp],
      (forall_take_getElem_append_singleton_iff (P := fun l x ↦ x = f l)).2 ⟨hf, rfl⟩⟩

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

/-- If `p` holds of an entry whenever it holds of a later one, the entry at position `k` satisfies
`p` exactly when more than `k` entries do. -/
theorem lt_countP_iff_getElem {l : List α} {p : α → Bool}
    (h : l.Pairwise fun a b ↦ p b → p a) {k : ℕ} (hk : k < l.length) :
    k < l.countP p ↔ p l[k] := by
  have hc := countP_ofFn l.get p
  rw [ofFn_get] at hc
  rw [hc]
  exact Fin.lt_card_filter_univ_iff_apply_of_imp (j := ⟨k, hk⟩) (fun i ↦ p (l.get i))
    fun i j hji hp ↦ hji.eq_or_lt.elim (· ▸ hp) fun hlt ↦ h.rel_get_of_lt hlt hp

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

/-- The letters of `s ++ [a]` form a sublist of `l` exactly when `a` occurs in `l` at a position
such that `s` is a sublist of the letters before it. -/
theorem append_singleton_sublist_iff {s l : List α} {a : α} :
    s ++ [a] <+ l ↔ ∃ (i : ℕ) (h : i < l.length), l[i] = a ∧ s <+ l.take i := by
  rw [append_sublist_iff]
  constructor
  · rintro ⟨u, v, rfl, hs, hv⟩
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem (singleton_sublist.mp hv)
    exact ⟨u.length + j, by simpa using hj, by simp,
      by rw [take_length_add_append]; exact hs.trans (sublist_append_left u _)⟩
  · rintro ⟨i, h, rfl, hs⟩
    exact ⟨l.take i, l.drop i, (take_append_drop i l).symm, hs,
      singleton_sublist.mpr (by rw [drop_eq_getElem_cons h]; exact mem_cons_self)⟩

end List
