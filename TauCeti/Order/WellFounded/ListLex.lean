/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Lex
public import Mathlib.Order.WellFoundedSet

/-!
# Well-founded sets of lists in the lexicographic order

The lexicographic order on `List α` is not well-founded, even for `α = Bool`: the lists
`[true]`, `[false, true]`, `[false, false, true]`, … strictly decrease. Two restrictions rule this
out together. If the lists of a set `S` have bounded length, and after every prefix the entries
that can follow it in a list of `S` form a well-founded set, then `S` is well-founded
(`List.isWF_of_length_le`). The admissible entries may depend on the prefix; this is how one
proves that an invariant whose entries are rational numbers with denominators bounded in terms of
the previous entries cannot decrease forever.

## Main results

* `List.isWF_of_forall_eq_nil_or_cons`: a set of lists, each empty or `a :: t` with `a` in a
  well-founded set `H` and `t` in a well-founded set `T a`, is well-founded.
* `List.isWF_of_length_le`: a set of lists of bounded length in which the possible next entries
  after each prefix form a well-founded set is well-founded.
-/

public section

namespace List

variable {α : Type*} [LinearOrder α]

/-- A set `S` of lists is well-founded for the lexicographic order when every element of `S` is
either empty or `a :: t` with `a` in a well-founded set `H` and `t` in a set `T a`, each `T a` with
`a ∈ H` being well-founded. -/
theorem isWF_of_forall_eq_nil_or_cons {S : Set (List α)} {H : Set α} {T : α → Set (List α)}
    (hH : H.IsWF) (hT : ∀ a ∈ H, (T a).IsWF)
    (hS : ∀ l ∈ S, l = [] ∨ ∃ a ∈ H, ∃ t ∈ T a, l = a :: t) : S.IsWF := by
  -- The pairs `(a, t)` with `a ∈ H` and `t ∈ T a` are well-founded for the lexicographic order of
  -- pairs, and on nonempty lists the lexicographic order is that order. (This argument was first
  -- written for the Kleene–Brouwer order, `List.wellFoundedOn_kbKey_of_forall_eq_cons`, which is
  -- now derived from this lemma.)
  let P : Set (α × List α) := {p | p.1 ∈ H ∧ p.2 ∈ T p.1}
  have hP : P.WellFoundedOn (Function.onFun (Prod.Lex (· < ·) (· < ·)) fun p => (p.1, p.2)) := by
    refine Set.WellFoundedOn.prod_lex_of_wellFoundedOn_fiber (f := Prod.fst) (g := Prod.snd)
      (Set.wellFoundedOn_image.mp (hH.mono ?_)) fun a => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.1
    · by_cases ha : a ∈ H
      · refine Set.wellFoundedOn_image.mp ((hT a ha).subset ?_)
        rintro _ ⟨p, ⟨hp, hpa⟩, rfl⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hpa
        exact hpa ▸ hp.2
      · refine (Set.wellFoundedOn_empty _).subset fun p ⟨hp, hpa⟩ => ha ?_
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hpa
        exact hpa ▸ hp.1
  have hcons : ((fun p : α × List α => p.1 :: p.2) '' P).IsWF := by
    refine Set.wellFoundedOn_image.mpr (hP.mono' fun p _ q _ hpq => ?_)
    simp only [Function.onFun, Prod.lex_iff] at hpq ⊢
    exact cons_lt_cons_iff.mp hpq
  refine ((Set.subsingleton_singleton (a := ([] : List α))).isWF.union hcons).mono fun l hl => ?_
  obtain rfl | ⟨a, ha, t, ht, rfl⟩ := hS l hl
  · exact Or.inl rfl
  · exact Or.inr ⟨(a, t), ⟨ha, ht⟩, rfl⟩

/-- **Well-foundedness of lists of bounded length.** A set `S` of lists of length at most `n` is
well-founded for the lexicographic order as soon as, for every list `p`, the entries `a` such
that `p ++ [a]` is a prefix of a list of `S` form a well-founded set. -/
theorem isWF_of_length_le {S : Set (List α)} (n : ℕ) (hlen : ∀ l ∈ S, l.length ≤ n)
    (hnext : ∀ p : List α, {a | ∃ l ∈ S, p ++ [a] <+: l}.IsWF) : S.IsWF := by
  induction n generalizing S with
  | zero =>
    refine Set.Subsingleton.isWF fun l hl l' hl' => ?_
    rw [eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen l hl)),
      eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen l' hl'))]
  | succ n ih =>
    refine isWF_of_forall_eq_nil_or_cons (hnext []) (T := fun a => {t | a :: t ∈ S})
      (fun a _ => ih (fun t ht => ?_) fun p => (hnext (a :: p)).mono ?_) fun l hl => ?_
    · simpa using hlen _ ht
    · rintro b ⟨t, ht, hpt⟩
      exact ⟨a :: t, ht, by simpa using hpt⟩
    · rcases l with _ | ⟨a, t⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ⟨a :: t, hl, by simp⟩, t, hl, rfl⟩

end List
