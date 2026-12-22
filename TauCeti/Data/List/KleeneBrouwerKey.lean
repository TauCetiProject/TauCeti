/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Lex
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.WithBot

/-!
# The Kleene–Brouwer sort key of a list

The sort key `List.kbKey l : List (WithTop α)` of a list `l` over `α` is `l` followed by `⊤`.
Comparing sort keys lexicographically orders `List α` as follows: at the first index where two
lists differ the smaller entry comes first, and a proper extension of a list comes before it, so
that `[]` is the largest list. On `List ℕ` this is the Kleene–Brouwer order
`Descriptive.KBLT`, and on `List ℚ` it is the invariant order of weighted resolution
(`TauCeti.WeightedResolution.Invariant`).

## Main definitions

* `List.kbKey`: the sort key of a list, its entries followed by `⊤`.

## Main results

* `List.kbKey_injective`: distinct lists have distinct sort keys.
* `List.kbKey_cons_lt_kbKey_cons_iff`: lists with a first entry compare first by that entry and
  then by their tails.
* `List.kbKey_lt_kbKey_nil_iff`: every nonempty list comes before `[]`.
* `List.wellFoundedOn_kbKey_of_forall_eq_cons`: a set of lists is well-founded for this order
  when its first entries lie in a well-founded set and, for each first entry, the tails lie in a
  set that is well-founded for this order.

## References

* Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Section 2.G.
-/

public section

namespace List

variable {α : Type*}

/-- The **Kleene–Brouwer sort key** of a list: its entries followed by `⊤`. -/
def kbKey (l : List α) : List (WithTop α) :=
  l.map (↑) ++ [⊤]

@[simp]
theorem kbKey_nil : kbKey ([] : List α) = [⊤] := (rfl)

@[simp]
theorem kbKey_cons (a : α) (l : List α) : kbKey (a :: l) = (a : WithTop α) :: kbKey l := (rfl)

theorem kbKey_injective : Function.Injective (kbKey (α := α)) := fun _ _ h =>
  (map_injective_iff.mpr WithTop.coe_injective) (append_cancel_right h)

@[simp]
theorem kbKey_inj {l l' : List α} : kbKey l = kbKey l' ↔ l = l' :=
  kbKey_injective.eq_iff

variable [LinearOrder α]

/-- Two lists with a first entry compare by their sort keys first by that entry, then by the sort
keys of their tails. -/
theorem kbKey_cons_lt_kbKey_cons_iff {a b : α} {l l' : List α} :
    kbKey (a :: l) < kbKey (b :: l') ↔ a < b ∨ a = b ∧ kbKey l < kbKey l' := by
  rw [kbKey_cons, kbKey_cons, cons_lt_cons_iff, WithTop.coe_lt_coe, WithTop.coe_inj]

/-- The sort key of `[]` is larger than that of any nonempty list. -/
theorem kbKey_lt_kbKey_nil_iff {l : List α} : kbKey l < kbKey [] ↔ l ≠ [] := by
  cases l with
  | nil => simp
  | cons a l => simp [cons_lt_cons_iff]

/-- The sort key of `[]` is the largest sort key. -/
theorem kbKey_le_kbKey_nil (l : List α) : kbKey l ≤ kbKey [] := by
  rcases eq_or_ne l [] with rfl | hl
  · exact le_rfl
  · exact (kbKey_lt_kbKey_nil_iff.mpr hl).le

/-- A set `S` of lists is well-founded for the order of sort keys when every element of `S` is
`a :: t` with `a` in a well-founded set `H` and `t` in a set `T a`, each `T a` with `a ∈ H` being
well-founded for the order of sort keys. -/
theorem wellFoundedOn_kbKey_of_forall_eq_cons {S : Set (List α)} {H : Set α}
    {T : α → Set (List α)} (hH : H.IsWF)
    (hT : ∀ a ∈ H, (T a).WellFoundedOn fun l l' => kbKey l < kbKey l')
    (hS : ∀ l ∈ S, ∃ a ∈ H, ∃ t ∈ T a, l = a :: t) :
    S.WellFoundedOn fun l l' => kbKey l < kbKey l' := by
  -- The pairs `(a, t)` with `a ∈ H` and `t ∈ T a` are well-founded for the lexicographic order
  -- of pairs, and on lists with a first entry the order of sort keys is that order.
  let P : Set (α × List α) := {p | p.1 ∈ H ∧ p.2 ∈ T p.1}
  have hP : P.WellFoundedOn (Function.onFun (Prod.Lex (· < ·) fun l l' => kbKey l < kbKey l')
      fun p => (p.1, p.2)) := by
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
  have hcons : ((fun p : α × List α => p.1 :: p.2) '' P).WellFoundedOn
      fun l l' => kbKey l < kbKey l' := by
    refine Set.wellFoundedOn_image.mpr (hP.mono' fun p _ q _ hpq => ?_)
    simp only [Function.onFun, Prod.lex_iff] at hpq ⊢
    exact kbKey_cons_lt_kbKey_cons_iff.mp hpq
  refine hcons.subset fun l hl => ?_
  obtain ⟨a, ha, t, ht, rfl⟩ := hS l hl
  exact ⟨(a, t), ⟨ha, ht⟩, rfl⟩

end List
