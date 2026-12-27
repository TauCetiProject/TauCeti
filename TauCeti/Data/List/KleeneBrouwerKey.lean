/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Lex
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.WithBot
public import TauCeti.Order.WellFounded.ListLex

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
  -- The sort keys of `S` are `↑a :: kbKey t` with `↑a` in the image of `H` and `kbKey t` in the
  -- image of `T a`, so they are well-founded for the lexicographic order.
  refine Set.wellFoundedOn_image.mp (isWF_of_forall_eq_nil_or_cons
    (H := (↑) '' H) (T := fun b => ⋃ a ∈ {a : α | (a : WithTop α) = b}, kbKey '' T a)
    (hH.isPWO.image_of_monotone WithTop.coe_mono).isWF ?_ ?_)
  · rintro _ ⟨a, ha, rfl⟩
    refine (Set.wellFoundedOn_image.mpr (hT a ha)).subset fun k hk => ?_
    obtain ⟨a', ha', hk⟩ := Set.mem_iUnion₂.mp hk
    exact WithTop.coe_inj.mp ha' ▸ hk
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨a, ha, t, ht, rfl⟩ := hS l hl
    exact Or.inr ⟨a, ⟨a, ha, rfl⟩, kbKey t, Set.mem_biUnion rfl ⟨t, ht, rfl⟩, rfl⟩

end List
