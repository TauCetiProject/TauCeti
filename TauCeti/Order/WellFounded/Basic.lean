/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFounded

/-!
# Choices by well-founded recursion

A function can be built one point at a time along a well-founded relation `r`, when the
admissible values at a point only depend on the values already chosen at its `r`-predecessors.
This is the existence statement behind such constructions, with the recursion itself hidden: it
runs along the transitive closure of `r`, so `r` need not be transitive.

Dually, a nonempty finite set has an element that is `r`-related to no element of the set, the
starting point of a descent that removes such elements one at a time. For a transitive `r`, every
element is minimal or lies above a minimal element. On a finite type every strict total order is a
well-order.

Finite dependency sets along a well-founded relation have natural-number levels that are
strictly increasing along each dependency.

## Main results

* `WellFounded.exists_nat_level_of_finset`: finite dependency sets along a well-founded
  relation have natural-number levels strictly increasing along dependencies.
* `WellFounded.exists_forall_of_forall_exists`: if an admissible value exists at every point as
  soon as the values at its `r`-predecessors are admissible, then some function takes admissible
  values everywhere.
* `TauCeti.exists_forall_of_forall_exists_Iio`: the same along `<` on a type with `WellFoundedLT`,
  where the condition at `j` depends only on the values below `j`.
* `WellFounded.exists_mem_forall_not_rel`: a nonempty finite set has an element `a` with `r a b`
  for no `b` in the set.
* `WellFounded.exists_minimal_eq_or_rel`: for a transitive `r`, every element is `r`-minimal or
  lies above an `r`-minimal element.
* `Finite.isWellOrder`: a strict total order on a finite type is a well-order.
-/

public section

namespace WellFounded

universe u v

open Relation

/-- **Choices by well-founded recursion.** Let `V F x v` say that `v` is an admissible value at
`x`, in a type `X x`, for a dependent function `F`, depending only on the values of `F` at the
`r`-predecessors of `x`. If an admissible value exists at `x` as soon as `F` takes admissible
values at all `r`-predecessors of `x`, then some function takes admissible values everywhere. -/
theorem exists_forall_of_forall_exists {α : Type u} {X : α → Sort v} [∀ x, Nonempty (X x)]
    {r : α → α → Prop} (hr : WellFounded r) (V : (∀ x, X x) → ∀ x, X x → Prop)
    (hV : ∀ ⦃x v⦄ ⦃F F' : ∀ x, X x⦄, (∀ y, r y x → F y = F' y) → V F x v → V F' x v)
    (hex : ∀ x (F : ∀ x, X x), (∀ y, r y x → V F y (F y)) → ∃ v, V F x v) :
    ∃ G : ∀ x, X x, ∀ x, V G x (G x) := by
  classical
  -- Recurse along the transitive closure, extending the earlier values arbitrarily.
  let F (x : α) (IH : ∀ y, TransGen r y x → X y) : ∀ y, X y := fun y ↦
    if hy : TransGen r y x then IH y hy else Classical.arbitrary (X y)
  let step (x : α) (IH : ∀ y, TransGen r y x → X y) : X x :=
    if hc : ∀ y, r y x → V (F x IH) y (F x IH y) then (hex x _ hc).choose
    else Classical.arbitrary (X x)
  refine ⟨hr.transGen.fix step, fun x ↦ hr.transGen.induction
    (C := fun x ↦ V (hr.transGen.fix step) x (hr.transGen.fix step x)) x fun x ih ↦ ?_⟩
  have hF : ∀ y, TransGen r y x →
      F x (fun y _ ↦ hr.transGen.fix step y) y = hr.transGen.fix step y :=
    fun y hy ↦ dite_eq_left hy
  have hc : ∀ y, r y x → V (F x fun y _ ↦ hr.transGen.fix step y) y
      (F x (fun y _ ↦ hr.transGen.fix step y) y) := fun y hy ↦ by
    rw [hF y (.single hy)]
    exact hV (fun z hz ↦ (hF z (.head hz (.single hy))).symm) (ih y (.single hy))
  rw [hr.transGen.fix_eq step x]
  dsimp only [step]
  rw [dite_eq_left hc]
  exact hV (fun y hy ↦ hF y (.single hy)) (hex x _ hc).choose_spec

/-- **Maximal elements for a well-founded relation.** A nonempty finite set contains an element `a`
that is related to no element of the set: `r a b` fails for every `b` in it. This is the converse
direction of `WellFounded.has_min`, and it needs finiteness: on `ℕ` with `<`, the whole set has no
such element. -/
theorem exists_mem_forall_not_rel {α : Type u} {r : α → α → Prop} (hr : WellFounded r)
    {s : Set α} (hs : s.Finite) (hne : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, ¬r a b := by
  -- On the finite set `s`, the converse of the transitive closure of `r` is a strict order,
  -- hence well-founded, and a minimal element for it is related to nothing in `s`.
  have := hs.to_subtype
  let rel : s → s → Prop := fun a b ↦ TransGen r b.val a.val
  have : IsTrans s rel := ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  have : Std.Irrefl rel := ⟨fun a ↦ hr.transGen.irrefl.irrefl a.val⟩
  obtain ⟨a, -, ha⟩ := (Finite.wellFounded_of_trans_of_irrefl rel).has_min Set.univ
    ⟨⟨hne.some, hne.some_mem⟩, Set.mem_univ _⟩
  exact ⟨a.val, a.property, fun b hb hab ↦ ha ⟨b, hb⟩ (Set.mem_univ _) (.single hab)⟩

/-- **Minimal elements below a given one.** For a transitive well-founded relation `r`, every
element `a` is `r`-minimal or lies above an `r`-minimal element `b`, that is `r b a`.
Transitivity is needed: if `r` on `Fin 3` relates only `0` to `1` and `1` to `2`, the only
`r`-minimal element `0` is neither `2` nor related to `2`. -/
theorem exists_minimal_eq_or_rel {α : Type u} {r : α → α → Prop} (hr : WellFounded r)
    (htrans : ∀ {a b c}, r a b → r b c → r a c) (a : α) :
    ∃ b, (∀ c, ¬r c b) ∧ (b = a ∨ r b a) := by
  obtain ⟨b, hb, hmin⟩ := hr.has_min {b | b = a ∨ r b a} ⟨a, .inl rfl⟩
  refine ⟨b, fun c h ↦ hmin c ?_ h, hb⟩
  rcases hb with rfl | hb
  exacts [.inr h, .inr (htrans h hb)]

/-- Finite dependency sets below each index in a well-founded relation have natural-number
levels strictly increasing along every dependency. -/
theorem exists_nat_level_of_finset {ι : Type*} {r : ι → ι → Prop}
    (hr : WellFounded r)
    (D : ι → Finset ι) (hD : ∀ i j, j ∈ D i → r j i) :
    ∃ level : ι → ℕ, ∀ i j, j ∈ D i → level j < level i := by
  classical
  let level : ι → ℕ := hr.fix fun i rec ↦
    (D i).attach.sup fun j ↦ rec j.val (hD i j.val j.property) + 1
  have hlevel (i : ι) : level i = (D i).attach.sup (fun j ↦ level j.val + 1) :=
    hr.fix_eq _ i
  refine ⟨level, fun i j hj ↦ ?_⟩
  rw [hlevel i]
  exact lt_of_lt_of_le (Nat.lt_succ_self (level j))
    (Finset.le_sup (f := fun j : {j // j ∈ D i} ↦ level j.val + 1)
      (Finset.mem_attach _ ⟨j, hj⟩))

end WellFounded

namespace TauCeti

/-- **Choices along a well-founded order.** If, whenever values have been chosen at all indices
below `j` satisfying `P`, a value at `j` satisfying `P` exists, then a function satisfying `P`
at every index exists. Here `P j f x` may depend only on the earlier values `f`. -/
theorem exists_forall_of_forall_exists_Iio {J X : Type*} [Preorder J] [WellFoundedLT J]
    [Nonempty X] (P : ∀ j : J, (Set.Iio j → X) → X → Prop)
    (h_step : ∀ (f : J → X) (j : J), (∀ i : J, i < j → P i (fun k : Set.Iio i ↦ f k) (f i)) →
      ∃ x : X, P j (fun k : Set.Iio j ↦ f k) x) :
    ∃ f : J → X, ∀ j : J, P j (fun i : Set.Iio j ↦ f i) (f j) :=
  wellFounded_lt.exists_forall_of_forall_exists (X := fun _ ↦ X) (fun f j ↦ P j fun i ↦ f i)
    (fun j v _ _ h ↦ (congrArg (P j · v) (funext fun i ↦ h i.val i.property)).mp)
    fun j f ↦ h_step f j

end TauCeti

namespace Finite

/-- A strict total order on a finite type is a well-order. This is not an instance, since
`IsWellOrder` already gives `IsStrictTotalOrder` and the two would loop. -/
theorem isWellOrder {α : Type*} [Finite α] (r : α → α → Prop) [IsStrictTotalOrder α r] :
    IsWellOrder α r where
  wf := wellFounded_of_trans_of_irrefl r

end Finite
