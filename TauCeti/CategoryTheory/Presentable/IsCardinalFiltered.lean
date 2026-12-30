/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered

/-!
# Cardinal filtered preorders

For a regular cardinal `κ`, a preorder `J` is a `κ`-filtered category exactly when every subset
of `J` with fewer than `κ` elements is bounded above
(`CategoryTheory.isCardinalFiltered_preorder_iff`): a cocone on a diagram in `J` is an upper bound
of its objects. This complements Mathlib's
`CategoryTheory.isCardinalFiltered_preorder`, which gives one direction for preorders in the
universe of `κ`; it is the comparison through which `κ`-filtered simplicial sets and `κ`-filtered
colimits in nerves of preorders are compared with Mathlib's `κ`-filtered categories.

A `κ`-filtered preorder also contains chains of any length less than `κ`, and images of other small
well-founded partially ordered sets, with a prescribed relation between their members
(`CategoryTheory.IsCardinalFiltered.exists_monotone_forall_lt`). Together with
the final functor from a `κ`-filtered partially ordered set to a given `κ`-filtered category
(`CategoryTheory.IsCardinalFiltered.exists_cardinal_directed` in Mathlib), this gives chains in
`κ`-filtered categories without a recursion on functors.

## References

* J. Adámek and J. Rosický, *Locally presentable and accessible categories*, Chapter 1.
-/

public section

universe w u

namespace CategoryTheory

/-- For a regular cardinal `κ`, a preorder is `κ`-filtered exactly when every subset with fewer
than `κ` elements is bounded above. -/
lemma isCardinalFiltered_preorder_iff (J : Type u) [Preorder J] (κ : Cardinal.{w})
    [Fact κ.IsRegular] :
    IsCardinalFiltered J κ ↔ ∀ s : Set J, HasCardinalLT s κ → BddAbove s := by
  refine ⟨fun _ s hs ↦ ⟨IsCardinalFiltered.max (fun x : s ↦ x.val) hs, fun x hx ↦
    (IsCardinalFiltered.toMax (fun x : s ↦ x.val) hs ⟨x, hx⟩).le⟩, fun h ↦ ⟨fun {A _} F hA ↦ ?_⟩⟩
  -- The objects of a diagram with fewer than `κ` arrows form a set with fewer than `κ` elements.
  obtain ⟨j, hj⟩ := h (Set.range F.obj)
    ((hasCardinalLT_of_hasCardinalLT_arrow hA).of_surjective _ Set.rangeFactorization_surjective)
  exact ⟨Preorder.coconeOfUpperBound F hj⟩

/-- Let `α` be a `κ`-filtered preorder and let `r` be a relation on `α` such that every element `a`
has some `b` with `r a b`, and such that `r a b` and `b ≤ c` imply `r a c`. Then for every element
`a₀` and every well-founded partially ordered set `Λ` with fewer than `κ` elements there is a
monotone map `f` from `Λ` to `α` with values above `a₀` such that `r (f i) (f j)` for all
`i < j`. -/
theorem IsCardinalFiltered.exists_monotone_forall_lt {α : Type*} [Preorder α] (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalFiltered α κ] {r : α → α → Prop} (hr : ∀ a, ∃ b, r a b)
    (hr' : ∀ ⦃a b c⦄, r a b → b ≤ c → r a c) (a₀ : α)
    (Λ : Type*) [PartialOrder Λ] [WellFoundedLT Λ] (hΛ : HasCardinalLT Λ κ) :
    ∃ f : Λ → α, Monotone f ∧ (∀ i, a₀ ≤ f i) ∧ ∀ ⦃i j⦄, i < j → r (f i) (f j) := by
  choose s hs using hr
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  -- The value at `j` is above `a₀`, all earlier values `f i` and all `s (f i)`.
  have step (j : Λ) (f : ∀ i, i < j → α) :
      ∃ b, a₀ ≤ b ∧ ∀ i hi, f i hi ≤ b ∧ s (f i hi) ≤ b := by
    have hj : HasCardinalLT {i // i < j} κ := hΛ.of_injective _ Subtype.val_injective
    have h := IsCardinalFiltered.toMax (κ := κ)
      (Sum.elim (fun _ : Unit ↦ a₀)
        (Sum.elim (fun i : {i // i < j} ↦ f i.val i.property) fun i : {i // i < j} ↦
          s (f i.val i.property)))
      ((hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨hasCardinalLT_of_finite _ _ hκ,
        (hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨hj, hj⟩⟩)
    exact ⟨_, leOfHom (h (.inl ())), fun i hi ↦
      ⟨leOfHom (h (.inr (.inl ⟨i, hi⟩))), leOfHom (h (.inr (.inr ⟨i, hi⟩)))⟩⟩
  choose b hb₀ hb using step
  let f : Λ → α := wellFounded_lt.fix b
  have hf (j : Λ) : f j = b j fun i _ ↦ f i := wellFounded_lt.fix_eq b j
  have hfb {i j : Λ} (hij : i < j) : f i ≤ f j ∧ s (f i) ≤ f j := by
    rw [hf j]
    exact hb j (fun i _ ↦ f i) i hij
  exact ⟨f, monotone_iff_forall_lt.2 fun _ _ hij ↦ (hfb hij).1, fun i ↦ hf i ▸ hb₀ i _,
    fun i _ hij ↦ hr' (hs (f i)) (hfb hij).2⟩

end CategoryTheory
