/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Bounds.OrderIso
public import Mathlib.Order.Completion
public import Mathlib.Order.Interval.Set.OrderIso
public import TauCeti.Order.Bounds.OrderEmbedding

/-!
# Complete lattices as Dedekind completions of join- and meet-dense parts

Mathlib's `DedekindCut β` is the Dedekind–MacNeille completion of a preorder `β`, and
`DedekindCut.factorEmbedding f : DedekindCut β ↪o α` extends an order embedding `f : β ↪o α` into
a complete lattice by sending a cut to the supremum of the image of its left side. This file
shows that when the values of `f` are *join-dense* and *meet-dense* in `α`, every `x : α` being
the supremum of the values of `f` below it and the infimum of those above it, this extension is an
order isomorphism. This is the universal characterisation of the Dedekind–MacNeille completion;
Mathlib's `DedekindCut.principalIso` is the case `f = id`. The cut corresponding to `x : α` has
on its left the `y` with `f y ≤ x`. Join-density and meet-density are also necessary for the
extension to be surjective.

In a complete *linear* order the values of `f` are join-dense and meet-dense as soon as they are
*order-dense*, every interval `(a, b)` with `a < b` containing some `f y`: a complete linear order
is the Dedekind completion of each of its order-dense subsets. If the complete linear order is
densely ordered, the order-dense subsets are the only ones of which it is the completion.

Together with the functoriality of the completion under order isomorphisms, this gives the
extension principle used to identify complete linear orders: an order isomorphism between
order-dense parts of two complete linear orders extends uniquely to an order isomorphism of the
orders. This is what turns an isomorphism of countable order-dense subsets, as supplied by
Cantor's back-and-forth theorem `Order.iso_of_countable_dense`, into an isomorphism of the
complete linear orders containing them.

Order-density is not the topological `Dense`: it also forbids gaps `a < b` with nothing in
between, so a linear order with an order-dense subset is densely ordered. For `{0, 1}` inside
`Set.Icc (0 : ℝ) 1` the values are neither order-dense nor join-dense, the completion
`DedekindCut {0, 1}` has two elements, and the statements fail; this is checked in
`TauCeti.Examples.Order.Completion`.

A cut may have an empty side. This happens for the least cut of an order without a least element
and for the greatest cut of an order without a greatest element, and for no other cut: the
completion adds the missing ends.

The results apply to a linear order in which every set has a least upper bound but for which no
lattice structure has been built, through `TauCeti.completeLinearOrderOfIsLUB`.

## Main definitions and results

* `DedekindCut.map`: an order isomorphism `α ≃o β` of preorders induces one of their Dedekind
  completions, with `DedekindCut.map_principal`.
* `DedekindCut.left_eq_empty_iff`, `DedekindCut.right_eq_empty_iff`: the cuts with an empty side.
* `DedekindCut.factorIso`: for an order embedding `f : β ↪o α` into a complete lattice with
  join-dense and meet-dense values, `DedekindCut.factorEmbedding f` as an order isomorphism.
* `DedekindCut.surjective_factorEmbedding`: the corresponding surjectivity statement, and
  `DedekindCut.surjective_factorEmbedding_of_forall_lt` for order-dense values in a complete
  linear order.
* `DedekindCut.surjective_factorEmbedding_iff`: join-density and meet-density are necessary;
  `DedekindCut.surjective_factorEmbedding_iff_forall_lt`: so is order-density in a densely ordered
  complete linear order.
* `TauCeti.existsUnique_orderIso_comp_eq_comp`: an order isomorphism `ι : γ ≃o δ` between
  partial orders embedded join- and meet-densely in complete lattices `α` and `β` extends uniquely
  to an order isomorphism `α ≃o β`; `TauCeti.existsUnique_orderIso_extending` is the form for
  order-dense subsets of complete linear orders.

## References

* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, Chapter 7 (the Dedekind–MacNeille completion).
* The inverse of `DedekindCut.factorIso` is built as in Mathlib's `EReal.dedekindCutOrderIso`
  (`Mathlib/Data/EReal/DedekindCut.lean`, by Eric Paul and Violeta Hernández Palacios), which is
  the case of the rationals inside the extended reals.
-/

public section

open Set Function

namespace DedekindCut

variable {α β γ : Type*}

section Map

variable [Preorder α] [Preorder β] [Preorder γ]

/-- An order isomorphism of preorders induces an order isomorphism of their Dedekind completions:
both sides of a cut are carried to their images. -/
def map (e : α ≃o β) : DedekindCut α ≃o DedekindCut β where
  toFun A := ⟨e '' A.left, e '' A.right, by simp [e.upperBounds_image],
    by simp [e.lowerBounds_image]⟩
  invFun B := ⟨e.symm '' B.left, e.symm '' B.right, by simp [e.symm.upperBounds_image],
    by simp [e.symm.lowerBounds_image]⟩
  left_inv A := ext <| e.symm_image_image A.left
  right_inv B := ext <| e.image_symm_image B.left
  map_rel_iff' {A B} := by
    rw [← left_subset_left_iff, ← left_subset_left_iff]
    exact image_subset_image_iff e.injective

@[simp]
theorem left_map (e : α ≃o β) (A : DedekindCut α) : (map e A).left = e '' A.left :=
  (rfl)

@[simp]
theorem right_map (e : α ≃o β) (A : DedekindCut α) : (map e A).right = e '' A.right :=
  (rfl)

@[simp]
theorem symm_map (e : α ≃o β) : (map e).symm = map e.symm :=
  (rfl)

@[simp]
theorem map_principal (e : α ≃o β) (a : α) : map e (principal a) = principal (e a) :=
  ext <| e.image_Iic a

@[simp]
theorem map_refl : map (OrderIso.refl α) = OrderIso.refl _ := by
  ext A : 3
  simp

@[simp]
theorem map_map (e₁ : α ≃o β) (e₂ : β ≃o γ) (A : DedekindCut α) :
    map e₂ (map e₁ A) = map (e₁.trans e₂) A := by
  ext : 1
  simp [image_image]

end Map

section Ends

variable [Preorder α]

/-- The principal cut at `a` is the least cut exactly when `a` is a least element. -/
@[simp]
theorem principal_eq_bot_iff {a : α} : principal a = ⊥ ↔ IsBot a := by
  rw [← le_bot_iff, principal_le_iff, ← lowerBounds_right]
  simp [IsBot, mem_lowerBounds]

/-- The principal cut at `a` is the greatest cut exactly when `a` is a greatest element. -/
@[simp]
theorem principal_eq_top_iff {a : α} : principal a = ⊤ ↔ IsTop a := by
  rw [← top_le_iff, le_principal_iff, ← upperBounds_left]
  simp [IsTop, mem_upperBounds]

/-- The left side of a cut is empty exactly when the cut is the least one and the order has no
least element. -/
theorem left_eq_empty_iff {A : DedekindCut α} : A.left = ∅ ↔ A = ⊥ ∧ NoBotOrder α := by
  have h (hA : A.left = ∅) : A = ⊥ := le_bot_iff.1 <| left_subset_left_iff.1 <| by simp [hA]
  refine ⟨fun hA ↦ ⟨h hA, noBotOrder_iff.2 fun a ha ↦ ?_⟩, ?_⟩
  · simpa [hA] using principal_le_iff.1 (principal_eq_bot_iff.2 ha ▸ bot_le : principal a ≤ A)
  · rintro ⟨rfl, _⟩
    exact eq_empty_of_forall_notMem fun a ha ↦
      not_isBot a (principal_eq_bot_iff.1 (le_bot_iff.1 (principal_le_iff.2 ha)))

/-- The right side of a cut is empty exactly when the cut is the greatest one and the order has no
greatest element. -/
theorem right_eq_empty_iff {A : DedekindCut α} : A.right = ∅ ↔ A = ⊤ ∧ NoTopOrder α := by
  have h (hA : A.right = ∅) : A = ⊤ := top_le_iff.1 <| right_subset_right_iff.1 <| by simp [hA]
  refine ⟨fun hA ↦ ⟨h hA, noTopOrder_iff.2 fun a ha ↦ ?_⟩, ?_⟩
  · simpa [hA] using le_principal_iff.1 (principal_eq_top_iff.2 ha ▸ le_top : A ≤ principal a)
  · rintro ⟨rfl, _⟩
    exact eq_empty_of_forall_notMem fun a ha ↦
      not_isTop a (principal_eq_top_iff.1 (top_le_iff.1 (le_principal_iff.2 ha)))

end Ends

section CompleteLattice

variable [CompleteLattice α] [PartialOrder β]

/-- If the values of an order embedding `f : β ↪o α` into a complete lattice are join-dense and
meet-dense, every `x : α` being the supremum of the values of `f` below it and the infimum of
those above it, then `DedekindCut.factorEmbedding f` is an order isomorphism
`DedekindCut β ≃o α`. The cut corresponding to `x : α` has on its left the `y` with `f y ≤ x` and
on its right the `y` with `x ≤ f y`. -/
noncomputable def factorIso (f : β ↪o α) (hjoin : ∀ x, sSup (f '' {y | f y ≤ x}) = x)
    (hmeet : ∀ x, sInf (f '' {y | x ≤ f y}) = x) : DedekindCut β ≃o α where
  toFun := factorEmbedding f
  invFun x :=
    { extent := {y | f y ≤ x}
      intent := {y | x ≤ f y}
      upperPolar_extent := upperPolar_le.trans
        (f.upperBounds_setOfPred_apply_le <| isLUB_iff_sSup_eq.2 (hjoin x))
      lowerPolar_intent := lowerPolar_le.trans
        (f.lowerBounds_setOfPred_le_apply <| isGLB_iff_sInf_eq.2 (hmeet x)) }
  left_inv A := by
    ext y
    simp only [left_mk, mem_ofPred_eq]
    rw [← factorEmbedding_principal f y, (factorEmbedding f).le_iff_le, principal_le_iff]
  right_inv x := (factorEmbedding_apply f _).trans (hjoin x)
  map_rel_iff' := (factorEmbedding f).le_iff_le

variable (f : β ↪o α) {hjoin : ∀ x, sSup (f '' {y | f y ≤ x}) = x}
  {hmeet : ∀ x, sInf (f '' {y | x ≤ f y}) = x}

@[simp]
theorem factorIso_apply (A : DedekindCut β) :
    factorIso f hjoin hmeet A = factorEmbedding f A :=
  (rfl)

theorem factorIso_principal (y : β) : factorIso f hjoin hmeet (principal y) = f y :=
  factorEmbedding_principal f y

@[simp]
theorem left_factorIso_symm_apply (x : α) :
    ((factorIso f hjoin hmeet).symm x).left = {y | f y ≤ x} :=
  (rfl)

@[simp]
theorem right_factorIso_symm_apply (x : α) :
    ((factorIso f hjoin hmeet).symm x).right = {y | x ≤ f y} :=
  (rfl)

@[simp]
theorem factorIso_symm_apply_eq_principal (y : β) :
    (factorIso f hjoin hmeet).symm (f y) = principal y := by
  rw [OrderIso.symm_apply_eq, factorIso_principal]

/-- A complete lattice is the Dedekind completion of each join-dense and meet-dense part: if
every element of `α` is both the supremum of the values of `f : β ↪o α` below it and the infimum
of those above it, then every element of `α` is the supremum of the image of the left side of a
cut of `β`. -/
theorem surjective_factorEmbedding (hjoin : ∀ x, sSup (f '' {y | f y ≤ x}) = x)
    (hmeet : ∀ x, sInf (f '' {y | x ≤ f y}) = x) : Surjective (factorEmbedding f) :=
  (factorIso f hjoin hmeet).surjective

/-- A complete lattice `α` is the Dedekind completion of the part given by `f : β ↪o α` exactly
when that part is join-dense and meet-dense, every element of `α` being both the supremum of the
values of `f` below it and the infimum of those above it. -/
theorem surjective_factorEmbedding_iff : Surjective (factorEmbedding f) ↔
    (∀ x, sSup (f '' {y | f y ≤ x}) = x) ∧ ∀ x, sInf (f '' {y | x ≤ f y}) = x := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun h ↦ surjective_factorEmbedding f h.1 h.2⟩
  · obtain ⟨A, rfl⟩ := h x
    refine le_antisymm (sSup_le <| forall_mem_image.2 fun y hy ↦ hy) ?_
    rw [factorEmbedding_apply]
    exact sSup_le_sSup <| image_mono fun y hy ↦ le_sSup (mem_image_of_mem f hy)
  · refine le_antisymm ?_ (le_sInf <| forall_mem_image.2 fun y hy ↦ hy)
    -- The infimum is itself the value at a cut `B`, and every `y` to the right of `A` is to the
    -- right of `B`.
    obtain ⟨A, rfl⟩ := h x
    obtain ⟨B, hB⟩ := h (sInf (f '' {y | factorEmbedding f A ≤ f y}))
    rw [← hB, (factorEmbedding f).le_iff_le, ← right_subset_right_iff]
    intro y hy
    rw [← le_principal_iff, ← (factorEmbedding f).le_iff_le, factorEmbedding_principal] at hy ⊢
    exact hB.trans_le (sInf_le (mem_image_of_mem f hy))

end CompleteLattice

section CompleteLinearOrder

variable [CompleteLinearOrder α] [PartialOrder β]

/-- A complete linear order is the Dedekind completion of each order-dense subset: if the values
of `f : β ↪o α` are order-dense in the complete linear order `α`, every interval `(a, b)` with
`a < b` containing some `f y`, then every element of `α` is the supremum of the image of the left
side of a cut of `β`. -/
theorem surjective_factorEmbedding_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) : Surjective (factorEmbedding f) :=
  surjective_factorEmbedding f (f.sSup_image_setOfPred_apply_le_of_forall_lt hf)
    (f.sInf_image_setOfPred_le_apply_of_forall_lt hf)

/-- A densely ordered complete linear order `α` is the Dedekind completion of the part given by
`f : β ↪o α` exactly when that part is order-dense, every interval `(a, b)` with `a < b`
containing some `f y`. -/
theorem surjective_factorEmbedding_iff_forall_lt [DenselyOrdered α] (f : β ↪o α) :
    Surjective (factorEmbedding f) ↔ ∀ a b, a < b → ∃ y, a < f y ∧ f y < b := by
  refine ⟨fun h a b hab ↦ ?_, surjective_factorEmbedding_of_forall_lt f⟩
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  rw [← ((surjective_factorEmbedding_iff f).1 h).1 c, lt_sSup_iff] at hac
  obtain ⟨_, ⟨y, hy, rfl⟩, hay⟩ := hac
  exact ⟨y, hay, hy.trans_lt hcb⟩

end CompleteLinearOrder

end DedekindCut

namespace TauCeti

open DedekindCut

variable {α β γ δ : Type*}

section Extension

variable [CompleteLattice α] [CompleteLattice β] [PartialOrder γ] [PartialOrder δ]

/-- **Extension of order isomorphisms from join- and meet-dense parts.** Let `f : γ ↪o α` and
`g : δ ↪o β` be order embeddings into complete lattices whose values are join-dense and
meet-dense. Then every order isomorphism `ι : γ ≃o δ` extends uniquely to an order isomorphism
`F : α ≃o β` with `F ∘ f = g ∘ ι`. -/
theorem existsUnique_orderIso_comp_eq_comp {f : γ ↪o α} {g : δ ↪o β}
    (hfjoin : ∀ x, sSup (f '' {c | f c ≤ x}) = x) (hfmeet : ∀ x, sInf (f '' {c | x ≤ f c}) = x)
    (hgjoin : ∀ x, sSup (g '' {d | g d ≤ x}) = x) (hgmeet : ∀ x, sInf (g '' {d | x ≤ g d}) = x)
    (ι : γ ≃o δ) : ∃! F : α ≃o β, ⇑F ∘ f = g ∘ ι := by
  -- An extension `F` sends `x`, the supremum of the `f c` below it, to the supremum of the
  -- corresponding `g (ι c)`, so it is determined by `ι`.
  have key (F : α ≃o β) (hF : ⇑F ∘ f = g ∘ ι) (x : α) :
      IsLUB ((g ∘ ι) '' {c | f c ≤ x}) (F x) := by
    have hx : IsLUB (f '' {c | f c ≤ x}) x := isLUB_iff_sSup_eq.2 (hfjoin x)
    rwa [← F.isLUB_image', ← image_comp, hF] at hx
  have hG : ⇑((factorIso f hfjoin hfmeet).symm.trans
      ((map ι).trans (factorIso g hgjoin hgmeet))) ∘ f = g ∘ ι := by
    ext c
    simp
  exact ⟨_, hG, fun F hF ↦ OrderIso.ext <| funext fun x ↦ (key F hF x).unique (key _ hG x)⟩

end Extension

section ExtensionLinear

variable [CompleteLinearOrder α] [CompleteLinearOrder β]

/-- **Extension of order isomorphisms from order-dense subsets.** If `D` and `E` are order-dense
subsets of complete linear orders `α` and `β`, every order isomorphism `ι : D ≃o E` extends
uniquely to an order isomorphism `α ≃o β`. -/
theorem existsUnique_orderIso_extending {D : Set α} {E : Set β}
    (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b) (hE : ∀ a b, a < b → ∃ e ∈ E, a < e ∧ e < b)
    (ι : D ≃o E) : ∃! F : α ≃o β, ∀ d : D, F d = ι d := by
  let f := OrderEmbedding.subtype (· ∈ D)
  let g := OrderEmbedding.subtype (· ∈ E)
  have hf : ∀ a b, a < b → ∃ d, a < f d ∧ f d < b := fun a b hab ↦
    let ⟨d, hd, had⟩ := hD a b hab; ⟨⟨d, hd⟩, had⟩
  have hg : ∀ a b, a < b → ∃ e, a < g e ∧ g e < b := fun a b hab ↦
    let ⟨e, he, hae⟩ := hE a b hab; ⟨⟨e, he⟩, hae⟩
  have h := existsUnique_orderIso_comp_eq_comp
    (f.sSup_image_setOfPred_apply_le_of_forall_lt hf)
    (f.sInf_image_setOfPred_le_apply_of_forall_lt hf)
    (g.sSup_image_setOfPred_apply_le_of_forall_lt hg)
    (g.sInf_image_setOfPred_le_apply_of_forall_lt hg) ι
  simpa [f, g, funext_iff] using h

end ExtensionLinear

end TauCeti
