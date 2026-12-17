/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Bounds.OrderIso
public import Mathlib.Order.Completion
public import Mathlib.Order.Interval.Set.OrderIso

/-!
# Complete linear orders as Dedekind completions of order-dense subsets

Mathlib's `DedekindCut β` is the Dedekind–MacNeille completion of a preorder `β`, and
`DedekindCut.factorEmbedding f : DedekindCut β ↪o α` extends an order embedding `f : β ↪o α` into
a complete lattice by sending a cut to the supremum of the image of its left side. This file
shows that when `α` is a complete *linear* order and the values of `f` are *order-dense* in `α`,
meaning that every interval `(a, b)` with `a < b` contains some `f y`, this extension is an order
isomorphism: a complete linear order is the Dedekind completion of each of its order-dense
subsets. The cut corresponding to `x : α` has on its left the `y` with `f y ≤ x`.

Together with the functoriality of the completion under order isomorphisms, this gives the
extension principle used to identify complete linear orders: an order isomorphism between
order-dense parts of two complete linear orders extends uniquely to an order isomorphism of the
orders. This is what turns an isomorphism of countable order-dense subsets, as supplied by Cantor's
back-and-forth theorem `Order.iso_of_countable_dense`, into an isomorphism of the complete linear
orders containing them.

Order-density is not the topological `Dense`: it also forbids gaps `a < b` with nothing in
between, so a linear order with an order-dense subset is densely ordered. For `{0, 1}` inside
`Set.Icc (0 : ℝ) 1` the completion `DedekindCut {0, 1}` has two elements, and the statements fail.

The results apply to a linear order in which every set has a least upper bound but for which no
lattice structure has been built, through `TauCeti.completeLinearOrderOfIsLUB`.

## Main definitions and results

* `DedekindCut.map`: an order isomorphism `α ≃o β` of preorders induces one of their Dedekind
  completions, with `DedekindCut.map_principal`.
* `DedekindCut.factorIso`: for an order embedding `f : β ↪o α` into a complete linear order with
  order-dense values, `DedekindCut.factorEmbedding f` as an order isomorphism.
* `DedekindCut.surjective_factorEmbedding`: the corresponding surjectivity statement.
* `TauCeti.existsUnique_orderIso_comp_eq_comp`: an order isomorphism `ι : γ ≃o δ` between
  preorders embedded order-densely in complete linear orders `α` and `β` extends uniquely to an
  order isomorphism `α ≃o β`; `TauCeti.existsUnique_orderIso_extending` is the form for subsets.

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
theorem map_refl : map (OrderIso.refl α) = OrderIso.refl _ :=
  OrderIso.ext <| funext fun A ↦ ext <| image_id A.left

@[simp]
theorem map_map (e₁ : α ≃o β) (e₂ : β ≃o γ) (A : DedekindCut α) :
    map e₂ (map e₁ A) = map (e₁.trans e₂) A := by
  ext : 1
  simp [image_image]

end Map

section CompleteLinearOrder

variable [CompleteLinearOrder α] [PartialOrder β]

/-- If the values of `f` are order-dense, the upper bounds of `{y | f y ≤ x}` are exactly the `y`
with `x ≤ f y`. -/
private theorem upperBounds_setOf_le (f : β ↪o α) (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b)
    (x : α) : upperBounds {y | f y ≤ x} = {y | x ≤ f y} := by
  ext y
  simp only [mem_upperBounds, mem_ofPred_eq]
  refine ⟨fun h ↦ le_of_not_gt fun hyx ↦ ?_, fun h z hz ↦ f.le_iff_le.1 (hz.trans h)⟩
  obtain ⟨z, hyz, hzx⟩ := hf _ _ hyx
  exact (f.le_iff_le.2 (h z hzx.le)).not_gt hyz

/-- The dual of `upperBounds_setOf_le`: if the values of `f` are order-dense, the lower bounds of
`{y | x ≤ f y}` are exactly the `y` with `f y ≤ x`. -/
private theorem lowerBounds_setOf_le (f : β ↪o α) (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b)
    (x : α) : lowerBounds {y | x ≤ f y} = {y | f y ≤ x} :=
  upperBounds_setOf_le (α := αᵒᵈ) (β := βᵒᵈ) f.dual
    (fun a b hab ↦ let ⟨y, hby, hya⟩ := hf b a hab; ⟨y, hya, hby⟩) x

/-- If the values of an order embedding `f : β ↪o α` into a complete linear order are order-dense,
every interval `(a, b)` with `a < b` containing some `f y`, then `DedekindCut.factorEmbedding f`
is an order isomorphism `DedekindCut β ≃o α`. The cut corresponding to `x : α` has on its left
the `y` with `f y ≤ x` and on its right the `y` with `x ≤ f y`. -/
noncomputable def factorIso (f : β ↪o α) (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) :
    DedekindCut β ≃o α where
  toFun := factorEmbedding f
  invFun x :=
    { extent := {y | f y ≤ x}
      intent := {y | x ≤ f y}
      upperPolar_extent := upperBounds_setOf_le f hf x
      lowerPolar_intent := lowerBounds_setOf_le f hf x }
  left_inv A := by
    ext y
    change f y ≤ factorEmbedding f A ↔ y ∈ A.left
    rw [← factorEmbedding_principal f y, (factorEmbedding f).le_iff_le, principal_le_iff]
  right_inv x := by
    rw [factorEmbedding_apply]
    refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun c hc ↦ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact hy
    · obtain ⟨y, hcy, hyx⟩ := hf c x hc
      exact hcy.trans_le (le_sSup ⟨y, hyx.le, rfl⟩)
  map_rel_iff' := (factorEmbedding f).le_iff_le

variable (f : β ↪o α) {hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b}

theorem factorIso_apply (A : DedekindCut β) : factorIso f hf A = factorEmbedding f A :=
  (rfl)

@[simp]
theorem factorIso_principal (y : β) : factorIso f hf (principal y) = f y :=
  factorEmbedding_principal f y

@[simp]
theorem left_factorIso_symm_apply (x : α) : ((factorIso f hf).symm x).left = {y | f y ≤ x} :=
  (rfl)

@[simp]
theorem right_factorIso_symm_apply (x : α) : ((factorIso f hf).symm x).right = {y | x ≤ f y} :=
  (rfl)

@[simp]
theorem factorIso_symm_apply_eq_principal (y : β) : (factorIso f hf).symm (f y) = principal y := by
  rw [OrderIso.symm_apply_eq, factorIso_principal]

/-- A complete linear order is the Dedekind completion of each order-dense subset: if the values
of `f : β ↪o α` are order-dense in the complete linear order `α`, then every element of `α` is the
supremum of the image of the left side of a cut of `β`. -/
theorem surjective_factorEmbedding (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) :
    Surjective (factorEmbedding f) :=
  (factorIso f hf).surjective

end CompleteLinearOrder

end DedekindCut

namespace TauCeti

open DedekindCut

variable {α β γ δ : Type*}

section Extension

variable [CompleteLinearOrder α] [CompleteLinearOrder β] [PartialOrder γ] [PartialOrder δ]

/-- **Extension of order isomorphisms from order-dense parts.** Let `f : γ ↪o α` and `g : δ ↪o β`
be order embeddings into complete linear orders whose values are order-dense. Then every order
isomorphism `ι : γ ≃o δ` extends uniquely to an order isomorphism `F : α ≃o β` with
`F ∘ f = g ∘ ι`. -/
theorem existsUnique_orderIso_comp_eq_comp {f : γ ↪o α} {g : δ ↪o β}
    (hf : ∀ a b, a < b → ∃ c, a < f c ∧ f c < b) (hg : ∀ a b, a < b → ∃ d, a < g d ∧ g d < b)
    (ι : γ ≃o δ) : ∃! F : α ≃o β, ⇑F ∘ f = g ∘ ι := by
  -- Two extensions compare pointwise: a value of `g` strictly between `F₂ x < F₁ x` would be
  -- `F₁ (f c) = F₂ (f c)` for some `c`, giving both `x < f c` and `f c < x`.
  have key (F₁ F₂ : α ≃o β) (h₁ : ⇑F₁ ∘ f = g ∘ ι) (h₂ : ⇑F₂ ∘ f = g ∘ ι) (x : α) :
      F₁ x ≤ F₂ x := by
    refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨d, hd₂, hd₁⟩ := hg _ _ hlt
    obtain ⟨c, rfl⟩ := ι.surjective d
    have e₁ : F₁ (f c) = g (ι c) := congrFun h₁ c
    have e₂ : F₂ (f c) = g (ι c) := congrFun h₂ c
    rw [← e₁, F₁.lt_iff_lt] at hd₁
    rw [← e₂, F₂.lt_iff_lt] at hd₂
    exact hd₁.asymm hd₂
  have hG : ⇑((factorIso f hf).symm.trans ((map ι).trans (factorIso g hg))) ∘ f = g ∘ ι := by
    ext c
    simp
  exact ⟨_, hG, fun F hF ↦ OrderIso.ext <| funext fun x ↦
    le_antisymm (key F _ hF hG x) (key _ F hG hF x)⟩

/-- **Extension of order isomorphisms from order-dense subsets.** If `D` and `E` are order-dense
subsets of complete linear orders `α` and `β`, every order isomorphism `ι : D ≃o E` extends
uniquely to an order isomorphism `α ≃o β`. -/
theorem existsUnique_orderIso_extending {D : Set α} {E : Set β}
    (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b) (hE : ∀ a b, a < b → ∃ e ∈ E, a < e ∧ e < b)
    (ι : D ≃o E) : ∃! F : α ≃o β, ∀ d : D, F d = ι d := by
  have h := existsUnique_orderIso_comp_eq_comp (f := OrderEmbedding.subtype (· ∈ D))
    (g := OrderEmbedding.subtype (· ∈ E))
    (fun a b hab ↦ let ⟨d, hd, had, hdb⟩ := hD a b hab; ⟨⟨d, hd⟩, had, hdb⟩)
    (fun a b hab ↦ let ⟨e, he, hae, heb⟩ := hE a b hab; ⟨⟨e, he⟩, hae, heb⟩) ι
  simpa [funext_iff] using h

end Extension

end TauCeti
