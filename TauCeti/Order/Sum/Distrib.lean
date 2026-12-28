/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Order.Sum.Order

/-!
# Products with disjoint sums, and order-preserving maps out of them

The disjoint sum `α ⊕ β` of two orders has no relations between its summands. This file proves the
two rules of the arithmetic of orders which say how it interacts with products and with orders of
order-preserving maps, ordered pointwise:

* products distribute over disjoint sums, `(α ⊕ β) × γ ≃o α × γ ⊕ β × γ` and
  `α × (β ⊕ γ) ≃o α × β ⊕ α × γ`;
* an order-preserving map out of a disjoint sum is a pair of order-preserving maps,
  `(α ⊕ β →o γ) ≃o (α →o γ) × (β →o γ)`.

If `α ^ β` denotes the order of order-preserving maps `β →o α`, the second rule is
`γ ^ (α + β) = γ ^ α * γ ^ β`. The other rules are in Mathlib: `OrderIso.sumComm`,
`OrderIso.sumAssoc`, `OrderIso.prodComm` and `OrderIso.prodAssoc` for sums and products, and
`OrderHom.curry` for maps out of a product. For lexicographic sums and products, distributivity on
one side is Mathlib's `Prod.Lex.sumLexProdLexDistrib`.

## Main definitions

* `TauCeti.sumProdDistribOrderIso`, `TauCeti.prodSumDistribOrderIso`: products distribute over
  disjoint sums on either side.
* `OrderHom.sumElim`: the order-preserving map on `α ⊕ β` given by order-preserving maps on `α` and
  on `β`.
* `TauCeti.sumOrderHomOrderIso`: order-preserving maps out of `α ⊕ β` are pairs of order-preserving
  maps.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.2, p. 284 (the rules for the operations on posets).
* The Lean development <https://github.com/AxiomMath/EnumerativeCombinatorics> by Colin Defant, at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
  `TauCeti.prodSumDistribOrderIso` and `TauCeti.sumOrderHomOrderIso` are adapted from its
  `EnumerativeCombinatorics.prodSumDistribOrderIso` and
  `EnumerativeCombinatorics.sumOrderHomOrderIso`, in
  `EnumerativeCombinatorics/Poset/OrderIdeal.lean`.
-/

public section

open Sum

variable {α β γ δ : Type*}

namespace TauCeti

section Prod

/-- Products distribute over disjoint sums of orders on the right: `Equiv.sumProdDistrib` as an
order isomorphism. -/
def sumProdDistribOrderIso (α β γ : Type*) [LE α] [LE β] [LE γ] :
    (α ⊕ β) × γ ≃o α × γ ⊕ β × γ where
  toEquiv := Equiv.sumProdDistrib α β γ
  map_rel_iff' := by
    rintro ⟨a | b, c⟩ ⟨a' | b', c'⟩ <;> simp [Prod.mk_le_mk]

/-- Products distribute over disjoint sums of orders on the left: `Equiv.prodSumDistrib` as an
order isomorphism. -/
def prodSumDistribOrderIso (α β γ : Type*) [LE α] [LE β] [LE γ] :
    α × (β ⊕ γ) ≃o α × β ⊕ α × γ where
  toEquiv := Equiv.prodSumDistrib α β γ
  map_rel_iff' := by
    rintro ⟨a, b | c⟩ ⟨a', b' | c'⟩ <;> simp [Prod.mk_le_mk]

variable [LE α] [LE β] [LE γ]

@[simp, grind =]
theorem sumProdDistribOrderIso_apply_inl (a : α) (c : γ) :
    sumProdDistribOrderIso α β γ (inl a, c) = inl (a, c) :=
  Equiv.sumProdDistrib_apply_left a c

@[simp, grind =]
theorem sumProdDistribOrderIso_apply_inr (b : β) (c : γ) :
    sumProdDistribOrderIso α β γ (inr b, c) = inr (b, c) :=
  Equiv.sumProdDistrib_apply_right b c

@[simp, grind =]
theorem sumProdDistribOrderIso_symm_apply_inl (x : α × γ) :
    (sumProdDistribOrderIso α β γ).symm (inl x) = (inl x.1, x.2) :=
  Equiv.sumProdDistrib_symm_apply_left x

@[simp, grind =]
theorem sumProdDistribOrderIso_symm_apply_inr (x : β × γ) :
    (sumProdDistribOrderIso α β γ).symm (inr x) = (inr x.1, x.2) :=
  Equiv.sumProdDistrib_symm_apply_right x

@[simp, grind =]
theorem prodSumDistribOrderIso_apply_inl (a : α) (b : β) :
    prodSumDistribOrderIso α β γ (a, inl b) = inl (a, b) :=
  Equiv.prodSumDistrib_apply_left a b

@[simp, grind =]
theorem prodSumDistribOrderIso_apply_inr (a : α) (c : γ) :
    prodSumDistribOrderIso α β γ (a, inr c) = inr (a, c) :=
  Equiv.prodSumDistrib_apply_right a c

@[simp, grind =]
theorem prodSumDistribOrderIso_symm_apply_inl (x : α × β) :
    (prodSumDistribOrderIso α β γ).symm (inl x) = (x.1, inl x.2) :=
  Equiv.prodSumDistrib_symm_apply_left x

@[simp, grind =]
theorem prodSumDistribOrderIso_symm_apply_inr (x : α × γ) :
    (prodSumDistribOrderIso α β γ).symm (inr x) = (x.1, inr x.2) :=
  Equiv.prodSumDistrib_symm_apply_right x

end Prod

end TauCeti

variable [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]

namespace OrderHom

/-- The order-preserving map on the disjoint sum `α ⊕ β` that is `f` on `α` and `g` on `β`. -/
def sumElim (f : α →o γ) (g : β →o γ) : α ⊕ β →o γ where
  toFun := Sum.elim f g
  monotone' := by
    rintro (a | b) (a' | b') h
    · exact f.monotone (inl_le_inl_iff.1 h)
    · exact (not_inl_le_inr h).elim
    · exact (not_inr_le_inl h).elim
    · exact g.monotone (inr_le_inr_iff.1 h)

@[simp, grind =]
theorem coe_sumElim (f : α →o γ) (g : β →o γ) : ⇑(f.sumElim g) = Sum.elim f g := (rfl)

/-- The applied form of `OrderHom.coe_sumElim`, which `grind` needs to evaluate `f.sumElim g` at a
point. -/
@[grind =]
theorem sumElim_apply (f : α →o γ) (g : β →o γ) (x : α ⊕ β) :
    f.sumElim g x = Sum.elim f g x := (rfl)

/-- The restriction of `f.sumElim g` to the first summand is `f`. -/
@[simp]
theorem sumElim_comp_inl (f : α →o γ) (g : β →o γ) :
    (f.sumElim g).comp ⟨inl, inl_mono⟩ = f := by
  ext; simp

/-- The restriction of `f.sumElim g` to the second summand is `g`. -/
@[simp]
theorem sumElim_comp_inr (f : α →o γ) (g : β →o γ) :
    (f.sumElim g).comp ⟨inr, inr_mono⟩ = g := by
  ext; simp

/-- An order-preserving map out of a disjoint sum is determined by its restrictions to the
summands. -/
@[simp]
theorem sumElim_comp_inl_inr (h : α ⊕ β →o γ) :
    (h.comp ⟨inl, inl_mono⟩).sumElim (h.comp ⟨inr, inr_mono⟩) = h := by
  ext (a | b) <;> simp

/-- Maps out of a disjoint sum are compared on each summand separately. -/
@[simp]
theorem sumElim_le_sumElim_iff {f f' : α →o γ} {g g' : β →o γ} :
    f.sumElim g ≤ f'.sumElim g' ↔ f ≤ f' ∧ g ≤ g' := by
  simp [le_def]

/-- Composing with a map out of a disjoint sum composes with its restriction to each summand. -/
theorem comp_sumElim (h : γ →o δ) (f : α →o γ) (g : β →o γ) :
    h.comp (f.sumElim g) = (h.comp f).sumElim (h.comp g) := by
  ext (a | b) <;> simp

end OrderHom

namespace TauCeti

/-- An order-preserving map out of a disjoint sum is a pair of order-preserving maps, its
restrictions to the summands, and the pointwise orders correspond. This is
`Equiv.sumArrowEquivProdArrow` for order-preserving maps. -/
def sumOrderHomOrderIso : (α ⊕ β →o γ) ≃o (α →o γ) × (β →o γ) where
  toFun f := (f.comp ⟨inl, inl_mono⟩, f.comp ⟨inr, inr_mono⟩)
  invFun p := p.1.sumElim p.2
  left_inv := OrderHom.sumElim_comp_inl_inr
  right_inv p := Prod.ext (p.1.sumElim_comp_inl p.2) (p.1.sumElim_comp_inr p.2)
  map_rel_iff' := by simp [Prod.le_def, OrderHom.le_def]

@[simp, grind =]
theorem sumOrderHomOrderIso_apply_fst (f : α ⊕ β →o γ) (a : α) :
    (sumOrderHomOrderIso f).1 a = f (inl a) := (rfl)

@[simp, grind =]
theorem sumOrderHomOrderIso_apply_snd (f : α ⊕ β →o γ) (b : β) :
    (sumOrderHomOrderIso f).2 b = f (inr b) := (rfl)

@[simp, grind =]
theorem sumOrderHomOrderIso_symm_apply (p : (α →o γ) × (β →o γ)) :
    sumOrderHomOrderIso.symm p = p.1.sumElim p.2 := (rfl)

end TauCeti
