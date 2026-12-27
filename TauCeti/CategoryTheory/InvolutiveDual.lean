/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.NatTrans.IsoLocus

/-!
# Involutive contravariant endofunctors

A contravariant endofunctor `F : Cᵒᵖ ⥤ C` is *involutive* when double dualization is naturally
isomorphic to the identity by an isomorphism satisfying the triangle identity
`CategoryTheory.Functor.IsInvolutiveDual`. This constrains the chosen isomorphism, not just its
existence: rescaling the linear double-dual isomorphism by a nonzero scalar `c` with `c ^ 2 ≠ 1`
breaks it. The linear dual on finite-dimensional vector spaces and finite dualization of finite
locally free Hopf algebras are the motivating examples.

Turning such an `F` into an equivalence `Cᵒᵖ ≌ C` by `CategoryTheory.Functor.asEquivalence`
loses the involutivity: the inverse produced there is an abstract quasi-inverse, so no theorem
identifies it with `F` again. `CategoryTheory.Functor.dualityEquivalence` instead takes the
double-dual isomorphism as input and returns an equivalence whose inverse is `F.rightOp`, so
both directions and both structural isomorphisms compute.

The triangle identity is not needed to know that `F` is an anti-equivalence: any natural
isomorphism from the identity to the double dual is enough. A double-dual map that is an
isomorphism only on some objects is treated by restriction. If the full subcategory of `P` is
stable under `F`, then `F` and its double-dual map restrict to it, and the restriction of `F` is an
anti-equivalence as soon as the double-dual map is an isomorphism at each object of `P`.

## Main declarations

* `CategoryTheory.Functor.comp_app_comp_map`: naturality of a double-dual map, in the form
  used to test symmetry of a form after restricting it along a morphism.
* `CategoryTheory.Functor.IsInvolutiveDual`: the triangle identity a double-dual isomorphism
  must satisfy, and `CategoryTheory.Functor.IsInvolutiveDual.hom_app_comp_map_hom_app`, the same
  identity for the double-dual isomorphism itself.
* `CategoryTheory.Functor.dualityEquivalence`: the anti-equivalence attached to an involutive
  contravariant endofunctor, together with the computations of its functor, inverse, unit and
  counit in both directions.
* `CategoryTheory.Functor.isEquivalence_of_doubleDualIso`: a contravariant endofunctor whose double
  dual is isomorphic to the identity is an anti-equivalence.
* `CategoryTheory.ObjectProperty.restrictDual` and
  `CategoryTheory.ObjectProperty.restrictDoubleDual`: the restrictions of a contravariant
  endofunctor and of a double-dual map to a full subcategory.
* `CategoryTheory.ObjectProperty.isEquivalence_restrictDual`: the restriction is an
  anti-equivalence if the double-dual map is an isomorphism on the subcategory.
-/

public section

namespace CategoryTheory

open Opposite

universe v u

variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ C) (ev : 𝟭 C ≅ F.rightOp ⋙ F)

namespace Functor

/-- The triangle identity for a double-dual isomorphism `ev : 𝟭 C ≅ F.rightOp ⋙ F`: dualizing
`ev.inv` at `X` and then applying `ev.inv` at the dual of `X` is the identity. -/
abbrev IsInvolutiveDual : Prop :=
  ∀ X : C, F.map (ev.inv.app X).op ≫ ev.inv.app (F.obj (op X)) = 𝟙 (F.obj (op X))

variable {F} in
/-- Naturality of a double-dual map `η : 𝟭 C ⟶ F.rightOp ⋙ F`, tested on a morphism `φ` into a
dual and restricted along `f : X ⟶ Y`: `F(φ) ∘ η_Y ∘ f = F(F(f) ∘ φ) ∘ η_X`. -/
@[reassoc]
theorem comp_app_comp_map (η : 𝟭 C ⟶ F.rightOp ⋙ F) {X Y Z : C} (f : X ⟶ Y)
    (φ : Z ⟶ F.obj (op Y)) :
    f ≫ η.app Y ≫ F.map φ.op = η.app X ≫ F.map (φ ≫ F.map f.op).op := by
  have := η.naturality f
  dsimp at this
  rw [reassoc_of% this, ← F.map_comp, ← op_comp]

variable (triangle : IsInvolutiveDual F ev)

/-- An involutive contravariant endofunctor is an anti-equivalence.

The inverse of the double-dual isomorphism `ev` plays the role of the counit, and the opposite
of that inverse plays the role of the unit, so unlike `CategoryTheory.Functor.asEquivalence` the
inverse of the resulting equivalence is `F.rightOp`: dualizing back is the same operation as
dualizing.

The body is exposed so that `functor` and `inverse` reduce to `F` and `F.rightOp` outside this
file: the unit and counit computations below only typecheck after that reduction. -/
@[expose, simps! functor inverse]
def dualityEquivalence : Cᵒᵖ ≌ C where
  functor := F
  inverse := F.rightOp
  -- `(𝟭 C).op` and `(F.rightOp ⋙ F).op` are `𝟭 Cᵒᵖ` and `F ⋙ F.rightOp` up to eta for
  -- `Opposite`, which is why `Functor.opId` is `Iso.refl`.
  unitIso := NatIso.op ev.symm
  counitIso := ev.symm
  functor_unitIso_comp X := triangle X.unop

/-- The unit of `dualityEquivalence` is the opposite of the inverse double-dual isomorphism. -/
@[simp]
theorem dualityEquivalence_unitIso_hom_app (X : Cᵒᵖ) :
    (dualityEquivalence F ev triangle).unitIso.hom.app X = (ev.inv.app X.unop).op :=
  (rfl)

/-- The counit of `dualityEquivalence` is the inverse double-dual isomorphism. -/
@[simp]
theorem dualityEquivalence_counitIso_hom_app (X : C) :
    (dualityEquivalence F ev triangle).counitIso.hom.app X = ev.inv.app X :=
  (rfl)

/-- The inverse unit of `dualityEquivalence` is the opposite of the double-dual isomorphism. -/
@[simp]
theorem dualityEquivalence_unitIso_inv_app (X : Cᵒᵖ) :
    (dualityEquivalence F ev triangle).unitIso.inv.app X = (ev.hom.app X.unop).op :=
  (rfl)

/-- The inverse counit of `dualityEquivalence` is the double-dual isomorphism. -/
@[simp]
theorem dualityEquivalence_counitIso_inv_app (X : C) :
    (dualityEquivalence F ev triangle).counitIso.inv.app X = ev.hom.app X :=
  (rfl)

variable {F ev} in
/-- The triangle identity in terms of the double-dual isomorphism itself rather than its inverse:
applying `ev` at the dual of `X` and then dualizing `ev` at `X` is the identity. This is the
triangle identity `CategoryTheory.Equivalence.counitInv_functor_comp` of
`CategoryTheory.Functor.dualityEquivalence`. -/
@[reassoc]
theorem IsInvolutiveDual.hom_app_comp_map_hom_app (h : IsInvolutiveDual F ev) (X : C) :
    ev.hom.app (F.obj (op X)) ≫ F.map (ev.hom.app X).op = 𝟙 (F.obj (op X)) :=
  (dualityEquivalence F ev h).counitInv_functor_comp (op X)

/-- A contravariant endofunctor whose double dual is naturally isomorphic to the identity is an
anti-equivalence. The isomorphism need not satisfy a triangle identity. -/
theorem isEquivalence_of_doubleDualIso (F : Cᵒᵖ ⥤ C) (ev : 𝟭 C ≅ F.rightOp ⋙ F) :
    F.IsEquivalence :=
  .mk' F.rightOp (NatIso.op ev.symm) ev.symm

end Functor

namespace ObjectProperty

variable (P : ObjectProperty C) (hF : P.op ≤ P.inverseImage F)

/-- The restriction of a contravariant endofunctor to a full subcategory that it preserves. -/
abbrev restrictDual (P : ObjectProperty C) (F : Cᵒᵖ ⥤ C) (hF : P.op ≤ P.inverseImage F) :
    P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory :=
  -- The stated type of the proof lets instance search find the instances of `P.lift` here.
  P.lift (P.ι.op ⋙ F)
    (show ∀ X, P ((P.ι.op ⋙ F).obj X) from fun X ↦ hF _ X.unop.property)

variable {F} in
/-- The restriction of a double-dual map `η` to a full subcategory that the dual preserves. -/
def restrictDoubleDual (η : 𝟭 C ⟶ F.rightOp ⋙ F) :
    𝟭 P.FullSubcategory ⟶ (P.restrictDual F hF).rightOp ⋙ P.restrictDual F hF :=
  (P.fullyFaithfulι.whiskeringRight _).preimage (Functor.whiskerLeft P.ι η)

variable {F} (η : 𝟭 C ⟶ F.rightOp ⋙ F)

/-- The components of the restricted double-dual map are those of the double-dual map. -/
@[simp]
theorem restrictDoubleDual_app_hom (X : P.FullSubcategory) :
    ((P.restrictDoubleDual hF η).app X).hom = η.app X.obj :=
  (rfl)

/-- The restricted double-dual map is an isomorphism if and only if the double-dual map is an
isomorphism at each object of the subcategory. -/
theorem isIso_restrictDoubleDual_iff :
    IsIso (P.restrictDoubleDual hF η) ↔ P ≤ NatTrans.isoLocus η := by
  simp only [NatTrans.isIso_iff_isIso_app, ← isIso_hom_iff, restrictDoubleDual_app_hom]
  exact ⟨fun h X hX ↦ (NatTrans.isoLocus_iff η X).2 (h ⟨X, hX⟩),
    fun h X ↦ (NatTrans.isoLocus_iff η X.obj).1 (h X.obj X.property)⟩

/-- If a contravariant endofunctor preserves a full subcategory, and a double-dual map is an
isomorphism at each object of it, then the restriction is an anti-equivalence. -/
theorem isEquivalence_restrictDual (hη : P ≤ NatTrans.isoLocus η) :
    (P.restrictDual F hF).IsEquivalence :=
  have := (P.isIso_restrictDoubleDual_iff hF η).2 hη
  Functor.isEquivalence_of_doubleDualIso _ (asIso (P.restrictDoubleDual hF η))

end ObjectProperty

end CategoryTheory
