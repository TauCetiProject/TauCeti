/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Precomposition on internal Homs

This file collects basic properties of precomposition `MonoidalClosed.pre` on internal Homs: its
effect on isomorphisms, commutative squares, epimorphisms, equalities and zero morphisms.

`MonoidalClosed.isIso_pre` states that precomposition by an isomorphism of objects is an
isomorphism of internal Hom functors, and `MonoidalClosed.mono_pre_app` that, in a braided
closed monoidal category, precomposition by an epimorphism is a monomorphism of internal
Homs: `[-, X]` is contravariant and turns epimorphisms into monomorphisms.

`MonoidalClosed.isIso_pre` is an instance, so when an isomorphism of source objects identifies
the two internal Hom functors appearing in a comparison, invertibility, or any other
isomorphism-level property, can be read across that identification without further proof.  For
instance it is how the invertibility of one internal-Hom comparison is transported to an
isomorphic source object in `CategoryTheory.Functor.ihomComparison_isIso_of_iso`.  It is
Mathlib's isomorphism instance `CategoryTheory.conjugateEquiv_iso` specialized to
`MonoidalClosed.pre`.

## Main declarations

* `MonoidalClosed.isIso_pre`, whose components are isomorphisms by
  `NatIso.isIso_app_of_isIso`;
* `MonoidalClosed.pre_app_comm`: a commutative square of closed objects induces a commutative
  square of internal Homs;
* `Iso.ihomCongrLeft` transports internal Hom functors along an isomorphism between
  closed objects, even when the ambient category is not closed.
* `Iso.ihomCongrLeft_hom_app_comp_ev` shows that this transport preserves evaluation.
* `MonoidalClosed.mono_pre_app`;
* `MonoidalClosed.pre_eqToHom_app`: precomposition with the transport along an equality of
  objects is the transport along the induced equality of internal Homs.
* `MonoidalClosed.pre_app_zero`: in a braided closed monoidal category with zero morphisms,
  precomposition with a zero morphism is zero, so internal Hom into a fixed object preserves zero
  morphisms in its first variable (`MonoidalClosed.preservesZeroMorphisms_internalHom_flip_obj`).
  No zero object is needed.
-/

public section

namespace CategoryTheory

open Category Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Precomposition with an isomorphism `f : A ⟶ B`, as a natural transformation
`ihom B ⟶ ihom A` between internal Hom functors, is an isomorphism; so, by
`NatIso.isIso_app_of_isIso`, is each component `(B ⟶[C] Z) ⟶ (A ⟶[C] Z)`. -/
instance MonoidalClosed.isIso_pre {A B : C} (f : A ⟶ B) [IsIso f] [Closed A] [Closed B] :
    IsIso (MonoidalClosed.pre f) := by
  -- `pre f` is the conjugate of the invertible transformation `(tensoringLeft C).map f`.
  rw [MonoidalClosed.pre]
  infer_instance

/-- A commutative square `f ≫ r = l ≫ g` of closed objects induces, by precomposition, a commutative
square of internal Homs into any object `A`. -/
lemma MonoidalClosed.pre_app_comm {X₀ X₁ X₂ X : C} [Closed X₀] [Closed X₁] [Closed X₂] [Closed X]
    {f : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X} {g : X₂ ⟶ X} (h : f ≫ r = l ≫ g) (A : C) :
    (pre g).app A ≫ (pre l).app A = (pre r).app A ≫ (pre f).app A := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h]

namespace Iso

open MonoidalClosed

variable {A B D : C} [Closed A] [Closed B]

/-- Transport internal Homs along an isomorphism of closed source objects.
The forward map precomposes with the inverse isomorphism. -/
noncomputable def ihomCongrLeft (e : A ≅ B) : ihom A ≅ ihom B :=
  conjugateIsoEquiv (ihom.adjunction A) (ihom.adjunction B) ((tensoringLeft C).mapIso e.symm)

/-- The forward map on internal Homs precomposes with the inverse. -/
@[simp]
theorem ihomCongrLeft_hom (e : A ≅ B) : e.ihomCongrLeft.hom = pre e.inv := by
  rw [ihomCongrLeft, conjugateIsoEquiv_apply_hom, Functor.mapIso_hom, symm_hom, pre]

/-- The inverse map on internal Homs precomposes with the forward map. -/
@[simp]
theorem ihomCongrLeft_inv (e : A ≅ B) : e.ihomCongrLeft.inv = pre e.hom := by
  rw [ihomCongrLeft, conjugateIsoEquiv_apply_inv, Functor.mapIso_inv, symm_inv, pre]

/-- Transporting a closed object and its internal Hom along an isomorphism preserves
evaluation at any target. -/
@[reassoc]
theorem ihomCongrLeft_hom_app_comp_ev (e : A ≅ B) (Z : C) :
    (e.hom ⊗ₘ e.ihomCongrLeft.hom.app Z) ≫ (ihom.ev B).app Z = (ihom.ev A).app Z := by
  rw [ihomCongrLeft_hom, tensorHom_def_assoc, id_tensor_pre_app_comp_ev,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- Transport along the identity acts trivially on internal Homs. -/
@[simp]
theorem ihomCongrLeft_refl (A : C) [Closed A] :
    (Iso.refl A).ihomCongrLeft = Iso.refl (ihom A) := by
  apply Iso.ext
  simp

/-- Transport on internal Homs respects composition of isomorphisms. -/
@[simp]
theorem ihomCongrLeft_trans [Closed D] (e : A ≅ B) (e' : B ≅ D) :
    (e ≪≫ e').ihomCongrLeft = e.ihomCongrLeft ≪≫ e'.ihomCongrLeft := by
  apply Iso.ext
  simp

end Iso

/-- In a braided closed monoidal category, precomposition of internal Homs with an epimorphism
`f : B ⟶ A` is a monomorphism `(A ⟶[C] X) ⟶ (B ⟶[C] X)`. -/
instance MonoidalClosed.mono_pre_app [BraidedCategory C] [MonoidalClosed C] {A B : C}
    (f : B ⟶ A) [Epi f] (X : C) : Mono ((MonoidalClosed.pre f).app X) where
  right_cancellation {Z} g h hgh := by
    -- Uncurrying turns precomposition with `f` into whiskering by `f`, which is an epimorphism:
    -- in a braided closed monoidal category tensoring on the right is a left adjoint.
    have hf : Epi (f ▷ Z) := (tensorRight Z).map_epi f
    apply MonoidalClosed.uncurry_injective
    have e := congrArg MonoidalClosed.uncurry hgh
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app] at e
    exact (cancel_epi _).1 e

/-- Precomposition with the morphism `eqToHom h` induced by an equality of objects `h : A = B` is,
at each object `X`, the transport along the induced equality of internal Homs into `X`. -/
@[simp]
theorem MonoidalClosed.pre_eqToHom_app [MonoidalClosed C] {A B : C} (h : A = B) (X : C) :
    (MonoidalClosed.pre (eqToHom h)).app X =
      eqToHom (congrArg (fun A : C ↦ (ihom A).obj X) h.symm) := by
  subst h
  simp only [eqToHom_refl, MonoidalClosed.pre_id, NatTrans.id_app]

section Zero

variable [HasZeroMorphisms C] [BraidedCategory C] [MonoidalClosed C]

/-- In a braided closed monoidal category with zero morphisms, precomposition of internal Homs
with a zero morphism is zero. -/
@[simp]
theorem MonoidalClosed.pre_app_zero {A B : C} (X : C) :
    (MonoidalClosed.pre (0 : B ⟶ A)).app X = 0 := by
  -- Uncurrying turns precomposition with `0` into whiskering by `0` followed by evaluation.
  -- Tensoring on either side is a left adjoint in a braided closed category, so it preserves
  -- zero morphisms and both whiskerings by `0` vanish.
  apply MonoidalClosed.uncurry_injective
  have hr : (0 : B ⟶ A) ▷ (A ⟶[C] X) = 0 := by
    simpa using (tensorRight (A ⟶[C] X)).map_zero B A
  have hl : B ◁ (0 : (A ⟶[C] X) ⟶ (B ⟶[C] X)) = 0 := by
    simpa using (tensorLeft B).map_zero (A ⟶[C] X) (B ⟶[C] X)
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq, hr, hl, zero_comp, zero_comp]

/-- Internal Hom into a fixed object preserves zero morphisms in its first variable. -/
instance MonoidalClosed.preservesZeroMorphisms_internalHom_flip_obj (X : C) :
    (MonoidalClosed.internalHom.flip.obj X).PreservesZeroMorphisms where
  map_zero A B := by
    rw [Functor.flip_obj_map, MonoidalClosed.internalHom_map, unop_zero]
    exact MonoidalClosed.pre_app_zero X

end Zero

end CategoryTheory
