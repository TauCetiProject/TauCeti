/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic

/-!
# Representables modulo a morphism ideal

A two-sided ideal gives a submodule of each representable. The corresponding representable
in the quotient category restricts to a module on the original category. The projection
to this module is pointwise surjective, with kernel the submodule of ideal arrows. The
restricted representable vanishes exactly when the identity of its object lies in the ideal.
-/

public section

universe v u

open CategoryTheory Opposite

namespace TauCeti.MorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable (I : MorphismIdeal C) (X : C)

/-- The submodule of a representable consisting of arrows in the two-sided ideal. -/
def yonedaSubmodule : ModCat.Submodule ((ModCat.yoneda C).obj X) where
  carrier Y := I.hom Y.unop X
  map_mem f g hg := (preadditiveYoneda_obj_map_apply f g).symm ▸ I.comp_mem_left f.unop hg

/-- Membership in the representable submodule is membership in the hom ideal. -/
@[simp]
theorem mem_yonedaSubmodule {Y : Cᵒᵖ} (f : Y.unop ⟶ X) :
    f ∈ (I.yonedaSubmodule X).carrier Y ↔ f ∈ I.hom Y.unop X :=
  (Iff.rfl)

/-- The representable at `X` in the quotient category, restricted to a module on `C`. -/
@[expose] noncomputable def quotientYoneda : ModCat.{v} C :=
  ⟨I.quotientFunctor.op ⋙ preadditiveYoneda.obj (I.quotientFunctor.obj X),
    (additiveFunctor_iff _).2 inferInstance⟩

/-- The restricted representable acts by precomposition with the class of an arrow. -/
@[simp]
theorem quotientYoneda_obj_map_apply {Y Z : Cᵒᵖ} (f : Y ⟶ Z)
    (g : I.quotientFunctor.obj Y.unop ⟶ I.quotientFunctor.obj X) :
    (I.quotientYoneda X).obj.map f g = I.quotientFunctor.map f.unop ≫ g :=
  preadditiveYoneda_obj_map_apply (I.quotientFunctor.op.map f) g

/-- The map from the representable on `X` to the restricted quotient representable. -/
noncomputable def yonedaToQuotientYoneda : (ModCat.yoneda C).obj X ⟶ I.quotientYoneda X :=
  ObjectProperty.homMk (preadditiveYonedaMap I.quotientFunctor X)

/-- The quotient representable map takes an arrow to its class modulo the ideal. -/
@[simp↓]
theorem yonedaToQuotientYoneda_hom_app_apply (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    (I.yonedaToQuotientYoneda X).hom.app Y f = I.quotientFunctor.map f :=
  preadditiveYonedaMap_app_apply I.quotientFunctor X Y f

/-- The projection to the quotient representable is surjective at each object. -/
theorem yonedaToQuotientYoneda_hom_app_surjective (Y : Cᵒᵖ) :
    Function.Surjective ((I.yonedaToQuotientYoneda X).hom.app Y) := by
  intro g
  obtain ⟨f, hf⟩ := I.quotientFunctor.map_surjective g
  exact ⟨f, (I.yonedaToQuotientYoneda_hom_app_apply X Y f).trans hf⟩

/-- The pointwise kernel of the projection is the submodule of ideal arrows. -/
@[simp↓]
theorem yonedaToQuotientYoneda_hom_app_eq_zero_iff {Y : Cᵒᵖ} (f : Y.unop ⟶ X) :
    (I.yonedaToQuotientYoneda X).hom.app Y f = 0 ↔ f ∈ (I.yonedaSubmodule X).carrier Y :=
  (congrArg (· = 0) (I.yonedaToQuotientYoneda_hom_app_apply X Y f)).to_iff.trans
    (I.quotientFunctor_map_eq_zero_iff.trans (I.mem_yonedaSubmodule X f).symm)

/-- The restricted quotient representable on `X` is zero exactly when the identity of `X` lies
in the ideal, that is, when `X` becomes zero in the quotient category. -/
@[simp]
theorem isZero_quotientYoneda_iff : Limits.IsZero (I.quotientYoneda X) ↔ 𝟙 X ∈ I.hom X X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← I.mem_yonedaSubmodule X (Y := op X), ← yonedaToQuotientYoneda_hom_app_eq_zero_iff,
      h.eq_of_tgt (I.yonedaToQuotientYoneda X) 0]
    -- The zero natural transformation vanishes on the identity arrow.
    exact AddCommGrpCat.zero_apply (((ModCat.yoneda C).obj X).obj.obj (op X)) _ (𝟙 X)
  · rw [Limits.IsZero.iff_id_eq_zero]
    ext Y g
    exact ((I.isZero_quotientFunctor_obj_iff X).2 h).eq_of_tgt _ _

end TauCeti.MorphismIdeal
