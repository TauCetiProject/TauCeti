/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Restriction
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom

/-!
# Monoidal functors are left-linear

Let `H : B ⥤ C` and `K : B ⥤ D` be monoidal functors. Then `B` acts on `C` and on `D` by tensoring:
`b ⊙ₗ X` is `H b ⊗ X` and `K b ⊗ X`. If `F : C ⥤ D` is a monoidal functor and `θ : H ⋙ F ≅ K` is an
isomorphism of monoidal functors, then `F` is left-linear for these actions, with lineators

`F (H b ⊗ X) ≅ F (H b) ⊗ F X ≅ K b ⊗ F X`.

For example, `B` is the category of line bundles on a scheme, `H` and `K` are pullbacks to two
schemes over it, and `F` is the pullback along a morphism between these.

An action can be the one by tensoring with the values of `H` without being defined as
`H.restrictMonoidalLeftAction C`, for example if it is the restriction to a full subcategory. The
statement is therefore for any two actions that are equal to the restrictions along `H` and `K`.

## Main declarations

* `CategoryTheory.Functor.leftLinearOfCompIso`: the functor `F` is left-linear;
* `CategoryTheory.Functor.leftLinearOfCompIso_δₗ`, `CategoryTheory.Functor.leftLinearOfCompIso_μₗ`:
  its lineators.
-/

public section

namespace CategoryTheory

/-- Two actions are equal if their data are, that is, the action on objects and on morphisms and the
structure isomorphisms. -/
theorem MonoidalCategory.MonoidalLeftAction.ext_toMonoidalLeftActionStruct {C D : Type*}
    [Category* C] [MonoidalCategory C] [Category* D] {a b : MonoidalLeftAction C D}
    (h : a.toMonoidalLeftActionStruct = b.toMonoidalLeftActionStruct) : a = b := by
  cases a
  cases b
  cases h
  rfl

namespace Functor

open MonoidalCategory MonoidalLeftAction

variable {B C D : Type*} [Category* B] [MonoidalCategory B] [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {H : B ⥤ C} {K : B ⥤ D}
  [H.Monoidal] [K.Monoidal] (θ : H ⋙ F ≅ K) [NatTrans.IsMonoidal θ.hom]

/-- `leftLinearOfCompIso` for the restrictions themselves. -/
@[instance_reducible]
private def restrictLeftLinearOfCompIso :
    letI := H.restrictMonoidalLeftAction C
    letI := K.restrictMonoidalLeftAction D
    F.LeftLinear B :=
  letI := H.restrictMonoidalLeftAction C
  letI := K.restrictMonoidalLeftAction D
  -- An object `b` acts by tensoring with `H b` and with `K b`, by definition. The lemmas on
  -- `tensorObjHom` have `(𝟭 D).map` in places, which is the identity by definition.
  .ofIso F (fun b X ↦ tensorObjIso F (𝟭 D) (θ.app b) (Iso.refl (F.obj X)))
    (fun _ _ f X ↦ by
      simp only [tensorObjIso_hom, Iso.app_hom, Iso.refl_hom]
      exact (tensorObjHom_app_comp_map_whiskerRight (G := 𝟭 D) θ.hom f (𝟙 (F.obj X))).symm)
    (fun b X Y f ↦ by
      simp only [tensorObjIso_hom, Iso.app_hom, Iso.refl_hom]
      exact (tensorObjHom_comp_map_whiskerLeft (F := F) (G := 𝟭 D) (A' := F.obj X)
        (B' := F.obj Y) (a' := F.map f) (θ.hom.app b)
        ((Category.id_comp (F.map f)).trans (Category.comp_id _).symm)).symm)
    (fun b b' X ↦ by
      simp only [tensorObjIso_hom, Iso.app_hom, Iso.refl_hom]
      rw [restrictMonoidalLeftAction_actionAssocIso_hom,
        restrictMonoidalLeftAction_actionAssocIso_hom]
      refine (tensorObjHom_id_app_tensor θ.hom (𝟙 (F.obj X)) b b').trans (congrArg (_ ≫ ·) ?_)
      exact (congrArg _ (Category.id_comp _).symm).trans
        (tensorObjHom_id_comp_whiskerLeft _ (𝟙 (F.obj (H.obj b' ⊗ X))) _).symm)
    fun X ↦ by
      simp only [tensorObjIso_hom, Iso.app_hom, Iso.refl_hom]
      rw [restrictMonoidalLeftAction_actionUnitIso_hom,
        restrictMonoidalLeftAction_actionUnitIso_hom]
      exact (tensorObjHom_id_app_unit θ.hom (𝟙 (F.obj X))).trans (Category.comp_id _)

private theorem restrictLeftLinearOfCompIso_δₗ (b : B) (X : C) :
    letI := H.restrictMonoidalLeftAction C
    letI := K.restrictMonoidalLeftAction D
    letI := restrictLeftLinearOfCompIso F θ
    OplaxLeftLinear.δₗ F b X = (tensorObjIso F (𝟭 D) (θ.app b) (Iso.refl (F.obj X))).hom :=
  letI := H.restrictMonoidalLeftAction C
  letI := K.restrictMonoidalLeftAction D
  LeftLinear.ofIso_δₗ F _ _ _ _ _ b X

private theorem restrictLeftLinearOfCompIso_μₗ (b : B) (X : C) :
    letI := H.restrictMonoidalLeftAction C
    letI := K.restrictMonoidalLeftAction D
    letI := restrictLeftLinearOfCompIso F θ
    LaxLeftLinear.μₗ F b X = (tensorObjIso F (𝟭 D) (θ.app b) (Iso.refl (F.obj X))).inv :=
  letI := H.restrictMonoidalLeftAction C
  letI := K.restrictMonoidalLeftAction D
  LeftLinear.ofIso_μₗ F _ _ _ _ _ b X

variable [aC : MonoidalLeftAction B C] [aD : MonoidalLeftAction B D]
  (hC : aC = H.restrictMonoidalLeftAction C) (hD : aD = K.restrictMonoidalLeftAction D)

/-- If `θ : H ⋙ F ≅ K` is an isomorphism of monoidal functors, then `F` is left-linear for the
actions by tensoring with the values of `H` and of `K`. The hypotheses `hC` and `hD` say that the
given actions on `C` and `D` are these. -/
@[instance_reducible]
def leftLinearOfCompIso : F.LeftLinear B :=
  match aC, aD, hC, hD with
  | _, _, rfl, rfl => restrictLeftLinearOfCompIso F θ

/-- The lineators `δₗ` of `leftLinearOfCompIso`. The objects on the two sides are equal by `hC` and
`hD`; if this is so by definition, then the two `eqToHom` are identities. -/
theorem leftLinearOfCompIso_δₗ (b : B) (X : C) :
    letI := leftLinearOfCompIso F θ hC hD
    OplaxLeftLinear.δₗ F b X = eqToHom (by subst hC; rfl) ≫
      (tensorObjIso F (𝟭 D) (θ.app b) (Iso.refl (F.obj X))).hom ≫ eqToHom (by subst hD; rfl) := by
  subst hC hD
  -- The two `eqToHom` are now identities, by definition.
  exact (restrictLeftLinearOfCompIso_δₗ F θ b X).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The lineators `μₗ` of `leftLinearOfCompIso`, as in `leftLinearOfCompIso_δₗ`. -/
theorem leftLinearOfCompIso_μₗ (b : B) (X : C) :
    letI := leftLinearOfCompIso F θ hC hD
    LaxLeftLinear.μₗ F b X = eqToHom (by subst hD; rfl) ≫
      (tensorObjIso F (𝟭 D) (θ.app b) (Iso.refl (F.obj X))).inv ≫ eqToHom (by subst hC; rfl) := by
  subst hC hD
  -- The two `eqToHom` are now identities, by definition.
  exact (restrictLeftLinearOfCompIso_μₗ F θ b X).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end Functor

end CategoryTheory
