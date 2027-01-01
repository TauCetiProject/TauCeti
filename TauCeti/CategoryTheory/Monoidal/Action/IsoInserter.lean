/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.UniversalProperty
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
import TauCeti.CategoryTheory.Category.Basic

/-!
# The action on an iso-inserter of left-linear functors

Let a monoidal category `C` act on the left on `D` and `E`, and let `F G : D ⥤ E` be left-linear
functors. Then `C` acts on the iso-inserter of `F` and `G`, the category of objects `X` of `D` with
an isomorphism `e : F X ≅ G X`. The object `c` sends `(X, e)` to `c ⊙ₗ X` with the isomorphism

`F (c ⊙ₗ X) ≅ c ⊙ₗ F X ≅ c ⊙ₗ G X ≅ G (c ⊙ₗ X)`

given by `e` and the lineators of `F` and `G`.

## Main declarations

* `CategoryTheory.Inserter.IsoInserter.monoidalLeftAction`: the action on the iso-inserter;
* `CategoryTheory.Inserter.IsoInserter.leftLinearForget`: the forgetful functor to `D` is
  left-linear, with identity lineators;
* `CategoryTheory.Inserter.IsoInserter.isLeftLinear_structureIso_hom`: the universal isomorphism
  `F X ≅ G X` is left-linear;
* `CategoryTheory.Inserter.IsoInserter.leftLinearLift`: the functor into the iso-inserter given by a
  left-linear functor `H` and a left-linear isomorphism `H ⋙ F ≅ H ⋙ G` is left-linear, with the
  lineators of `H`.
-/

public noncomputable section

namespace CategoryTheory.Inserter.IsoInserter

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  [MonoidalLeftAction C D] {E : Type*} [Category* E] [MonoidalLeftAction C E]
  {F G : D ⥤ E} [F.LeftLinear C] [G.LeftLinear C]

section Structure

variable {X Y : D} (e : F.obj X ⟶ G.obj X) (e' : F.obj Y ⟶ G.obj Y)

private theorem actionHomRight_comm (c : C) (φ : X ⟶ Y) (h : F.map φ ≫ e' = e ≫ G.map φ) :
    F.map (c ⊴ₗ φ) ≫ δₗ F c Y ≫ c ⊴ₗ e' ≫ μₗ G c Y =
      (δₗ F c X ≫ c ⊴ₗ e ≫ μₗ G c X) ≫ G.map (c ⊴ₗ φ) := by
  simp only [δₗ_naturality_right_assoc, ← actionHomRight_comp_assoc, h, Category.assoc,
    ← μₗ_naturality_right]

private theorem actionHomLeft_comm {c c' : C} (f : c ⟶ c') :
    F.map (f ⊵ₗ X) ≫ δₗ F c' X ≫ c' ⊴ₗ e ≫ μₗ G c' X =
      (δₗ F c X ≫ c ⊴ₗ e ≫ μₗ G c X) ≫ G.map (f ⊵ₗ X) := by
  simp only [δₗ_naturality_left_assoc, Category.assoc, ← μₗ_naturality_left,
    action_exchange_assoc]

private theorem actionHom_comm {c c' : C} (f : c ⟶ c') (φ : X ⟶ Y)
    (h : F.map φ ≫ e' = e ≫ G.map φ) :
    F.map (f ⊙ₗₘ φ) ≫ δₗ F c' Y ≫ c' ⊴ₗ e' ≫ μₗ G c' Y =
      (δₗ F c X ≫ c ⊴ₗ e ≫ μₗ G c X) ≫ G.map (f ⊙ₗₘ φ) := by
  rw [actionHom_def, F.map_comp, G.map_comp, Category.assoc, actionHomRight_comm e e' c' φ h,
    ← Category.assoc, actionHomLeft_comm, Category.assoc]

private theorem actionAssocIso_comm (c c' : C) :
    F.map (αₗ c c' X).hom ≫
        δₗ F c (c' ⊙ₗ X) ≫ c ⊴ₗ (δₗ F c' X ≫ c' ⊴ₗ e ≫ μₗ G c' X) ≫ μₗ G c (c' ⊙ₗ X) =
      (δₗ F (c ⊗ c') X ≫ (c ⊗ c') ⊴ₗ e ≫ μₗ G (c ⊗ c') X) ≫ G.map (αₗ c c' X).hom := by
  simp only [actionHomRight_comp, Category.assoc, μₗ_associativity, tensor_actionHomRight,
    Iso.inv_hom_id_assoc, δₗ_associativity_assoc]

private theorem actionUnitIso_comm :
    F.map (λₗ[C] X).hom ≫ e =
      (δₗ F (𝟙_ C) X ≫ 𝟙_ C ⊴ₗ e ≫ μₗ G (𝟙_ C) X) ≫ G.map (λₗ[C] X).hom := by
  simp only [Category.assoc, ← μₗ_unitality, ← actionUnitIso_hom_naturality,
    δₗ_unitality_hom_assoc]

end Structure

/-- The data of the action of `C` on the iso-inserter of two left-linear functors `F` and `G`. The
structure arrow of `c ⊙ₗ X` is that of `X`, acted on by `c`, between the lineators of `F` and
`G`. -/
-- The structure arrow of `mk _ (μₗIso.symm ≪≫ mapIso ≪≫ μₗIso)` is the composite
-- `δₗ ≫ c ⊴ₗ e ≫ μₗ` in the private lemmas above by definition of these isomorphisms. The goals
-- name it as `(mk _ _).hom`, so the lemmas are applied with `by exact`, after the objects are
-- known.
instance monoidalLeftActionStruct : MonoidalLeftActionStruct C (IsoInserter F G) where
  actionObj c X := mk (c ⊙ₗ X.obj.obj) ((Functor.LeftLinear.μₗIso F c X.obj.obj).symm ≪≫
    (actionLeft E c).mapIso (diagonal X).iso ≪≫ Functor.LeftLinear.μₗIso G c X.obj.obj)
  actionHomLeft f X := ObjectProperty.homMk
    { hom := f ⊵ₗ X.obj.obj
      comm := by exact actionHomLeft_comm X.obj.hom f }
  actionHomRight c X Y φ := ObjectProperty.homMk
    { hom := c ⊴ₗ φ.hom.hom
      comm := by exact actionHomRight_comm X.obj.hom Y.obj.hom c φ.hom.hom φ.hom.comm }
  actionHom {_ _ X Y} f φ := ObjectProperty.homMk
    { hom := f ⊙ₗₘ φ.hom.hom
      comm := by exact actionHom_comm X.obj.hom Y.obj.hom f φ.hom.hom φ.hom.comm }
  actionAssocIso c c' X :=
    isoMk (αₗ c c' X.obj.obj) (by exact actionAssocIso_comm X.obj.hom c c')
  actionUnitIso X := isoMk (λₗ X.obj.obj) (by exact actionUnitIso_comm X.obj.hom)

/-- **The action on an iso-inserter.** If `C` acts on `D` and `E` and `F G : D ⥤ E` are left-linear,
then `C` acts on the category of objects `X` of `D` with an isomorphism `F X ≅ G X`. -/
-- A morphism of the iso-inserter is determined by its underlying morphism in `D`. The morphisms
-- underlying the data of `monoidalLeftActionStruct` are those of the action on `D`, by definition,
-- so every axiom is the same axiom for `D`.
instance monoidalLeftAction : MonoidalLeftAction C (IsoInserter F G) where
  actionHom_def _ _ := hom_ext (actionHom_def _ _)
  actionHomRight_id _ _ := hom_ext (actionHomRight_id _ _)
  id_actionHomLeft _ _ := hom_ext (id_actionHomLeft _ _)
  actionHom_comp _ _ _ _ := hom_ext (actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality _ _ _ := hom_ext (actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ := hom_ext (actionUnitIso_hom_naturality _)
  whiskerLeft_actionHomLeft _ _ _ _ _ := hom_ext (whiskerLeft_actionHomLeft _ _ _)
  whiskerRight_actionHomLeft _ _ _ := hom_ext (whiskerRight_actionHomLeft _ _ _)
  associator_actionHom _ _ _ _ := hom_ext (associator_actionHom _ _ _ _)
  leftUnitor_actionHom _ _ := hom_ext (leftUnitor_actionHom _ _)
  rightUnitor_actionHom _ _ := hom_ext (rightUnitor_actionHom _ _)

/-! The components of the action are read off from the definition of
`monoidalLeftActionStruct`. -/

@[simp]
theorem actionObj_obj_obj (c : C) (X : IsoInserter F G) : (c ⊙ₗ X).obj.obj = c ⊙ₗ X.obj.obj :=
  (rfl)

/-- The structure arrow of `c ⊙ₗ X` is that of `X`, acted on by `c`, between the lineators of `F`
and `G`. -/
@[simp]
theorem actionObj_obj_hom (c : C) (X : IsoInserter F G) :
    (c ⊙ₗ X).obj.hom = δₗ F c X.obj.obj ≫ c ⊴ₗ X.obj.hom ≫ μₗ G c X.obj.obj :=
  (rfl)

@[simp]
theorem actionHomLeft_hom_hom {c c' : C} (f : c ⟶ c') (X : IsoInserter F G) :
    (f ⊵ₗ X).hom.hom = f ⊵ₗ X.obj.obj :=
  (rfl)

@[simp]
theorem actionHomRight_hom_hom (c : C) {X Y : IsoInserter F G} (φ : X ⟶ Y) :
    (c ⊴ₗ φ).hom.hom = c ⊴ₗ φ.hom.hom :=
  (rfl)

@[simp]
theorem actionHom_hom_hom {c c' : C} (f : c ⟶ c') {X Y : IsoInserter F G} (φ : X ⟶ Y) :
    (f ⊙ₗₘ φ).hom.hom = f ⊙ₗₘ φ.hom.hom :=
  (rfl)

@[simp]
theorem actionAssocIso_hom_hom_hom (c c' : C) (X : IsoInserter F G) :
    (αₗ c c' X).hom.hom.hom = (αₗ c c' X.obj.obj).hom :=
  (rfl)

@[simp]
theorem actionAssocIso_inv_hom_hom (c c' : C) (X : IsoInserter F G) :
    (αₗ c c' X).inv.hom.hom = (αₗ c c' X.obj.obj).inv :=
  (rfl)

@[simp]
theorem actionUnitIso_hom_hom_hom (X : IsoInserter F G) :
    (λₗ[C] X).hom.hom.hom = (λₗ[C] X.obj.obj).hom :=
  (rfl)

@[simp]
theorem actionUnitIso_inv_hom_hom (X : IsoInserter F G) :
    (λₗ[C] X).inv.hom.hom = (λₗ[C] X.obj.obj).inv :=
  (rfl)

/-- The forgetful functor of the iso-inserter is left-linear, with identity lineators. -/
instance leftLinearForget : (forget F G).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  -- The forgetful functor takes the action on the iso-inserter to the one on `D` by definition, so
  -- that every axiom compares a morphism with itself.
  μₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity _ _ _ := by
    exact Category.comp_eq_comp_comp_of_eq_id rfl (actionHomRight_id _ _) rfl rfl
  μₗ_unitality _ := (Category.id_comp _).symm
  δₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity _ _ _ := by
    exact Category.comp_eq_comp_comp_of_eq_id rfl rfl (actionHomRight_id _ _) rfl
  δₗ_unitality_inv _ := (Category.comp_id _).symm
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

@[simp]
theorem forget_μₗ (c : C) (X : IsoInserter F G) : μₗ (forget F G) c X = 𝟙 _ := (rfl)

@[simp]
theorem forget_δₗ (c : C) (X : IsoInserter F G) : δₗ (forget F G) c X = 𝟙 _ := (rfl)

/-- The universal isomorphism `F X ≅ G X` over the iso-inserter is left-linear. -/
instance isLeftLinear_structureIso_hom :
    NatTrans.IsLeftLinear (structureIso F G).hom C where
  μₗ_comp_app c X := by
    have h : (μₗ F c X.obj.obj ≫ F.map (𝟙 (c ⊙ₗ X.obj.obj))) ≫
        δₗ F c X.obj.obj ≫ c ⊴ₗ X.obj.hom ≫ μₗ G c X.obj.obj =
          c ⊴ₗ X.obj.hom ≫ μₗ G c X.obj.obj ≫ G.map (𝟙 (c ⊙ₗ X.obj.obj)) := by simp
    rw [structureIso_hom_app, structureIso_hom_app, Functor.LaxLeftLinear.comp_μₗ,
      Functor.LaxLeftLinear.comp_μₗ, forget_μₗ, actionObj_obj_hom]
    -- The goal has `(forget F G).obj X` in place of `X.obj.obj`, which is the same by definition.
    exact h

section Lift

variable {J : Type*} [Category* J] [MonoidalLeftAction C J] (H : J ⥤ D) [H.LeftLinear C]
  (η : H ⋙ F ≅ H ⋙ G) [NatTrans.IsLeftLinear η.hom C]

private theorem lift_μₗ_comm (c : C) (j : J) :
    F.map (μₗ H c j) ≫ η.hom.app (c ⊙ₗ j) =
      (δₗ F c (H.obj j) ≫ c ⊴ₗ η.hom.app j ≫ μₗ G c (H.obj j)) ≫ G.map (μₗ H c j) := by
  have h := NatTrans.IsLeftLinear.μₗ_comp_app η.hom c j
  rw [Functor.LaxLeftLinear.comp_μₗ, Functor.LaxLeftLinear.comp_μₗ, Category.assoc] at h
  rw [← cancel_epi (μₗ F c (H.obj j)), h]
  simp

/-- The functor into the iso-inserter given by a left-linear functor `H` and a left-linear
isomorphism `H ⋙ F ≅ H ⋙ G` is left-linear, with the lineators of `H`. -/
-- The morphisms of `D` underlying the lineators and the action are those of `H` and of the action
-- on `D`, by definition, so every axiom is the same axiom for `H`.
instance leftLinearLift : (lift H η).LeftLinear C :=
  letI i (c : C) (j : J) : c ⊙ₗ (lift H η).obj j ≅ (lift H η).obj (c ⊙ₗ j) :=
    isoMk (Functor.LeftLinear.μₗIso H c j) (by exact lift_μₗ_comm H η c j)
  { μₗ c j := (i c j).hom
    δₗ c j := (i c j).inv
    μₗ_naturality_left f j := hom_ext (μₗ_naturality_left H f j)
    μₗ_naturality_right c _ _ f := hom_ext (μₗ_naturality_right H c f)
    μₗ_associativity c c' j := hom_ext (μₗ_associativity H c c' j)
    μₗ_unitality j := hom_ext (μₗ_unitality H j)
    δₗ_naturality_left f j := hom_ext (δₗ_naturality_left H f j)
    δₗ_naturality_right c _ _ f := hom_ext (δₗ_naturality_right H c f)
    δₗ_associativity c c' j := hom_ext (δₗ_associativity H c c' j)
    δₗ_unitality_inv j := hom_ext (δₗ_unitality_inv H j)
    μₗ_comp_δₗ c j := (i c j).hom_inv_id
    δₗ_comp_μₗ c j := (i c j).inv_hom_id }

/-- The lineator `μₗ` of a lift is that of the underlying functor. -/
@[simp]
theorem lift_μₗ_hom_hom (c : C) (j : J) : (μₗ (lift H η) c j).hom.hom = μₗ H c j :=
  (rfl)

/-- The lineator `δₗ` of a lift is that of the underlying functor. -/
@[simp]
theorem lift_δₗ_hom_hom (c : C) (j : J) : (δₗ (lift H η) c j).hom.hom = δₗ H c j :=
  (rfl)

end Lift

end CategoryTheory.Inserter.IsoInserter
