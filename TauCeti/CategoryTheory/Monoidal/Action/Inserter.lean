/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.UniversalProperty
public import TauCeti.CategoryTheory.Monoidal.Action.FullSubcategory

/-!
# The action on an inserter of linear functors

Let a monoidal category `C` act on the left on `D` and `E`, and let `F G : D ⥤ E` be functors, `F`
oplax left-linear and `G` lax left-linear. Then `C` acts on the inserter of `F` and `G`, the
category of objects `X` of `D` with a morphism `e : F X ⟶ G X`. The object `c` sends `(X, e)` to
`c ⊙ₗ X` with the morphism

`F (c ⊙ₗ X) ⟶ c ⊙ₗ F X ⟶ c ⊙ₗ G X ⟶ G (c ⊙ₗ X)`

given by `e` and the lineators of `F` and `G`. If `F` and `G` are left-linear, this is an
isomorphism if `e` is, so that `C` also acts on the iso-inserter of `F` and `G`, a full subcategory.

## Main declarations

* `CategoryTheory.Inserter.monoidalLeftAction`: the action on the inserter;
* `CategoryTheory.Inserter.leftLinearProj`: the projection to `D` is left-linear, with identity
  lineators;
* `CategoryTheory.Inserter.isLeftLinear_τ`: the universal transformation `F X ⟶ G X` is left-linear;
* `CategoryTheory.Inserter.leftLinearLift`: the functor into the inserter given by a left-linear
  functor `H` and a left-linear transformation `H ⋙ F ⟶ H ⋙ G` is left-linear, with the lineators
  of `H`. If `H` is lax left-linear, so is the lift (`CategoryTheory.Inserter.laxLeftLinearLift`);
* `CategoryTheory.Inserter.isStableUnderLeftAction_isIso`: the iso-inserter is stable under the
  action. So it has the action of `ObjectProperty.fullSubcategoryMonoidalLeftAction`, for which its
  projection to `D` is left-linear;
* `CategoryTheory.Inserter.IsoInserter.leftLinearLift`: lifts to the iso-inserter are left-linear.
-/

public noncomputable section

namespace CategoryTheory.Inserter

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  [MonoidalLeftAction C D] {E : Type*} [Category* E] [MonoidalLeftAction C E] {F G : D ⥤ E}

section Action

variable [F.OplaxLeftLinear C] [G.LaxLeftLinear C]

private theorem actionHomRight_comm (c : C) {X Y : Inserter F G} (φ : X ⟶ Y) :
    F.map (c ⊴ₗ φ.hom) ≫ δₗ F c Y.obj ≫ c ⊴ₗ Y.hom ≫ μₗ G c Y.obj =
      (δₗ F c X.obj ≫ c ⊴ₗ X.hom ≫ μₗ G c X.obj) ≫ G.map (c ⊴ₗ φ.hom) := by
  simp only [δₗ_naturality_right_assoc, ← actionHomRight_comp_assoc, φ.comm, Category.assoc,
    ← μₗ_naturality_right]

private theorem actionHomLeft_comm {c c' : C} (f : c ⟶ c') (X : Inserter F G) :
    F.map (f ⊵ₗ X.obj) ≫ δₗ F c' X.obj ≫ c' ⊴ₗ X.hom ≫ μₗ G c' X.obj =
      (δₗ F c X.obj ≫ c ⊴ₗ X.hom ≫ μₗ G c X.obj) ≫ G.map (f ⊵ₗ X.obj) := by
  simp only [δₗ_naturality_left_assoc, Category.assoc, ← μₗ_naturality_left,
    action_exchange_assoc]

private theorem actionHom_comm {c c' : C} (f : c ⟶ c') {X Y : Inserter F G} (φ : X ⟶ Y) :
    F.map (f ⊙ₗₘ φ.hom) ≫ δₗ F c' Y.obj ≫ c' ⊴ₗ Y.hom ≫ μₗ G c' Y.obj =
      (δₗ F c X.obj ≫ c ⊴ₗ X.hom ≫ μₗ G c X.obj) ≫ G.map (f ⊙ₗₘ φ.hom) := by
  rw [actionHom_def, F.map_comp, G.map_comp, Category.assoc, actionHomRight_comm c' φ,
    ← Category.assoc, actionHomLeft_comm, Category.assoc]

private theorem actionAssocIso_comm (c c' : C) (X : Inserter F G) :
    F.map (αₗ c c' X.obj).hom ≫ δₗ F c (c' ⊙ₗ X.obj) ≫
        c ⊴ₗ (δₗ F c' X.obj ≫ c' ⊴ₗ X.hom ≫ μₗ G c' X.obj) ≫ μₗ G c (c' ⊙ₗ X.obj) =
      (δₗ F (c ⊗ c') X.obj ≫ (c ⊗ c') ⊴ₗ X.hom ≫ μₗ G (c ⊗ c') X.obj) ≫
        G.map (αₗ c c' X.obj).hom := by
  simp only [actionHomRight_comp, Category.assoc, μₗ_associativity, tensor_actionHomRight,
    Iso.inv_hom_id_assoc, δₗ_associativity_assoc]

private theorem actionUnitIso_comm (X : Inserter F G) :
    F.map (λₗ[C] X.obj).hom ≫ X.hom =
      (δₗ F (𝟙_ C) X.obj ≫ 𝟙_ C ⊴ₗ X.hom ≫ μₗ G (𝟙_ C) X.obj) ≫ G.map (λₗ[C] X.obj).hom := by
  simp only [Category.assoc, ← μₗ_unitality, ← actionUnitIso_hom_naturality,
    δₗ_unitality_hom_assoc]

/-- The data of the action of `C` on the inserter of an oplax left-linear functor `F` and a lax
left-linear functor `G`. The structure arrow of `c ⊙ₗ X` is that of `X`, acted on by `c`, between
the lineators of `F` and `G`. -/
@[simps]
instance monoidalLeftActionStruct : MonoidalLeftActionStruct C (Inserter F G) where
  actionObj c X :=
    { obj := c ⊙ₗ X.obj
      hom := δₗ F c X.obj ≫ c ⊴ₗ X.hom ≫ μₗ G c X.obj }
  actionHomLeft f X := { hom := f ⊵ₗ X.obj, comm := by exact actionHomLeft_comm f X }
  actionHomRight c _ _ φ := { hom := c ⊴ₗ φ.hom, comm := by exact actionHomRight_comm c φ }
  actionHom f φ := { hom := f ⊙ₗₘ φ.hom, comm := by exact actionHom_comm f φ }
  actionAssocIso c c' X := mkIso (αₗ c c' X.obj) (by exact actionAssocIso_comm c c' X)
  actionUnitIso X := mkIso (λₗ X.obj) (by exact actionUnitIso_comm X)

/-- **The action on an inserter.** If `C` acts on `D` and `E`, and `F G : D ⥤ E` are oplax and lax
left-linear, then `C` acts on the category of objects `X` of `D` with a morphism `F X ⟶ G X`. -/
instance monoidalLeftAction : MonoidalLeftAction C (Inserter F G) where
  actionHom_def _ _ := by ext; simp [actionHom_def]
  actionAssocIso_hom_naturality _ _ _ := by ext; simp [actionAssocIso_hom_naturality]

/-- The projection of the inserter is left-linear, with identity lineators. -/
instance leftLinearProj : (proj F G).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

@[simp]
theorem proj_μₗ (c : C) (X : Inserter F G) : μₗ (proj F G) c X = 𝟙 _ := (rfl)

@[simp]
theorem proj_δₗ (c : C) (X : Inserter F G) : δₗ (proj F G) c X = 𝟙 _ := (rfl)

section FullSubcategory

/-! The structure isomorphisms of the action on a full subcategory of the inserter, such as the
iso-inserter, are those of the action on `D`. These are not `simp` lemmas, because `simp` proves
them. -/

variable {P : ObjectProperty (Inserter F G)} [P.IsStableUnderLeftAction C]

/-- The associativity isomorphism of the action, on the underlying objects of `D`. -/
theorem actionAssocIso_hom_hom_hom (c c' : C) (X : P.FullSubcategory) :
    (αₗ c c' X).hom.hom.hom = (αₗ c c' X.obj.obj).hom := by
  simp

/-- The inverse of the associativity isomorphism of the action, on the underlying objects. -/
theorem actionAssocIso_inv_hom_hom (c c' : C) (X : P.FullSubcategory) :
    (αₗ c c' X).inv.hom.hom = (αₗ c c' X.obj.obj).inv := by
  simp

/-- The unit isomorphism of the action, on the underlying objects of `D`. -/
theorem actionUnitIso_hom_hom_hom (X : P.FullSubcategory) :
    (λₗ[C] X).hom.hom.hom = (λₗ[C] X.obj.obj).hom := by
  simp

/-- The inverse of the unit isomorphism of the action, on the underlying objects. -/
theorem actionUnitIso_inv_hom_hom (X : P.FullSubcategory) :
    (λₗ[C] X).inv.hom.hom = (λₗ[C] X.obj.obj).inv := by
  simp

end FullSubcategory

end Action

section LeftLinear

variable [F.LeftLinear C] [G.LaxLeftLinear C]

/-- The universal transformation `F X ⟶ G X` over the inserter is left-linear. -/
instance isLeftLinear_τ : NatTrans.IsLeftLinear (τ F G) C where
  μₗ_comp_app c X := by simp

variable {J : Type*} [Category* J] [MonoidalLeftAction C J] (H : J ⥤ D)

section Lift

private theorem lift_μₗ_comm [H.LaxLeftLinear C] (η : H ⋙ F ⟶ H ⋙ G) [NatTrans.IsLeftLinear η C]
    (c : C) (j : J) :
    F.map (μₗ H c j) ≫ η.app (c ⊙ₗ j) =
      (δₗ F c (H.obj j) ≫ c ⊴ₗ η.app j ≫ μₗ G c (H.obj j)) ≫ G.map (μₗ H c j) := by
  have h := NatTrans.IsLeftLinear.μₗ_comp_app η c j
  rw [Functor.LaxLeftLinear.comp_μₗ, Functor.LaxLeftLinear.comp_μₗ, Category.assoc] at h
  rw [Category.assoc, Category.assoc, ← h, Functor.LeftLinear.δₗ_comp_μₗ_assoc]

variable (η : H ⋙ F ⟶ H ⋙ G)

/-- The functor into the inserter given by a lax left-linear functor `H` and a left-linear
transformation `H ⋙ F ⟶ H ⋙ G` is lax left-linear, with the lineators of `H`. -/
-- The morphism of `D` underlying `(lift F G H η).map f` is `H.map f`, and the action is that on
-- `D`, by definition. So the axioms are those of `H`, here and in `leftLinearLift`.
instance laxLeftLinearLift [H.LaxLeftLinear C] [NatTrans.IsLeftLinear η C] :
    (lift F G H η).LaxLeftLinear C where
  μₗ c j := { hom := μₗ H c j, comm := by exact lift_μₗ_comm H η c j }
  μₗ_naturality_left f j := hom_ext (μₗ_naturality_left H f j)
  μₗ_naturality_right c _ _ f := hom_ext (μₗ_naturality_right H c f)
  μₗ_associativity c c' j := hom_ext (μₗ_associativity H c c' j)
  μₗ_unitality j := hom_ext (μₗ_unitality H j)

/-- The lineator `μₗ` of a lift is that of the underlying functor. -/
@[simp]
theorem lift_μₗ_hom [H.LaxLeftLinear C] [NatTrans.IsLeftLinear η C] (c : C) (j : J) :
    (μₗ (lift F G H η) c j).hom = μₗ H c j :=
  (rfl)

variable [H.LeftLinear C] [NatTrans.IsLeftLinear η C]

private theorem lift_δₗ_comm (c : C) (j : J) :
    F.map (δₗ H c j) ≫ δₗ F c (H.obj j) ≫ c ⊴ₗ η.app j ≫ μₗ G c (H.obj j) =
      η.app (c ⊙ₗ j) ≫ G.map (δₗ H c j) := by
  have h := NatTrans.IsLeftLinear.μₗ_comp_app η c j
  rw [Functor.LaxLeftLinear.comp_μₗ, Functor.LaxLeftLinear.comp_μₗ, Category.assoc] at h
  have h' : c ⊴ₗ η.app j ≫ μₗ G c (H.obj j) = μₗ F c (H.obj j) ≫ F.map (μₗ H c j) ≫
      η.app (c ⊙ₗ j) ≫ G.map (δₗ H c j) := by
    rw [reassoc_of% h, ← G.map_comp, Functor.LeftLinear.μₗ_comp_δₗ, G.map_id, Category.comp_id]
  rw [h', Functor.LeftLinear.δₗ_comp_μₗ_assoc, ← F.map_comp_assoc, Functor.LeftLinear.δₗ_comp_μₗ,
    F.map_id, Category.id_comp]

/-- The functor into the inserter given by a left-linear functor `H` and a left-linear
transformation `H ⋙ F ⟶ H ⋙ G` is left-linear, with the lineators of `H`. -/
instance leftLinearLift : (lift F G H η).LeftLinear C where
  δₗ c j := { hom := δₗ H c j, comm := by exact lift_δₗ_comm H η c j }
  δₗ_naturality_left f j := hom_ext (δₗ_naturality_left H f j)
  δₗ_naturality_right c _ _ f := hom_ext (δₗ_naturality_right H c f)
  δₗ_associativity c c' j := hom_ext (δₗ_associativity H c c' j)
  δₗ_unitality_inv j := hom_ext (δₗ_unitality_inv H j)
  μₗ_comp_δₗ c j := hom_ext (Functor.LeftLinear.μₗ_comp_δₗ H c j)
  δₗ_comp_μₗ c j := hom_ext (Functor.LeftLinear.δₗ_comp_μₗ H c j)

/-- The lineator `δₗ` of a lift is that of the underlying functor. -/
@[simp]
theorem lift_δₗ_hom (c : C) (j : J) : (δₗ (lift F G H η) c j).hom = δₗ H c j :=
  (rfl)

end Lift

end LeftLinear

section IsoInserter

variable [F.LeftLinear C] [G.LeftLinear C]

/-- If `F` and `G` are left-linear, the iso-inserter is stable under the action on the inserter. -/
instance isStableUnderLeftAction_isIso :
    ObjectProperty.IsStableUnderLeftAction C (fun X : Inserter F G ↦ IsIso X.hom) where
  prop_actionObj c X hX :=
    haveI : IsIso X.hom := hX
    ((Functor.LeftLinear.μₗIso F c X.obj).symm ≪≫ (actionLeft E c).mapIso (asIso X.hom) ≪≫
      Functor.LeftLinear.μₗIso G c X.obj).isIso_hom

namespace IsoInserter

/-- The universal isomorphism `F X ≅ G X` over the iso-inserter is left-linear. -/
instance isLeftLinear_structureIso_hom :
    NatTrans.IsLeftLinear (structureIso F G).hom C where
  μₗ_comp_app c X := by simp

variable {J : Type*} [Category* J] [MonoidalLeftAction C J] (H : J ⥤ D)
  (η : H ⋙ F ≅ H ⋙ G)

/-- The functor into the iso-inserter given by a lax left-linear functor `H` and a left-linear
isomorphism `H ⋙ F ≅ H ⋙ G` is lax left-linear, with the lineators of `H`. -/
instance laxLeftLinearLift [H.LaxLeftLinear C] [NatTrans.IsLeftLinear η.hom C] :
    (lift H η).LaxLeftLinear C :=
  -- This is the definition of `lift H η`.
  inferInstanceAs ((ObjectProperty.lift _ (Inserter.lift F G H η.hom) _).LaxLeftLinear C)

/-- The lineator `μₗ` of a lift is that of the underlying functor. -/
@[simp]
theorem lift_μₗ_hom_hom [H.LaxLeftLinear C] [NatTrans.IsLeftLinear η.hom C] (c : C) (j : J) :
    (μₗ (lift H η) c j).hom.hom = μₗ H c j :=
  -- The lineators of `lift H η` are those of the lift to the full subcategory, by definition.
  (congrArg Hom.hom (ObjectProperty.lift_μₗ_hom _ (Inserter.lift F G H η.hom) _ c j)).trans
    (lift_μₗ_hom H η.hom c j)

variable [H.LeftLinear C] [NatTrans.IsLeftLinear η.hom C]

/-- The functor into the iso-inserter given by a left-linear functor `H` and a left-linear
isomorphism `H ⋙ F ≅ H ⋙ G` is left-linear, with the lineators of `H`. -/
instance leftLinearLift : (lift H η).LeftLinear C :=
  -- This is the definition of `lift H η`.
  inferInstanceAs ((ObjectProperty.lift _ (Inserter.lift F G H η.hom) _).LeftLinear C)

/-- The lineator `δₗ` of a lift is that of the underlying functor. -/
@[simp]
theorem lift_δₗ_hom_hom (c : C) (j : J) : (δₗ (lift H η) c j).hom.hom = δₗ H c j :=
  -- As for `lift_μₗ_hom_hom`.
  (congrArg Hom.hom (ObjectProperty.lift_δₗ_hom _ (Inserter.lift F G H η.hom) _ c j)).trans
    (lift_δₗ_hom H η.hom c j)

end IsoInserter

end IsoInserter

end CategoryTheory.Inserter
