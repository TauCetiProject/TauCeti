/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Inserter.Map
public import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful
import TauCeti.CategoryTheory.Monoidal.Functor.StructureMorphism
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# The monoidal structure on an inserter

Let `F G : C ⥤ D` be functors between monoidal categories, with `F` oplax monoidal and `G` lax
monoidal. The inserter of `F` and `G`, whose objects are the pairs of an object `X` of `C` and a
morphism `x : F X ⟶ G X`, is then a monoidal category. The tensor product of `(X, x)` and `(Y, y)`
is `X ⊗ Y` with the structure morphism
`F (X ⊗ Y) ⟶ F X ⊗ F Y ⟶ G X ⊗ G Y ⟶ G (X ⊗ Y)`.

## Main definitions

* `CategoryTheory.Inserter.monoidalCategory`: the monoidal structure on `Inserter F G`, for `F`
  oplax monoidal and `G` lax monoidal.
* `CategoryTheory.Inserter.projMonoidal`: the projection `Inserter F G ⥤ C` is monoidal.
* `CategoryTheory.Inserter.symmetricCategory`: the inserter is symmetric monoidal, for `F` braided,
  `G` lax braided, with `C` symmetric and `D` braided.

* `CategoryTheory.Inserter.liftMonoidal`: for monoidal `F` and lax monoidal `G`, a monoidal
  comparison `H ⋙ F ⟶ H ⋙ G` lifts a monoidal functor `H` to the inserter.
* `CategoryTheory.Inserter.IsoInserter.liftMonoidal`: for two monoidal functors, a monoidal
  comparison isomorphism lifts a monoidal functor to the iso-inserter.
* `CategoryTheory.Inserter.IsoInserter.mapMonoidal`: monoidal squares between pairs of monoidal
  functors induce a monoidal map of iso-inserters when the functor on objects is monoidal
  and the functor on structure arrows is lax monoidal.
* `CategoryTheory.Inserter.liftBraided`, `CategoryTheory.Inserter.IsoInserter.liftBraided` and
  `CategoryTheory.Inserter.IsoInserter.mapBraided`: under the respective monoidal hypotheses
  above, the lifts and the map preserve braidings when the functor on objects is braided.
  This assumes braided categories, braided `F` and lax braided `G` for the inserter, and braided
  defining functors for the iso-inserters. The functor on structure arrows remains lax monoidal.

## Main results

* `CategoryTheory.Inserter.ι_comp_proj_ε`, `ι_comp_proj_η`, `ι_comp_proj_μ` and `ι_comp_proj_δ`:
  the unit and tensor comparisons of the projection from a monoidal full subcategory
  of the inserter are identities.

* `CategoryTheory.Inserter.τ_isMonoidal`: for monoidal `F` and lax monoidal `G`, the universal
  comparison is monoidal. For two monoidal functors the same holds on the iso-inserter.

* `CategoryTheory.Inserter.isMonoidalIsIsoHom`: for `F` and `G` monoidal, the objects with
  invertible structure morphism are closed under tensor products and contain the unit.
  Thus `IsoInserter F G` inherits its monoidal structure as a full subcategory.

## References

* [nLab, *inserter*](https://ncatlab.org/nlab/show/inserter)
* The construction follows the monoidal structure of `TauCeti.FrobeniusModuleCat`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Inserter

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

section Monoidal

variable {F G : C ⥤ D} [F.OplaxMonoidal] [G.LaxMonoidal]

private theorem tensorObjHom_comm {x x' y y' : Inserter F G} (f : x ⟶ x') (g : y ⟶ y') :
    F.map (f.hom ⊗ₘ g.hom) ≫ Functor.tensorObjHom F G x'.hom y'.hom =
      Functor.tensorObjHom F G x.hom y.hom ≫ G.map (f.hom ⊗ₘ g.hom) := by
  rw [Functor.map_tensorHom_comp_tensorObjHom, f.comm, g.comm,
    Functor.tensorObjHom_comp_map_tensorHom]

/-- The tensor product, the unit and the structure isomorphisms of an inserter, over those of the
source category. -/
@[simps]
instance monoidalCategoryStruct : MonoidalCategoryStruct (Inserter F G) where
  tensorObj x y :=
    { obj := x.obj ⊗ y.obj
      hom := Functor.tensorObjHom F G x.hom y.hom }
  tensorUnit :=
    { obj := 𝟙_ C
      hom := η F ≫ ε G }
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, by exact tensorObjHom_comm f g⟩
  whiskerLeft x _ _ f := ⟨x.obj ◁ f.hom, by
    simpa using tensorObjHom_comm (𝟙 x) f⟩
  whiskerRight f y := ⟨f.hom ▷ y.obj, by
    simpa using tensorObjHom_comm f (𝟙 y)⟩
  associator x y z := mkIso (α_ x.obj y.obj z.obj)
    (by exact (Functor.tensorObjHom_tensorObjHom_comp_map_associator x.hom y.hom z.hom).symm)
  leftUnitor x := mkIso (λ_ x.obj)
    (by exact (Functor.tensorObjHom_η_comp_ε_comp_map_leftUnitor x.hom).symm)
  rightUnitor x := mkIso (ρ_ x.obj)
    (by exact (Functor.tensorObjHom_η_comp_ε_right_comp_map_rightUnitor x.hom).symm)

/-- The monoidal structure on the inserter of an oplax monoidal functor `F` and a lax monoidal
functor `G`. The structure morphism of `x ⊗ y` is
`F (X ⊗ Y) ⟶ F X ⊗ F Y ⟶ G X ⊗ G Y ⟶ G (X ⊗ Y)`. -/
instance monoidalCategory : MonoidalCategory (Inserter F G) :=
  Monoidal.induced (proj F G) { μIso := fun _ _ ↦ .refl _, εIso := .refl _ }

/-- The projection of an inserter to the source category is a monoidal functor. -/
instance projMonoidal : (proj F G).Monoidal :=
  Monoidal.fromInducedMonoidal (proj F G) { μIso := fun _ _ ↦ .refl _, εIso := .refl _ }

@[simp] theorem proj_ε : ε (proj F G) = 𝟙 (𝟙_ C) := (rfl)

@[simp] theorem proj_η : η (proj F G) = 𝟙 (𝟙_ C) := (rfl)

@[simp] theorem proj_μ (x y : Inserter F G) : μ (proj F G) x y = 𝟙 (x.obj ⊗ y.obj) := (rfl)

@[simp] theorem proj_δ (x y : Inserter F G) : δ (proj F G) x y = 𝟙 (x.obj ⊗ y.obj) := (rfl)

variable (P : ObjectProperty (Inserter F G)) [P.IsMonoidal]

-- Use these identities explicitly since the composite comparison lemmas already simplify.
/-- The projection from a monoidal full subcategory of an inserter preserves the unit strictly. -/
theorem ι_comp_proj_ε : ε (P.ι ⋙ proj F G) = 𝟙 (𝟙_ C) := by
  refine (comp_ε P.ι (proj F G)).trans ?_
  simp only [ObjectProperty.ι_ε, proj_ε]
  -- The inclusion and projection preserve the unit definitionally.
  erw [(proj F G).map_id, Category.comp_id]

/-- The inverse unit comparison of the restricted projection is the identity. -/
theorem ι_comp_proj_η : η (P.ι ⋙ proj F G) = 𝟙 (𝟙_ C) := by
  refine (comp_η P.ι (proj F G)).trans ?_
  simp only [ObjectProperty.ι_η, proj_η]
  -- The inclusion and projection preserve the unit definitionally.
  erw [(proj F G).map_id, Category.id_comp]

/-- The tensor comparison of the restricted projection is the identity. -/
theorem ι_comp_proj_μ (X Y : P.FullSubcategory) :
    μ (P.ι ⋙ proj F G) X Y = 𝟙 (X.obj.obj ⊗ Y.obj.obj) := by
  refine (comp_μ P.ι (proj F G) X Y).trans ?_
  simp only [ObjectProperty.ι_μ, proj_μ, ObjectProperty.ι_obj]
  -- The inclusion and projection preserve the tensor product definitionally.
  erw [(proj F G).map_id, Category.comp_id]

/-- The inverse tensor comparison of the restricted projection is the identity. -/
theorem ι_comp_proj_δ (X Y : P.FullSubcategory) :
    δ (P.ι ⋙ proj F G) X Y = 𝟙 (X.obj.obj ⊗ Y.obj.obj) := by
  refine (comp_δ P.ι (proj F G) X Y).trans ?_
  simp only [ObjectProperty.ι_δ, proj_δ, ObjectProperty.ι_obj]
  -- The inclusion and projection preserve the tensor product definitionally.
  erw [(proj F G).map_id, Category.id_comp]

end Monoidal

/-- For monoidal `F` and lax monoidal `G`, the universal comparison preserves unit and tensor. -/
instance τ_isMonoidal {F G : C ⥤ D} [F.Monoidal] [G.LaxMonoidal] :
    NatTrans.IsMonoidal (τ F G) where
  unit := by
    simp only [comp_ε, proj_ε, Functor.map_id, Category.comp_id, τ_app,
      monoidalCategoryStruct_tensorUnit_hom, Functor.Monoidal.ε_η_assoc]
  tensor x y := by
    simp only [comp_μ, proj_μ, Functor.map_id, Category.comp_id, τ_app, proj_obj,
      monoidalCategoryStruct_tensorObj_hom, Functor.tensorObjHom_def, Functor.Monoidal.μ_δ_assoc]

section Lift

variable {J : Type*} [Category* J] [MonoidalCategory J]
  {F G : C ⥤ D} [F.Monoidal] [G.LaxMonoidal]
  (H : J ⥤ C) [H.Monoidal] (t : H ⋙ F ⟶ H ⋙ G) [NatTrans.IsMonoidal t]

/-- A monoidal comparison lifts a strong monoidal functor to the inserter of a strong
monoidal functor and a lax monoidal functor. -/
instance liftMonoidal : (lift F G H t).Monoidal := by
  let i : lift F G H t ⋙ proj F G ≅ H := Iso.refl _
  -- The component laws for t give the squares for the inverse comparisons directly.
  refine (Functor.CoreMonoidal.ofFaithful i
    (mkIso (E := (lift F G H t).obj (𝟙_ J)) (E' := 𝟙_ (Inserter F G))
      (Functor.Monoidal.εIso H).symm ?_).symm
    (fun x y ↦ (mkIso (E := (lift F G H t).obj (x ⊗ y))
      (E' := (lift F G H t).obj x ⊗ (lift F G H t).obj y)
      (Functor.Monoidal.μIso H x y).symm ?_).symm) ?_ ?_).toMonoidal
  · exact Functor.map_η_comp_η_comp_ε t
  · exact Functor.map_δ_comp_tensorObjHom_app t x y
  · -- The projection of mkIso has the same endpoints as ε H by definition.
    change 𝟙 (𝟙_ C) ≫ ε H ≫ 𝟙 (H.obj (𝟙_ J)) = ε H
    simp
  · intro x y
    -- Projecting the tensor of the lifts gives the tensor in C by definition.
    change 𝟙 (H.obj x ⊗ H.obj y) ≫ μ H x y ≫ 𝟙 (H.obj (x ⊗ y)) =
      (𝟙 (H.obj x) ⊗ₘ 𝟙 (H.obj y)) ≫ μ H x y
    simp

open Functor.CoreMonoidal in
@[simp] theorem lift_ε_hom : (ε (lift F G H t)).hom = ε H := by
  unfold liftMonoidal
  rw [toMonoidal_toLaxMonoidal, toLaxMonoidal_ε]
  -- The lift followed by the projection is H by definition in the reflexive isomorphism.
  erw [ofFaithful_εIso (G := H)]
  exact mkIso_inv_hom _ (Functor.map_η_comp_η_comp_ε t)

open Functor.CoreMonoidal in
@[simp] theorem lift_η_hom : (η (lift F G H t)).hom = η H := by
  unfold liftMonoidal
  rw [toMonoidal_toOplaxMonoidal, toOplaxMonoidal_η]
  -- The lift followed by the projection is H by definition in the reflexive isomorphism.
  erw [ofFaithful_εIso (G := H)]
  exact mkIso_hom_hom _ _

open Functor.CoreMonoidal in
@[simp] theorem lift_μ_hom (x y : J) : (μ (lift F G H t) x y).hom = μ H x y := by
  unfold liftMonoidal
  rw [toMonoidal_toLaxMonoidal, toLaxMonoidal_μ]
  -- The lift followed by the projection is H by definition in the reflexive isomorphism.
  erw [ofFaithful_μIso (G := H)]
  exact mkIso_inv_hom _ (Functor.map_δ_comp_tensorObjHom_app t x y)

open Functor.CoreMonoidal in
@[simp] theorem lift_δ_hom (x y : J) : (δ (lift F G H t) x y).hom = δ H x y := by
  unfold liftMonoidal
  rw [toMonoidal_toOplaxMonoidal, toOplaxMonoidal_δ]
  -- The lift followed by the projection is H by definition in the reflexive isomorphism.
  erw [ofFaithful_μIso (G := H)]
  exact mkIso_hom_hom _ _

end Lift

section Braided

variable [BraidedCategory C] [BraidedCategory D] {F G : C ⥤ D} [F.Braided] [G.LaxBraided]

/-- The braiding on the inserter of a braided functor and a lax braided functor. -/
instance braidedCategory : BraidedCategory (Inserter F G) :=
  .ofFaithful (proj F G) fun x y ↦ mkIso (β_ x.obj y.obj) (by
    simpa only [monoidalCategoryStruct_tensorObj_hom] using
      Functor.map_braiding_hom_comp_tensorObjHom x.hom y.hom)

@[simp] theorem braiding_hom_hom (x y : Inserter F G) :
    (β_ x y).hom.hom = (β_ x.obj y.obj).hom := (rfl)

@[simp] theorem braiding_inv_hom (x y : Inserter F G) :
    (β_ x y).inv.hom = (β_ x.obj y.obj).inv := (rfl)

/-- The projection of an inserter to the source category is a braided functor. -/
instance projBraided : (proj F G).Braided where

/-- A braided functor with a monoidal comparison lifts to a braided functor into the inserter. -/
instance liftBraided {J : Type*} [Category* J] [MonoidalCategory J] [BraidedCategory J]
    (H : J ⥤ C) [H.Braided] (t : H ⋙ F ⟶ H ⋙ G) [NatTrans.IsMonoidal t] :
    (lift F G H t).Braided where
  braided x y := by
    apply hom_ext
    simp only [comp_hom, lift_μ_hom, lift_map_hom, braiding_hom_hom, lift_obj_obj]
    exact Functor.LaxBraided.braided (F := H) x y

end Braided

/-- The inserter of a braided functor and a lax braided functor from a symmetric monoidal
category to a braided monoidal category is symmetric monoidal. -/
instance symmetricCategory [SymmetricCategory C] [BraidedCategory D] {F G : C ⥤ D}
    [F.Braided] [G.LaxBraided] : SymmetricCategory (Inserter F G) :=
  .ofFaithful (proj F G)

/-- For monoidal functors `F` and `G`, the objects of the inserter whose structure morphism
`F X ⟶ G X` is invertible contain the unit and are closed under tensor products. -/
instance isMonoidalIsIsoHom {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] :
    ObjectProperty.IsMonoidal (fun x : Inserter F G ↦ IsIso x.hom) where
  prop_unit := by
    rw [monoidalCategoryStruct_tensorUnit_hom]
    infer_instance
  prop_tensor x y hx hy := by
    have : IsIso x.hom := hx
    have : IsIso y.hom := hy
    rw [monoidalCategoryStruct_tensorObj_hom]
    infer_instance

namespace IsoInserter

section Monoidal

variable {L R : C ⥤ D} [L.Monoidal] [R.Monoidal]

/-- Tensor the structure arrows between the two functors' tensor comparisons. -/
-- The generated simp rule gives tensorObjHom. Use this expanded formula explicitly.
theorem tensorObj_obj_hom (E F : IsoInserter L R) :
    (E ⊗ F).obj.hom = δ L E.obj.obj F.obj.obj ≫ (E.obj.hom ⊗ₘ F.obj.hom) ≫
      μ R E.obj.obj F.obj.obj :=
  (monoidalCategoryStruct_tensorObj_hom E.obj F.obj).trans (Functor.tensorObjHom_def _ _)

@[simp] theorem tensorUnit_obj_hom :
    (𝟙_ (IsoInserter L R)).obj.hom = η L ≫ ε R := (rfl)

-- Use these four identities explicitly in the two-square map. The composite functor
-- simp lemmas already simplify the comparisons.
theorem forget_μ (E F : IsoInserter L R) :
    μ (forget L R) E F = 𝟙 (E.obj.obj ⊗ F.obj.obj) :=
  ι_comp_proj_μ (fun X : Inserter L R ↦ IsIso X.hom) E F

/-- The inverse tensor comparison of the forgetful functor is the identity. -/
theorem forget_δ (E F : IsoInserter L R) :
    δ (forget L R) E F = 𝟙 (E.obj.obj ⊗ F.obj.obj) :=
  ι_comp_proj_δ (fun X : Inserter L R ↦ IsIso X.hom) E F

theorem forget_ε : ε (forget L R) = 𝟙 (𝟙_ C) :=
  ι_comp_proj_ε (fun X : Inserter L R ↦ IsIso X.hom)

/-- The inverse unit comparison of the forgetful functor is the identity. -/
theorem forget_η : η (forget L R) = 𝟙 (𝟙_ C) :=
  ι_comp_proj_η (fun X : Inserter L R ↦ IsIso X.hom)

section ForgetComp

variable {T : Type*} [Category* T] [MonoidalCategory T]
  (H : C ⥤ T) [H.LaxMonoidal]

-- Use these identities explicitly since the composite comparison lemmas already simplify.
/-- Precomposing with the iso-inserter projection preserves the unit comparison. -/
theorem forget_comp_ε :
    ε (forget L R ⋙ H) = ε H := by
  rw [comp_ε, forget_ε, Functor.map_id, Category.comp_id]

/-- The tensor comparison after projection is the comparison on the underlying objects. -/
theorem forget_comp_μ (E F : IsoInserter L R) :
    μ (forget L R ⋙ H) E F = μ H E.obj.obj F.obj.obj := by
  rw [comp_μ, forget_μ]
  -- The projection preserves tensor objects definitionally.
  exact (congrArg (μ H E.obj.obj F.obj.obj ≫ ·)
    (H.map_id (E.obj.obj ⊗ F.obj.obj))).trans (Category.comp_id _)

end ForgetComp

section ForgetCompOplax

variable {T : Type*} [Category* T] [MonoidalCategory T]
  (H : C ⥤ T) [H.OplaxMonoidal]

-- Use these identities explicitly since the composite comparison lemmas already simplify.
/-- Precomposing with the iso-inserter projection preserves the oplax unit comparison. -/
theorem forget_comp_η :
    η (forget L R ⋙ H) = η H := by
  rw [comp_η, forget_η]
  -- The projection preserves the unit definitionally.
  exact (congrArg (· ≫ η H) (H.map_id (𝟙_ C))).trans (Category.id_comp _)

/-- The oplax tensor comparison after projection is the comparison on the underlying objects. -/
theorem forget_comp_δ (E F : IsoInserter L R) :
    δ (forget L R ⋙ H) E F = δ H E.obj.obj F.obj.obj := by
  rw [comp_δ, forget_δ]
  -- The projection preserves tensor objects definitionally.
  exact (congrArg (· ≫ δ H E.obj.obj F.obj.obj)
    (H.map_id (E.obj.obj ⊗ F.obj.obj))).trans (Category.id_comp _)

end ForgetCompOplax

/-- For monoidal functors the universal isomorphism has monoidal forward map. -/
instance structureIso_hom_isMonoidal : NatTrans.IsMonoidal (structureIso L R).hom := by
  let i := ObjectProperty.ι (fun x : Inserter L R ↦ IsIso x.hom)
  have h : (structureIso L R).hom =
      (Functor.associator i (proj L R) L).hom ≫ Functor.whiskerLeft i (τ L R) ≫
        (Functor.associator i (proj L R) R).inv := by
    ext x
    simp [i]
  rw [h]
  infer_instance

section Lift

variable {J : Type*} [Category* J] [MonoidalCategory J] (H : J ⥤ C) [H.Monoidal]
  (e : H ⋙ L ≅ H ⋙ R)

/-- A monoidal isomorphism lifts a strong monoidal functor to the iso-inserter of two
strong monoidal functors. -/
instance liftMonoidal [he : NatTrans.IsMonoidal e.hom] : (lift H e).Monoidal := by
  unfold lift
  infer_instance

variable [NatTrans.IsMonoidal e.hom]

@[simp] theorem lift_ε_hom_hom : (ε (lift H e)).hom.hom = ε H := by
  unfold lift
  rw [ObjectProperty.lift_ε_hom, Inserter.lift_ε_hom]

@[simp] theorem lift_η_hom_hom : (η (lift H e)).hom.hom = η H := by
  unfold lift
  rw [ObjectProperty.lift_η_hom, Inserter.lift_η_hom]

@[simp] theorem lift_μ_hom_hom (x y : J) : (μ (lift H e) x y).hom.hom = μ H x y := by
  unfold lift
  rw [ObjectProperty.lift_μ_hom, Inserter.lift_μ_hom]

@[simp] theorem lift_δ_hom_hom (x y : J) : (δ (lift H e) x y).hom.hom = δ H x y := by
  unfold lift
  rw [ObjectProperty.lift_δ_hom, Inserter.lift_δ_hom]

end Lift

section Map

variable {C' D' : Type*} [Category* C'] [Category* D'] [MonoidalCategory C']
  [MonoidalCategory D'] {L' R' : C' ⥤ D'} [L'.Monoidal] [R'.Monoidal]
  (H : C ⥤ C') (G : D ⥤ D') [H.Monoidal] [G.LaxMonoidal]
  (α : L ⋙ G ≅ H ⋙ L') (β : R ⋙ G ≅ H ⋙ R')
  [NatTrans.IsMonoidal α.hom] [NatTrans.IsMonoidal β.hom]

/-- Monoidal squares induce a monoidal functor on iso-inserters when the functor on
underlying objects is strong monoidal and the functor on structure arrows is lax monoidal. -/
instance mapMonoidal : (map H G α β).Monoidal := by
  unfold map
  refine liftMonoidal _ _ (he := ?_)
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Iso.symm_hom]
  -- First compose the second square with the two associators at its ends.
  have hβ : NatTrans.IsMonoidal
      ((Functor.associator (forget L R) R G).hom ≫ Functor.whiskerLeft (forget L R) β.hom ≫
        (Functor.associator (forget L R) H R').inv) := by infer_instance
  have hG : NatTrans.IsMonoidal (Functor.whiskerRight (structureIso L R).hom G) :=
    NatTrans.IsMonoidal.whiskerRight _
  infer_instance

@[simp] theorem map_ε_hom_hom : (ε (map H G α β)).hom.hom = ε H := by
  unfold mapMonoidal map
  rw [lift_ε_hom_hom, forget_comp_ε]

@[simp] theorem map_η_hom_hom : (η (map H G α β)).hom.hom = η H := by
  unfold mapMonoidal map
  rw [lift_η_hom_hom, forget_comp_η]

@[simp] theorem map_μ_hom_hom (x y : IsoInserter L R) :
    (μ (map H G α β) x y).hom.hom = μ H x.obj.obj y.obj.obj := by
  unfold mapMonoidal map
  rw [lift_μ_hom_hom, forget_comp_μ]

@[simp] theorem map_δ_hom_hom (x y : IsoInserter L R) :
    (δ (map H G α β) x y).hom.hom = δ H x.obj.obj y.obj.obj := by
  unfold mapMonoidal map
  rw [lift_δ_hom_hom, forget_comp_δ]

end Map

end Monoidal

section Braided

variable [BraidedCategory C] [BraidedCategory D] {L R : C ⥤ D} [L.Braided] [R.Braided]

@[simp] theorem braiding_hom_hom_hom (X Y : IsoInserter L R) :
    (β_ X Y).hom.hom.hom = (β_ X.obj.obj Y.obj.obj).hom :=
  Inserter.braiding_hom_hom X.obj Y.obj

@[simp] theorem braiding_inv_hom_hom (X Y : IsoInserter L R) :
    (β_ X Y).inv.hom.hom = (β_ X.obj.obj Y.obj.obj).inv :=
  Inserter.braiding_inv_hom X.obj Y.obj

/-- A monoidal comparison isomorphism lifts a braided functor to the iso-inserter. -/
instance liftBraided {J : Type*} [Category* J] [MonoidalCategory J] [BraidedCategory J]
    (H : J ⥤ C) [H.Braided] (e : H ⋙ L ≅ H ⋙ R) [NatTrans.IsMonoidal e.hom] :
    (lift H e).Braided := by
  unfold lift
  infer_instance

/-- A map of iso-inserters along monoidal squares preserves braidings if the functor on
objects does. The functor on structure arrows need only be lax monoidal. -/
instance mapBraided {C' D' : Type*} [Category* C'] [Category* D'] [MonoidalCategory C']
    [MonoidalCategory D'] [BraidedCategory C'] [BraidedCategory D']
    {L' R' : C' ⥤ D'} [L'.Braided] [R'.Braided]
    (H : C ⥤ C') (G : D ⥤ D') [H.Braided] [G.LaxMonoidal]
    (α : L ⋙ G ≅ H ⋙ L') (β : R ⋙ G ≅ H ⋙ R')
    [NatTrans.IsMonoidal α.hom] [NatTrans.IsMonoidal β.hom] :
    (map H G α β).Braided where
  braided x y := by
    apply hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, map_μ_hom_hom,
      map_map_hom_hom, braiding_hom_hom_hom]
    exact Functor.LaxBraided.braided (F := H) x.obj.obj y.obj.obj

end Braided

end IsoInserter

end CategoryTheory.Inserter
