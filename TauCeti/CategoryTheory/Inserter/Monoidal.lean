/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Inserter.Basic
import TauCeti.CategoryTheory.Monoidal.Functor.StructureMorphism
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom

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

* `CategoryTheory.Inserter.IsoInserter.compositeLax`: for monoidal functors `L` and `R`,
  the lax monoidal structure on the composite of the forgetful functor with `L`.

## Main results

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

section Braided

variable [BraidedCategory C] [BraidedCategory D] {F G : C ⥤ D} [F.Braided] [G.LaxBraided]

/-- The braiding on the inserter of a braided functor and a lax braided functor. -/
instance braidedCategory : BraidedCategory (Inserter F G) :=
  .ofFaithful (proj F G) fun x y ↦ mkIso (β_ x.obj y.obj) (by
    simpa only [monoidalCategoryStruct_tensorObj_hom] using
      Functor.map_braiding_hom_comp_δ_tensorHom_μ x.hom y.hom)

@[simp] theorem braiding_hom_hom (x y : Inserter F G) :
    (β_ x y).hom.hom = (β_ x.obj y.obj).hom := (rfl)

@[simp] theorem braiding_inv_hom (x y : Inserter F G) :
    (β_ x y).inv.hom = (β_ x.obj y.obj).inv := (rfl)

/-- The projection of an inserter to the source category is a braided functor. -/
instance projBraided : (proj F G).Braided where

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

variable {L R : C ⥤ D} [L.Monoidal] [R.Monoidal]

variable (L R) in
/-- The composite lax monoidal structure on the left projection of the iso-inserter.
This abbreviation selects the instance before specializing the categories, as needed for
the generic fiber of a rational difference connection. -/
abbrev compositeLax : (forget L R ⋙ L).LaxMonoidal := inferInstance

/-- Tensor the structure arrows between the two functors' tensor comparisons. -/
-- The generated simp rule gives tensorObjHom. Use this expanded formula explicitly.
theorem tensorObj_obj_hom (E F : IsoInserter L R) :
    (E ⊗ F).obj.hom = δ L E.obj.obj F.obj.obj ≫ (E.obj.hom ⊗ₘ F.obj.hom) ≫
      μ R E.obj.obj F.obj.obj :=
  (monoidalCategoryStruct_tensorObj_hom E.obj F.obj).trans (Functor.tensorObjHom_def _ _)

@[simp] theorem tensorUnit_obj_hom :
    (𝟙_ (IsoInserter L R)).obj.hom = η L ≫ ε R := (rfl)

-- Keep these two explicit rewrites for difference connections. The composite functor
-- simp lemmas already simplify both comparison maps.
theorem forget_μ (E F : IsoInserter L R) :
    μ (forget L R) E F = 𝟙 (E.obj.obj ⊗ F.obj.obj) := by
  simp only [forget, comp_μ, ObjectProperty.ι_μ, Functor.map_id, Category.comp_id, proj_μ,
    ObjectProperty.ι_obj]

theorem forget_ε : ε (forget L R) = 𝟙 (𝟙_ C) := by
  simp only [forget, comp_ε, ObjectProperty.ι_ε, Functor.map_id, Category.comp_id, proj_ε]

/-- For monoidal functors the universal isomorphism has monoidal forward map. -/
instance structureIso_hom_isMonoidal : NatTrans.IsMonoidal (structureIso L R).hom where
  unit := by
    simp only [comp_ε, ObjectProperty.ι_ε, proj_ε, Functor.map_id, Category.comp_id,
      structureIso_hom_app, tensorUnit_obj_hom, Functor.Monoidal.ε_η_assoc]
  tensor x y := by
    simp only [comp_μ, ObjectProperty.ι_μ, proj_μ, Functor.map_id, Category.comp_id,
      Functor.comp_obj, ObjectProperty.ι_obj, proj_obj, structureIso_hom_app, tensorObj_obj_hom,
      Functor.Monoidal.μ_δ_assoc]

end IsoInserter

end CategoryTheory.Inserter
