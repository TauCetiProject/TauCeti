/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Inserter.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Functor.StructureMorphism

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

## Main results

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

/-- The tensor product, the unit and the structure isomorphisms of an inserter, over those of the
source category. -/
@[simps]
instance monoidalCategoryStruct : MonoidalCategoryStruct (Inserter F G) where
  tensorObj x y :=
    { obj := x.obj ⊗ y.obj
      hom := δ F x.obj y.obj ≫ (x.hom ⊗ₘ y.hom) ≫ μ G x.obj y.obj }
  tensorUnit :=
    { obj := 𝟙_ C
      hom := η F ≫ ε G }
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, by exact Functor.map_tensorHom_comp_δ_tensorHom_μ f.comm g.comm⟩
  whiskerLeft x _ _ f := ⟨x.obj ◁ f.hom, by
    simpa using Functor.map_tensorHom_comp_δ_tensorHom_μ (comm (𝟙 x)) f.comm⟩
  whiskerRight f y := ⟨f.hom ▷ y.obj, by
    simpa using Functor.map_tensorHom_comp_δ_tensorHom_μ f.comm (comm (𝟙 y))⟩
  associator x y z := mkIso (α_ x.obj y.obj z.obj)
    (by exact Functor.map_associator_hom_comp_δ_tensorHom_μ x.hom y.hom z.hom)
  leftUnitor x := mkIso (λ_ x.obj) (by exact Functor.map_leftUnitor_hom_comp x.hom)
  rightUnitor x := mkIso (ρ_ x.obj) (by exact Functor.map_rightUnitor_hom_comp x.hom)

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

section Braided

variable [BraidedCategory C] [BraidedCategory D] {F G : C ⥤ D} [F.Braided] [G.LaxBraided]

private theorem braiding_comm (x y : Inserter F G) :
    F.map (β_ x.obj y.obj).hom ≫ (y ⊗ x).hom = (x ⊗ y).hom ≫ G.map (β_ x.obj y.obj).hom := by
  simp only [monoidalCategoryStruct_tensorObj_hom, Category.assoc]
  rw [← Functor.δ_braiding_assoc, Functor.LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc]

/-- The braiding on the inserter of a braided functor and a lax braided functor. -/
instance braidedCategory : BraidedCategory (Inserter F G) :=
  .ofFaithful (proj F G) fun x y ↦ mkIso (β_ x.obj y.obj) (by exact braiding_comm x y)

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

/-- Tensor the structure arrows between the two functors' tensor comparisons. -/
@[simp] theorem tensorObj_obj_hom (E F : IsoInserter L R) :
    (E ⊗ F).obj.hom = δ L E.obj.obj F.obj.obj ≫ (E.obj.hom ⊗ₘ F.obj.hom) ≫
      μ R E.obj.obj F.obj.obj := (rfl)

@[simp] theorem tensorUnit_obj_hom :
    (𝟙_ (IsoInserter L R)).obj.hom = η L ≫ ε R := (rfl)

/-- The composite of the full subcategory inclusion and the inserter projection is monoidal. -/
instance : (forget L R).Monoidal :=
  inferInstanceAs (ObjectProperty.ι _ ⋙ Inserter.proj L R).Monoidal

-- Keep these two explicit rewrites for difference connections. The composite functor
-- simp lemmas already simplify both comparison maps.
theorem forget_μ (E F : IsoInserter L R) :
    μ (forget L R) E F = 𝟙 (E.obj.obj ⊗ F.obj.obj) := by
  simp only [forget, comp_μ, ObjectProperty.ι_μ, Functor.map_id, Category.comp_id, proj_μ,
    ObjectProperty.ι_obj]

theorem forget_ε : ε (forget L R) = 𝟙 (𝟙_ C) := by
  simp only [forget, comp_ε, ObjectProperty.ι_ε, Functor.map_id, Category.comp_id, proj_ε]

end IsoInserter

end CategoryTheory.Inserter
