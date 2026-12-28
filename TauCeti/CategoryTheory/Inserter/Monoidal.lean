/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Inserter.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Functor.StructureMorphism

/-!
# Monoidal structure on the invertible part of an inserter

For strong monoidal functors `L R : C ⥤ D`, the objects of the inserter with invertible
structure arrow form a monoidal category. Tensoring the arrows uses the tensor
comparisons of the two functors. The projection to `C` is strictly monoidal.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Limits.CategoricalPullback

namespace CategoryTheory.Inserter

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

namespace IsoInserter

variable {L R : C ⥤ D} {E F E' F' : IsoInserter L R}

variable [MonoidalCategory C] [MonoidalCategory D] [L.Monoidal] [R.Monoidal]

/-- Tensor products and coherence maps are computed on the underlying objects of `C`. -/
instance : MonoidalCategoryStruct (IsoInserter L R) :=
  let tensor (E F : IsoInserter L R) : IsoInserter L R :=
    ⟨{ obj := E.obj.obj ⊗ F.obj.obj
       hom := (diagonal E ⊗ diagonal F).iso.hom },
      inferInstanceAs (IsIso (diagonal E ⊗ diagonal F).iso.hom)⟩
  let unit : IsoInserter L R :=
    ⟨{ obj := 𝟙_ C, hom := (𝟙_ (L ⊡ R)).iso.hom }, inferInstance⟩
  let tensorMap {E F E' F' : IsoInserter L R} (f : E ⟶ E') (g : F ⟶ F') :
      tensor E F ⟶ tensor E' F' :=
    ObjectProperty.homMk ⟨f.hom.hom ⊗ₘ g.hom.hom, by
      have h := (diagonalMap f ⊗ₘ diagonalMap g).w
      rw [Limits.CategoricalPullback.tensorHom_fst, Limits.CategoricalPullback.tensorHom_snd,
        diagonalMap_fst, diagonalMap_fst, diagonalMap_snd, diagonalMap_snd] at h
      exact h⟩
  { tensorObj := tensor
    tensorHom := tensorMap
    whiskerLeft E _ _ g := tensorMap (𝟙 E) g
    whiskerRight f F := tensorMap f (𝟙 F)
    tensorUnit := unit
    associator E F G := ObjectProperty.isoMk _ (Inserter.mkIso (α_ E.obj.obj F.obj.obj G.obj.obj)
      (α_ (diagonal E) (diagonal F) (diagonal G)).hom.w)
    leftUnitor E := ObjectProperty.isoMk _ (Inserter.mkIso (λ_ E.obj.obj) (λ_ (diagonal E)).hom.w)
    rightUnitor E := ObjectProperty.isoMk _
      (Inserter.mkIso (ρ_ E.obj.obj) (ρ_ (diagonal E)).hom.w) }

@[simp] theorem tensorObj_obj_obj (E F : IsoInserter L R) :
    (E ⊗ F).obj.obj = E.obj.obj ⊗ F.obj.obj := (rfl)

@[simp] theorem tensorUnit_obj_obj :
    (𝟙_ (IsoInserter L R)).obj.obj = 𝟙_ C := (rfl)

/-- Tensor the structure arrows between the two functors' tensor comparisons. -/
@[simp] theorem tensorObj_obj_hom (E F : IsoInserter L R) :
    (E ⊗ F).obj.hom = δ L E.obj.obj F.obj.obj ≫ (E.obj.hom ⊗ₘ F.obj.hom) ≫
      μ R E.obj.obj F.obj.obj := (rfl)

@[simp] theorem tensorUnit_obj_hom :
    (𝟙_ (IsoInserter L R)).obj.hom = η L ≫ ε R := (rfl)

@[simp] theorem associator_hom_hom_hom (E F G : IsoInserter L R) :
    (α_ E F G).hom.hom.hom = (α_ E.obj.obj F.obj.obj G.obj.obj).hom := (rfl)

@[simp] theorem associator_inv_hom_hom (E F G : IsoInserter L R) :
    (α_ E F G).inv.hom.hom = (α_ E.obj.obj F.obj.obj G.obj.obj).inv := (rfl)

@[simp] theorem leftUnitor_hom_hom_hom (E : IsoInserter L R) :
    (λ_ E).hom.hom.hom = (λ_ E.obj.obj).hom := (rfl)

@[simp] theorem leftUnitor_inv_hom_hom (E : IsoInserter L R) :
    (λ_ E).inv.hom.hom = (λ_ E.obj.obj).inv := (rfl)

@[simp] theorem rightUnitor_hom_hom_hom (E : IsoInserter L R) :
    (ρ_ E).hom.hom.hom = (ρ_ E.obj.obj).hom := (rfl)

@[simp] theorem rightUnitor_inv_hom_hom (E : IsoInserter L R) :
    (ρ_ E).inv.hom.hom = (ρ_ E.obj.obj).inv := (rfl)

@[simp] theorem tensorHom_hom_hom (f : E ⟶ E') (g : F ⟶ F') :
    (f ⊗ₘ g).hom.hom = f.hom.hom ⊗ₘ g.hom.hom := (rfl)

variable (L R) in
/-- The projection preserves tensor, unit and coherence maps on the nose. -/
def inducingFunctorData : Monoidal.InducingFunctorData (forget L R) where
  -- The identity comparisons here have endpoints that coincide after reducing
  -- the projection on tensor products and the unit, hence the use of erw.
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq f g := by
    erw [Category.id_comp, Category.comp_id]
    exact tensorHom_hom_hom f g
  -- Both whiskerings are defined as tensoring with the corresponding identity.
  whiskerLeft_eq E _ _ g := by
    change (forget L R).map (𝟙 E ⊗ₘ g) = _
    erw [Category.id_comp, Category.comp_id, ← id_tensorHom, ← CategoryTheory.Functor.map_id]
    exact tensorHom_hom_hom _ _
  whiskerRight_eq f F := by
    change (forget L R).map (f ⊗ₘ 𝟙 F) = _
    erw [Category.id_comp, Category.comp_id, ← tensorHom_id, ← CategoryTheory.Functor.map_id]
    exact tensorHom_hom_hom _ _
  associator_eq E F G := by
    dsimp only [Iso.trans, Iso.symm, tensorIso, Iso.refl]
    erw [id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]
    exact associator_hom_hom_hom E F G
  leftUnitor_eq E := by
    dsimp only [Iso.trans, Iso.symm, tensorIso, Iso.refl]
    erw [id_tensorHom_id, Category.id_comp, Category.id_comp]
    exact leftUnitor_hom_hom_hom E
  rightUnitor_eq E := by
    dsimp only [Iso.trans, Iso.symm, tensorIso, Iso.refl]
    erw [id_tensorHom_id, Category.id_comp, Category.id_comp]
    exact rightUnitor_hom_hom_hom E

/-- The monoidal structure induced by the faithful projection to `C`. -/
instance : MonoidalCategory (IsoInserter L R) :=
  Monoidal.induced (forget L R) (inducingFunctorData L R)

@[simp] theorem whiskerLeft_hom_hom (E : IsoInserter L R) (g : F ⟶ F') :
    (E ◁ g).hom.hom = E.obj.obj ◁ g.hom.hom := by
  rw [← id_tensorHom, tensorHom_hom_hom]
  exact id_tensorHom _ _

@[simp] theorem whiskerRight_hom_hom (f : E ⟶ E') (F : IsoInserter L R) :
    (f ▷ F).hom.hom = f.hom.hom ▷ F.obj.obj := by
  rw [← tensorHom_id, tensorHom_hom_hom]
  exact tensorHom_id _ _

instance : (forget L R).Monoidal :=
  Monoidal.fromInducedMonoidal (forget L R) (inducingFunctorData L R)

@[simp] theorem forget_μ (E F : IsoInserter L R) :
    μ (forget L R) E F = 𝟙 (E.obj.obj ⊗ F.obj.obj) := (rfl)

@[simp] theorem forget_δ (E F : IsoInserter L R) :
    δ (forget L R) E F = 𝟙 (E.obj.obj ⊗ F.obj.obj) := (rfl)

@[simp] theorem forget_ε : ε (forget L R) = 𝟙 (𝟙_ C) := (rfl)

@[simp] theorem forget_η : η (forget L R) = 𝟙 (𝟙_ C) := (rfl)

end IsoInserter

end CategoryTheory.Inserter

/-!
## The monoidal structure on an inserter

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

* `CategoryTheory.Inserter.isMonoidal_isIso_hom`: for `F` and `G` monoidal, the objects with
  invertible structure morphism are closed under tensor products and contain the unit.

## References

* [nLab, *inserter*](https://ncatlab.org/nlab/show/inserter)
* The construction follows the monoidal structure of `TauCeti.FrobeniusModuleCat`.
-/

section GeneralInserter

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
`F X ⟶ G X` is invertible contain the unit and are closed under tensor products.
This is used explicitly to avoid a second monoidal instance on `IsoInserter`. -/
theorem isMonoidal_isIso_hom {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] :
    ObjectProperty.IsMonoidal (fun x : Inserter F G ↦ IsIso x.hom) where
  prop_unit := by
    rw [monoidalCategoryStruct_tensorUnit_hom]
    infer_instance
  prop_tensor x y hx hy := by
    have : IsIso x.hom := hx
    have : IsIso y.hom := hy
    rw [monoidalCategoryStruct_tensorObj_hom]
    infer_instance

end CategoryTheory.Inserter

end GeneralInserter
