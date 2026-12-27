/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal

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

/-- The full subcategory of the inserter on invertible structure arrows. -/
abbrev IsoInserter (L R : C ⥤ D) :=
  ObjectProperty.FullSubcategory (fun E : Inserter L R ↦ IsIso E.hom)

namespace IsoInserter

variable {L R : C ⥤ D} {E F E' F' : IsoInserter L R}

/-- The projection which forgets the invertible structure arrow. -/
abbrev forget (L R : C ⥤ D) : IsoInserter L R ⥤ C :=
  ObjectProperty.ι (fun E : Inserter L R ↦ IsIso E.hom) ⋙ Inserter.proj L R

/-- The two components coincide on the diagonal. The monoidal structure on the
categorical pullback supplies the naturality squares for the coherence maps. -/
-- The tensor structure uses the two components definitionally as the same object.
@[expose, simps! fst snd iso_hom] def diagonal (E : IsoInserter L R) : L ⊡ R :=
  haveI : IsIso E.obj.hom := E.property
  ⟨E.obj.obj, E.obj.obj, asIso E.obj.hom⟩

/-- The map between diagonal objects induced by an inserter morphism. -/
-- Both components must reduce to the same arrow in the tensor naturality square.
@[expose, simps! fst snd] def diagonalMap (f : E ⟶ E') : diagonal E ⟶ diagonal E' :=
  ⟨f.hom.hom, f.hom.hom, f.hom.comm⟩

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
    ObjectProperty.homMk ⟨f.hom.hom ⊗ₘ g.hom.hom, (diagonalMap f ⊗ₘ diagonalMap g).w⟩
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
