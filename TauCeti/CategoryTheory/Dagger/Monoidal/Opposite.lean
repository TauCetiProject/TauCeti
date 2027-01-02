/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Opposite.Linear

/-!
# The monoidal opposite of a dagger category

The monoidal opposite `Cᴹᵒᵖ` of a monoidal category `C` has the same objects and morphisms as `C`
and the reversed tensor product. It does not reverse morphisms, so a dagger on `C` is a dagger on
`Cᴹᵒᵖ`, with the same unitary morphisms. If the dagger of `C` is additive, conjugate-linear or
compatible with the tensor product, then so is that of `Cᴹᵒᵖ`.

## Main declarations

* `CategoryTheory.MonoidalOpposite.daggerCategory`: the dagger of `Cᴹᵒᵖ`, with
  `CategoryTheory.unmop_dagger` and `CategoryTheory.mop_dagger`.
* `CategoryTheory.isUnitary_unmop_iff`, `CategoryTheory.isUnitary_mop_iff`: a morphism of `Cᴹᵒᵖ` is
  unitary exactly when the underlying morphism of `C` is.
* the instances `TauCeti.DaggerPreadditive Cᴹᵒᵖ`, `TauCeti.DaggerLinear R Cᴹᵒᵖ` and
  `TauCeti.DaggerMonoidalCategory Cᴹᵒᵖ`, each from the same property of `C`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite TauCeti

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- The monoidal opposite of a dagger category is a dagger category, with the dagger of `C`. -/
instance MonoidalOpposite.daggerCategory : DaggerCategory Cᴹᵒᵖ where
  dagger f := (dagger f.unmop).mop
  dagger_id _ := Quiver.Hom.unmop_inj (by simp)
  dagger_comp _ _ := Quiver.Hom.unmop_inj (by simp)
  dagger_dagger _ := Quiver.Hom.unmop_inj (by simp)

/-- The dagger of a morphism of `Cᴹᵒᵖ` is the dagger of the underlying morphism of `C`. -/
@[simp]
theorem unmop_dagger {X Y : Cᴹᵒᵖ} (f : X ⟶ Y) : (dagger f).unmop = dagger f.unmop :=
  (rfl)

/-- The dagger of a morphism of `C`, as a morphism of `Cᴹᵒᵖ`, is the dagger in `Cᴹᵒᵖ`. -/
@[simp]
theorem mop_dagger {X Y : C} (f : X ⟶ Y) : (dagger f).mop = dagger f.mop :=
  (rfl)

/-- The functor `mopFunctor C : C ⥤ Cᴹᵒᵖ` preserves daggers. -/
instance : (mopFunctor C).PreservesDagger where
  map_dagger := mop_dagger

/-- The functor `unmopFunctor C : Cᴹᵒᵖ ⥤ C` preserves daggers. -/
instance : (unmopFunctor C).PreservesDagger where
  map_dagger := unmop_dagger

/-- A morphism of `Cᴹᵒᵖ` is unitary exactly when the underlying morphism of `C` is. -/
@[simp]
theorem isUnitary_unmop_iff {X Y : Cᴹᵒᵖ} (f : X ⟶ Y) : IsUnitary f.unmop ↔ IsUnitary f :=
  (unmopFunctor C).isUnitary_map_iff f

/-- A morphism of `C` is unitary in `Cᴹᵒᵖ` exactly when it is unitary in `C`. -/
@[simp]
theorem isUnitary_mop_iff {X Y : C} (f : X ⟶ Y) : IsUnitary f.mop ↔ IsUnitary f :=
  (mopFunctor C).isUnitary_map_iff f

namespace MonoidalOpposite

/-- If the dagger of `C` is additive, then so is the dagger of `Cᴹᵒᵖ`. -/
instance daggerPreadditive [Preadditive C] [DaggerPreadditive C] : DaggerPreadditive Cᴹᵒᵖ where
  dagger_add _ _ := Quiver.Hom.unmop_inj (by simp)

/-- If the dagger of `C` is conjugate-linear, then so is the dagger of `Cᴹᵒᵖ`. -/
instance daggerLinear (R : Type w) [Semiring R] [Star R] [Preadditive C] [Linear R C]
    [DaggerLinear R C] : DaggerLinear R Cᴹᵒᵖ where
  dagger_smul _ _ := Quiver.Hom.unmop_inj (by simp [dagger_smul])

/-- The monoidal opposite of a dagger monoidal category is a dagger monoidal category. -/
instance daggerMonoidalCategory [MonoidalCategory C] [DaggerMonoidalCategory C] :
    DaggerMonoidalCategory Cᴹᵒᵖ where
  dagger_whiskerLeft _ _ _ _ := Quiver.Hom.unmop_inj (by simp)
  dagger_whiskerRight _ _ := Quiver.Hom.unmop_inj (by simp)
  isUnitary_associator _ _ _ := (isUnitary_unmop_iff _).1 (by simp)
  isUnitary_leftUnitor _ := (isUnitary_unmop_iff _).1 (by simp)
  isUnitary_rightUnitor _ := (isUnitary_unmop_iff _).1 (by simp)

end MonoidalOpposite

end CategoryTheory
