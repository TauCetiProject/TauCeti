/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Frobenius
public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic

/-!
# Dagger Frobenius objects under dagger tensor functors

Let `F : C ⥤ D` be a dagger tensor functor: a dagger-preserving functor with a lax monoidal
structure whose comparison maps are unitary. The image of a dagger Frobenius object is one. The
Frobenius equations are stated for an arbitrary action `X ⊗ Q ⟶ X` or `P ⊗ X ⟶ X` in place of the
multiplication, so that they apply to bimodules as well.

## Main declarations

* `CategoryTheory.Functor.frobenius_right_map`, `CategoryTheory.Functor.frobenius_left_map`: `F`
  preserves the Frobenius equation of a right, respectively a left action.
* `CategoryTheory.Functor.daggerFrobeniusObj_obj`: the image of a dagger Frobenius object is a
  dagger Frobenius object.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj Obj

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [DaggerCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.IsUnitaryMonoidal] [F.PreservesDagger]

/-- The Frobenius equation `r†r = (r ⊗ 1)(1 ⊗ m†)` is preserved by `F`. -/
theorem frobenius_right_map {X Q : C} {r : X ⊗ Q ⟶ X} {m : Q ⊗ Q ⟶ Q}
    (h : r ≫ dagger r = X ◁ dagger m ≫ (α_ X Q Q).inv ≫ r ▷ Q) :
    (LaxMonoidal.μ F X Q ≫ F.map r) ≫ dagger (LaxMonoidal.μ F X Q ≫ F.map r) =
      F.obj X ◁ dagger (LaxMonoidal.μ F Q Q ≫ F.map m) ≫ (α_ (F.obj X) (F.obj Q) (F.obj Q)).inv ≫
        (LaxMonoidal.μ F X Q ≫ F.map r) ▷ F.obj Q := by
  let := Functor.Monoidal.ofLaxMonoidal F
  simp only [dagger_comp, Functor.Monoidal.dagger_μ, ← Functor.map_dagger, Category.assoc,
    ← F.map_comp_assoc, h]
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.map_dagger, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

/-- The Frobenius equation `l†l = (1 ⊗ l)(m† ⊗ 1)` is preserved by `F`. -/
theorem frobenius_left_map {P X : C} {l : P ⊗ X ⟶ X} {m : P ⊗ P ⟶ P}
    (h : l ≫ dagger l = dagger m ▷ X ≫ (α_ P P X).hom ≫ P ◁ l) :
    (LaxMonoidal.μ F P X ≫ F.map l) ≫ dagger (LaxMonoidal.μ F P X ≫ F.map l) =
      dagger (LaxMonoidal.μ F P P ≫ F.map m) ▷ F.obj X ≫ (α_ (F.obj P) (F.obj P) (F.obj X)).hom ≫
        F.obj P ◁ (LaxMonoidal.μ F P X ≫ F.map l) := by
  let := Functor.Monoidal.ofLaxMonoidal F
  simp only [dagger_comp, Functor.Monoidal.dagger_μ, ← Functor.map_dagger, Category.assoc,
    ← F.map_comp_assoc, h]
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.map_dagger, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

/-- The image of a dagger Frobenius object is a dagger Frobenius object. -/
instance daggerFrobeniusObj_obj {Q : C} [MonObj Q] [DaggerFrobeniusObj Q] :
    DaggerFrobeniusObj (F.obj Q) where
  frobenius_right := F.frobenius_right_map (DaggerFrobeniusObj.frobenius_right Q)

end CategoryTheory.Functor
