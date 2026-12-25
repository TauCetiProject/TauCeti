/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors on the endomorphisms of the unit object

A monoidal functor `F : C ⥤ D` induces a homomorphism `End (𝟙_ C) →* End (𝟙_ D)`: apply `F` and
conjugate by the isomorphism `𝟙_ D ≅ F.obj (𝟙_ C)`. It is a ring homomorphism if `F` is additive,
and a homomorphism of `R`-algebras if `F` is `R`-linear.

## Main declarations

* `CategoryTheory.Functor.mapEndUnit`, `mapEndUnitRingHom`, `mapEndUnitAlgHom`.
* `CategoryTheory.Functor.map_rightUnitor_conj_whiskerLeft` and
  `map_leftUnitor_conj_whiskerRight`: `F` sends the action of `e : End (𝟙_ C)` on one side of an
  object `X` to the action of `F.mapEndUnit e` on the same side of `F.obj X`.
* `CategoryTheory.rightUnitor_conj_whiskerLeft_eq_of_braided`: in a braided category the two actions
  agree.
-/

public section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- In a braided monoidal category an endomorphism of the unit object acts in the same way on both
sides of each object. -/
theorem rightUnitor_conj_whiskerLeft_eq_of_braided {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] (e : End (𝟙_ C)) (X : C) :
    (ρ_ X).inv ≫ X ◁ e.asHom ≫ (ρ_ X).hom = (λ_ X).inv ≫ e.asHom ▷ X ≫ (λ_ X).hom := by
  have h := BraidedCategory.braiding_naturality_right X e.asHom
  rw [Iso.inv_comp_eq, ← braiding_leftUnitor, reassoc_of% h, braiding_leftUnitor]
  simp

namespace Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The homomorphism of the endomorphisms of the unit objects that a monoidal functor induces. -/
def mapEndUnit : End (𝟙_ C) →* End (𝟙_ D) :=
  (Monoidal.εIso F).symm.conj.toMonoidHom.comp (F.mapEnd (𝟙_ C))

/-- The value of `mapEndUnit`. -/
@[simp]
theorem mapEndUnit_apply_asHom (e : End (𝟙_ C)) :
    (F.mapEndUnit e).asHom = ε F ≫ F.map e.asHom ≫ η F := by
  simp [mapEndUnit, mapEnd]

/-- A monoidal functor respects the action of an endomorphism of the unit object on the right of an
object. -/
theorem map_rightUnitor_conj_whiskerLeft (e : End (𝟙_ C)) (X : C) :
    F.map ((ρ_ X).inv ≫ X ◁ e.asHom ≫ (ρ_ X).hom) =
      (ρ_ (F.obj X)).inv ≫ F.obj X ◁ (F.mapEndUnit e).asHom ≫ (ρ_ (F.obj X)).hom := by
  rw [mapEndUnit_apply_asHom, ← cancel_epi (ρ_ (F.obj X)).hom, Iso.hom_inv_id_assoc,
    Functor.LaxMonoidal.right_unitality F X]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.map_comp,
    Functor.Monoidal.whiskerLeft_η_ε_assoc, μ_natural_right_assoc, Iso.hom_inv_id_map_assoc]

/-- A monoidal functor respects the action of an endomorphism of the unit object on the left of an
object. -/
theorem map_leftUnitor_conj_whiskerRight (e : End (𝟙_ C)) (X : C) :
    F.map ((λ_ X).inv ≫ e.asHom ▷ X ≫ (λ_ X).hom) =
      (λ_ (F.obj X)).inv ≫ (F.mapEndUnit e).asHom ▷ F.obj X ≫ (λ_ (F.obj X)).hom := by
  rw [mapEndUnit_apply_asHom, ← cancel_epi (λ_ (F.obj X)).hom, Iso.hom_inv_id_assoc,
    Functor.LaxMonoidal.left_unitality F X]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, Functor.map_comp,
    Functor.Monoidal.whiskerRight_η_ε_assoc, μ_natural_left_assoc, Iso.hom_inv_id_map_assoc]

section Preadditive

variable [Preadditive C] [Preadditive D] [F.Additive]

/-- The ring homomorphism of the endomorphisms of the unit objects that an additive monoidal
functor induces. -/
def mapEndUnitRingHom : End (𝟙_ C) →+* End (𝟙_ D) where
  __ := F.mapEndUnit
  map_zero' := by
    refine End.ext ?_
    change (F.mapEndUnit 0).asHom = 0
    rw [mapEndUnit_apply_asHom]
    change ε F ≫ F.map 0 ≫ η F = 0
    simp
  map_add' x y := by
    refine End.ext ?_
    change (F.mapEndUnit (x + y)).asHom = (F.mapEndUnit x).asHom + (F.mapEndUnit y).asHom
    simp only [mapEndUnit_apply_asHom]
    change ε F ≫ F.map (x.asHom + y.asHom) ≫ η F = _
    simp [Functor.map_add]

/-- The ring homomorphism is `mapEndUnit` as a function. -/
@[simp]
theorem coe_mapEndUnitRingHom : ⇑F.mapEndUnitRingHom = F.mapEndUnit := (rfl)

variable (R : Type*) [CommSemiring R] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
  [F.Linear R]

/-- The homomorphism of algebras of the endomorphisms of the unit objects that a linear monoidal
functor induces. -/
def mapEndUnitAlgHom : End (𝟙_ C) →ₐ[R] End (𝟙_ D) where
  __ := F.mapEndUnitRingHom
  commutes' r := by
    refine End.ext ?_
    -- the underlying functions of the bundled maps agree definitionally
    change (F.mapEndUnit (algebraMap R (End (𝟙_ C)) r)).asHom = r • 𝟙 (𝟙_ D)
    rw [mapEndUnit_apply_asHom]
    -- `algebraMap R (End _) r` is `r • 𝟙 _` by definition
    change ε F ≫ F.map (r • 𝟙 (𝟙_ C)) ≫ η F = r • 𝟙 (𝟙_ D)
    simp [Functor.map_smul]

/-- The homomorphism of algebras is `mapEndUnit` as a function. -/
@[simp]
theorem coe_mapEndUnitAlgHom : ⇑(F.mapEndUnitAlgHom R) = F.mapEndUnit := (rfl)

end Preadditive

end Functor

end CategoryTheory
