/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Lifting a monoidal functor to a full monoidal subcategory

Let `P` be a property of the objects of a monoidal category `D` that holds for the unit and is
closed under tensor products. The lift `P.lift F hF` of a monoidal functor `F : C ⥤ D` whose values
satisfy `P` is a monoidal functor into the full subcategory of `D` on `P`, and it is braided when
`F` is.

## Main definitions

* `CategoryTheory.ObjectProperty.liftMonoidal`: the monoidal structure on `P.lift F hF`.
* `CategoryTheory.ObjectProperty.liftBraided`: the lift of a braided functor is braided.

## Main results

* `CategoryTheory.ObjectProperty.isMonoidal_liftCompιIso_hom`: the isomorphism
  `P.lift F hF ⋙ P.ι ≅ F` is monoidal.
-/

public section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D)

section Monoidal

variable [F.Monoidal] (hF : ∀ X, P (F.obj X))

/-- The lift of a monoidal functor to a full monoidal subcategory is a monoidal functor. The
comparison morphisms are those of `F`. -/
instance liftMonoidal : (P.lift F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (εIso F)
      μIso := fun X Y => P.isoMk (μIso F X Y)
      μIso_hom_natural_left := fun f X' => P.hom_ext (μ_natural_left F f X')
      μIso_hom_natural_right := fun X' f => P.hom_ext (μ_natural_right F X' f)
      associativity := fun X Y Z => P.hom_ext (associativity F X Y Z)
      left_unitality := fun X => P.hom_ext (left_unitality F X)
      right_unitality := fun X => P.hom_ext (right_unitality F X) }

/-- The unit comparison of the lift is that of `F`. -/
@[simp]
theorem lift_ε_hom : (ε (P.lift F hF)).hom = ε F := (rfl)

/-- The inverse unit comparison of the lift is that of `F`. -/
@[simp]
theorem lift_η_hom : (η (P.lift F hF)).hom = η F := (rfl)

/-- The tensor comparison of the lift is that of `F`. -/
@[simp]
theorem lift_μ_hom (X Y : C) : (μ (P.lift F hF) X Y).hom = μ F X Y := (rfl)

/-- The inverse tensor comparison of the lift is that of `F`. -/
@[simp]
theorem lift_δ_hom (X Y : C) : (δ (P.lift F hF) X Y).hom = δ F X Y := (rfl)

/-- The isomorphism between `F` and its lift followed by the inclusion is monoidal. -/
instance isMonoidal_liftCompιIso_hom : NatTrans.IsMonoidal (P.liftCompιIso F hF).hom where
  unit := by simp [liftCompιIso]
  tensor X Y := by simp [liftCompιIso]

end Monoidal

/-- The lift of a braided functor to a full monoidal subcategory is a braided functor. -/
instance liftBraided [BraidedCategory C] [BraidedCategory D] [F.Braided]
    (hF : ∀ X, P (F.obj X)) : (P.lift F hF).Braided where
  braided X Y := P.hom_ext (Functor.LaxBraided.braided (F := F) X Y)

end CategoryTheory.ObjectProperty
