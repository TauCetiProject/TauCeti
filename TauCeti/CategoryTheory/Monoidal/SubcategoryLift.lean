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
closed under tensor products. A monoidal functor `F : C ⥤ D` whose values satisfy `P` lifts to a
monoidal functor into the full subcategory of `D` on `P`.

## Main definitions

* `TauCeti.CategoryTheory.ObjectProperty.liftMonoidal`: the monoidal structure on `P.lift F hF`.
-/

public section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal

namespace TauCeti

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D) [F.Monoidal] (hF : ∀ X, P (F.obj X))

/-- The lift of a monoidal functor to a full monoidal subcategory, as a monoidal functor. The
comparison morphisms are those of `F`. -/
@[implicit_reducible]
noncomputable def liftMonoidal : (P.lift F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (εIso F)
      μIso := fun X Y => P.isoMk (μIso F X Y)
      μIso_hom_natural_left := fun f X' => P.hom_ext (μ_natural_left F f X')
      μIso_hom_natural_right := fun X' f => P.hom_ext (μ_natural_right F X' f)
      associativity := fun X Y Z => P.hom_ext (associativity F X Y Z)
      left_unitality := fun X => P.hom_ext (left_unitality F X)
      right_unitality := fun X => P.hom_ext (right_unitality F X) }

attribute [local instance] liftMonoidal in
@[simp]
theorem liftMonoidal_μ_hom (X Y : C) : (μ (P.lift F hF) X Y).hom = μ F X Y := (rfl)

attribute [local instance] liftMonoidal in
@[simp]
theorem liftMonoidal_ε_hom : (ε (P.lift F hF)).hom = ε F := (rfl)

end CategoryTheory.ObjectProperty

end TauCeti
