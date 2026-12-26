/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The monoidal structure of `Functor.mapMon` on underlying objects

For a braided functor `F`, Mathlib equips the functor `F.mapMon` between categories of monoid
objects with a monoidal structure. Its unit and tensor comparisons have those of `F` as underlying
morphisms.

## Main declarations

* `CategoryTheory.Functor.mapMon_ε_hom`, `CategoryTheory.Functor.mapMon_μ_hom`: the lax comparisons.
* `CategoryTheory.Functor.mapMon_η_hom`, `CategoryTheory.Functor.mapMon_δ_hom`: the oplax
  comparisons.
-/

public section

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)

section LaxBraided

variable [F.LaxBraided]

/-- The unit comparison of `F.mapMon` is that of `F` on underlying objects. -/
@[simp]
theorem mapMon_ε_hom : (LaxMonoidal.ε F.mapMon).hom = LaxMonoidal.ε F :=
  rfl

/-- The tensor comparison of `F.mapMon` is that of `F` on underlying objects. -/
@[simp]
theorem mapMon_μ_hom (A B : Mon C) :
    (LaxMonoidal.μ F.mapMon A B).hom = LaxMonoidal.μ F A.X B.X :=
  rfl

end LaxBraided

variable [F.Braided]

/-- The oplax unit comparison of `F.mapMon` is that of `F` on underlying objects. -/
@[simp]
theorem mapMon_η_hom : (OplaxMonoidal.η F.mapMon).hom = OplaxMonoidal.η F :=
  rfl

/-- The oplax tensor comparison of `F.mapMon` is that of `F` on underlying objects. -/
@[simp]
theorem mapMon_δ_hom (A B : Mon C) :
    (OplaxMonoidal.δ F.mapMon A B).hom = OplaxMonoidal.δ F A.X B.X :=
  rfl

end CategoryTheory.Functor
