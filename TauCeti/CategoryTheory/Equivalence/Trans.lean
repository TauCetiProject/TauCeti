/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Unit and counit of a composite equivalence

The unit and counit isomorphisms of the composite `e.trans f` of equivalences `e : C ≌ D` and
`f : D ≌ E` are assembled from those of `e` and `f` by whiskering. At an object `X`, the unit
isomorphism of `e` is followed by the image under `e.inverse` of the unit isomorphism of `f` at
`e.functor.obj X`. The counit has the dual description.

The `@[simp↓]` rules compute the isomorphism components and their forward and inverse morphisms
before `simp` expands the natural isomorphisms into whiskerings, associators, and unitors.
For example, the same rule handles `(e.trans f).unit.app X` and `(e.trans f).unitIso.hom.app X`.
The morphism rules also have reassociated forms for postcomposition.

If the unit of `e.trans f` is mapped by `e.functor` and followed by the counit of `e`, the result is
the unit of `f` (`functor_map_trans_unit_app_comp_counit_app`). The dual statement holds for the
inverse unit (`counitInv_app_comp_functor_map_trans_unitInv_app`).
-/

public section

namespace CategoryTheory.Equivalence

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (e : C ≌ D) (f : D ≌ E)

/-- The unit isomorphism of a composite equivalence `e.trans f` at `X` is the unit isomorphism of
`e` at `X`, followed by `e.inverse` applied to the unit isomorphism of `f` at `e.functor.obj X`. -/
@[simp↓]
theorem trans_unitIso_app (X : C) :
    (e.trans f).unitIso.app X =
      e.unitIso.app X ≪≫ e.inverse.mapIso (f.unitIso.app (e.functor.obj X)) := by
  ext
  simp

/-- The counit isomorphism of a composite equivalence `e.trans f` at `Y` is `f.functor` applied to
the counit isomorphism of `e` at `f.inverse.obj Y`, followed by the counit isomorphism of `f` at
`Y`. -/
@[simp↓]
theorem trans_counitIso_app (Y : E) :
    (e.trans f).counitIso.app Y =
      f.functor.mapIso (e.counitIso.app (f.inverse.obj Y)) ≪≫ f.counitIso.app Y := by
  ext
  simp

/-- The unit of a composite equivalence `e.trans f` at `X` is the unit of `e` at `X`, followed by
`e.inverse` applied to the unit of `f` at `e.functor.obj X`. -/
@[to_dual (attr := reassoc (attr := simp↓)) trans_unitInv_app
  /-- The inverse unit of a composite equivalence `e.trans f` at `X` is `e.inverse` applied to the
  inverse unit of `f` at `e.functor.obj X`, followed by the inverse unit of `e` at `X`. -/]
theorem trans_unit_app (X : C) :
    dsimp% (e.trans f).unit.app X = e.unit.app X ≫ e.inverse.map (f.unit.app (e.functor.obj X)) :=
  congrArg Iso.hom (trans_unitIso_app e f X)

/-- The counit of a composite equivalence `e.trans f` at `Y` is `f.functor` applied to the counit
of `e` at `f.inverse.obj Y`, followed by the counit of `f` at `Y`. -/
@[to_dual (attr := reassoc (attr := simp↓)) trans_counitInv_app
  /-- The inverse counit of a composite equivalence `e.trans f` at `Y` is the inverse counit of `f`
  at `Y`, followed by `f.functor` applied to the inverse counit of `e` at `f.inverse.obj Y`. -/]
theorem trans_counit_app (Y : E) :
    dsimp% (e.trans f).counit.app Y =
      f.functor.map (e.counit.app (f.inverse.obj Y)) ≫ f.counit.app Y :=
  congrArg Iso.hom (trans_counitIso_app e f Y)

/-- The image under `e.functor` of the unit of a composite equivalence `e.trans f` at `X`, followed
by the counit of `e`, is the unit of `f` at `e.functor.obj X`. -/
@[to_dual (attr := reassoc) counitInv_app_comp_functor_map_trans_unitInv_app
  /-- The inverse counit of `e`, followed by the image under `e.functor` of the inverse unit of a
  composite equivalence `e.trans f` at `X`, is the inverse unit of `f` at `e.functor.obj X`. -/]
theorem functor_map_trans_unit_app_comp_counit_app (X : C) :
    dsimp% e.functor.map ((e.trans f).unit.app X) ≫
        e.counit.app (f.inverse.obj (f.functor.obj (e.functor.obj X))) =
      f.unit.app (e.functor.obj X) := by
  simp

end CategoryTheory.Equivalence
