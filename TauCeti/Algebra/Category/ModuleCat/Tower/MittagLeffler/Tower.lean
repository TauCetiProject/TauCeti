/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Subobject
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
public import TauCeti.CategoryTheory.Functor.MittagLefflerTower

/-!
# The two Mittag–Leffler conditions on a tower of modules agree

A tower of modules `F : ℕᵒᵖ ⥤ ModuleCat R` has two Mittag–Leffler conditions:
`TauCeti.ModuleTower.IsMittagLeffler`, Mathlib's eventual-range condition on the underlying tower
of types, and `CategoryTheory.Functor.IsMittagLefflerTower`, the condition on the image
subobjects of the composite transitions, which makes sense in any category with images. We show
that they agree, because under the order isomorphism `ModuleCat.subobjectModule` between
subobjects and submodules the image subobject of a linear map is its range
(`ModuleCat.subobjectModule_imageSubobject`).

## Main declarations

* `TauCeti.ModuleTower.isMittagLeffler_iff_isMittagLefflerTower`: the two Mittag–Leffler
  conditions on a tower of modules agree.

## References

* [Stacks, Tag 02N0](https://stacks.math.columbia.edu/tag/02N0)
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

namespace ModuleTower

variable {R : Type u} [Ring R] (F : ModuleTower.{v} R)

/-- **The two Mittag–Leffler conditions on a tower of modules agree**: Mathlib's eventual-range
condition on the underlying tower of types holds exactly when the image subobjects of the
composite transitions into each term stabilise. -/
theorem isMittagLeffler_iff_isMittagLefflerTower :
    F.IsMittagLeffler ↔ Functor.IsMittagLefflerTower F := by
  simp only [isMittagLeffler_iff_ranges, Functor.isMittagLefflerTower_iff,
    ModuleCat.imageSubobject_eq_iff_range_eq, transitionOfLE_def]

end ModuleTower

end TauCeti
