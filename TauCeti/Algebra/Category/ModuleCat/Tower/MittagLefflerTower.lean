/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
public import TauCeti.CategoryTheory.Functor.MittagLefflerTower

/-!
# The two Mittag–Leffler conditions on a tower of modules agree

A tower of modules `F : ℕᵒᵖ ⥤ ModuleCat R` has two Mittag–Leffler conditions:
`TauCeti.ModuleTower.IsMittagLeffler`, Mathlib's eventual-range condition on the underlying tower
of types, and `CategoryTheory.Functor.IsMittagLefflerTower`, the condition on the image
subobjects of the composite transitions, which makes sense in any category with images. We show
that they agree: under the order isomorphism `ModuleCat.subobjectModule` between subobjects and
submodules, the image subobject of a linear map is its range.

## Main declarations

* `ModuleCat.subobjectModule_imageSubobject`: the image subobject of `f` corresponds to the
  submodule `LinearMap.range f.hom`.
* `TauCeti.ModuleTower.isMittagLeffler_iff_isMittagLefflerTower`: the two Mittag–Leffler
  conditions on a tower of modules agree.

## References

* [Stacks, Tag 02N0](https://stacks.math.columbia.edu/tag/02N0)
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- Under the order isomorphism between subobjects and submodules of a module, the image subobject
of a linear map is its range. -/
theorem subobjectModule_imageSubobject {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    subobjectModule N (imageSubobject f) = LinearMap.range f.hom := by
  change LinearMap.range (imageSubobject f).arrow.hom = _
  conv_rhs => rw [← imageSubobject_arrow_comp f, hom_comp, LinearMap.range_comp]
  rw [LinearMap.range_eq_top.2 ((epi_iff_surjective (factorThruImageSubobject f)).1 inferInstance),
    Submodule.map_top]

/-- Two linear maps into the same module have the same image subobject exactly when they have the
same range. -/
theorem imageSubobject_eq_iff_range_eq {M M' N : ModuleCat.{v} R} (f : M ⟶ N) (f' : M' ⟶ N) :
    imageSubobject f = imageSubobject f' ↔ LinearMap.range f.hom = LinearMap.range f'.hom := by
  rw [← subobjectModule_imageSubobject, ← subobjectModule_imageSubobject,
    (subobjectModule N).injective.eq_iff]

end ModuleCat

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
