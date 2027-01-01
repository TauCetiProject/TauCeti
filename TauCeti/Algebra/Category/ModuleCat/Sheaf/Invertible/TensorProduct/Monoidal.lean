/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Invertible sheaves of modules as a monoidal property

The invertible modules over a sheaf of commutative rings on a small site contain the structure sheaf
and are closed under the tensor product of the monoidal category of sheaves of modules. So they form
a monoidal property of objects, and the full subcategory of invertible modules is monoidal.

## Main declarations

* `SheafOfModules.isInvertible R`: the invertible modules, as a property of objects.
* `SheafOfModules.isMonoidal_isInvertible`: this property is monoidal.
* `SheafOfModules.isInvertible_tensorObj`: `M ⊗ N` is invertible if `M` and `N` are.

## References

* [The Stacks Project, Tag 01CR](https://stacks.math.columbia.edu/tag/01CR).
* The construction is that for line bundles on a scheme in
  `TauCeti.AlgebraicGeometry.LineBundle.Monoidal`.
-/

public section

open CategoryTheory MonoidalCategory TauCeti.SheafOfModules

universe u v₁ u₁

namespace SheafOfModules

-- This is not next to `IsInvertible` because the files on line bundles import that file and open
-- `TauCeti.AlgebraicGeometry`, where `SheafOfModules.isInvertible X` is the property for a scheme
-- `X`. With both in scope, the name does not resolve to the one for schemes.
/-- The property of being an invertible module, locally isomorphic to the structure sheaf. -/
abbrev isInvertible {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ObjectProperty (SheafOfModules.{u} R) :=
  IsInvertible

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})

/-- The structure sheaf is invertible, and so are tensor products of invertible modules. -/
instance isMonoidal_isInvertible : (isInvertible (ringCatSheaf R)).IsMonoidal where
  -- the tensor unit is the structure sheaf by definition, see `tensorUnit_eq`
  prop_unit := IsInvertible.unit (ringCatSheaf R)
  prop_tensor M N hM hN := by
    have : IsInvertible.{u, u, u} (tensorProduct R M N) := IsInvertible.tensorProduct.{u, u, u}
    exact IsInvertible.of_iso.{u, u, u} (tensorProductIso R M N ≪≫ (M.tensorUnderlyingIso N).symm)

variable {R} in
/-- The tensor product of two invertible modules is invertible, for the monoidal structure on
sheaves of modules. -/
instance isInvertible_tensorObj (M N : SheafOfModules.{u} (ringCatSheaf R))
    [hM : IsInvertible.{u, u, u} M] [hN : IsInvertible.{u, u, u} N] :
    IsInvertible.{u, u, u} (M ⊗ N) :=
  (isInvertible (ringCatSheaf R)).prop_tensor hM hN

end SheafOfModules
