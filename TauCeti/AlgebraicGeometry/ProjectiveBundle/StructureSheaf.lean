/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Pushforward
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
import TauCeti.CategoryTheory.Monoidal.Mon.Unit

/-!
# The canonical structure sheaf map for a projective bundle

For a vector bundle of everywhere positive rank the canonical map
`𝒪_S ⟶ π_* 𝒪` is an isomorphism. This map starts the sequence of connecting
morphisms in the projective bundle Koszul complex.

The degree-zero symmetric-power formula supplies an isomorphism of the underlying
modules. The unit of the algebra of regular functions is then an isomorphism by
`CategoryTheory.Iso.isIso_monObj_one`.

The degree-zero isomorphism of modules is adapted from Richard Eager's unpublished
Lean formalization of Grassmannians.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}}

/-- For a finite locally free sheaf of everywhere positive, possibly varying rank, the
canonical map `𝒪_S ⟶ π_* 𝒪` is an isomorphism of `𝒪_S`-modules. -/
theorem isIso_unitToPushforwardObjUnit_projection (E : FiniteLocallyFreeSheaf S)
    (hE : ∀ x, E.rank x ≠ 0) :
    IsIso (_root_.SheafOfModules.unitToPushforwardObjUnit
      (projection S E.obj).toRingCatSheafHom) := by
  rw [← (projection S E.obj).pushforwardStructureAlgebra_one]
  refine Iso.isIso_monObj_one
    (M := (projection S E.obj).pushforwardStructureAlgebra.X) ?_
  rw [Scheme.Hom.pushforwardStructureAlgebra_X]
  have : IsIso (symmetricPowerToTwistingSheaf S E.obj (Nat.cast_zero (R := ℤ))) :=
    (isIso_symmetricPowerToTwistingSheaf_iff E Nat.cast_zero).mpr (fun _ ↦ hE)
  exact eqToIso (TauCeti.SheafOfModules.tensorUnit_eq S.sheaf) ≪≫
    ((_root_.SheafOfModules.symmetricPowerZeroIso S.sheaf).app E.obj).symm ≪≫
    asIso (symmetricPowerToTwistingSheaf S E.obj Nat.cast_zero) ≪≫
    (pushforward (projection S E.obj)).mapIso
      ((unitIsoTwistingSheafZero S E.obj).symm ≪≫
        eqToIso (TauCeti.SheafOfModules.tensorUnit_eq (projectiveBundle S E.obj).sheaf).symm)

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
