/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# The sheaf of sections over a base ring

The presheaf of `R`-modules of sections of a sheaf of modules `M` on a scheme over `R`
(`Scheme.Modules.sectionsBasePresheafFunctor`) is a sheaf. `Scheme.Modules.sectionsBaseSheaf`
bundles it with this condition, for use with results about sheaves valued in `ModuleCat R`.
Its restriction to the opens contained in `U` is `(sectionsBaseSheaf R M).over U`; for the
structure sheaf, take `M` to be `SheafOfModules.unit X.ringCatSheaf`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- The sheaf of `R`-modules of sections of a sheaf of modules on a scheme over `R`. -/
noncomputable abbrev sectionsBaseSheaf (M : X.Modules) :
    Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) :=
  ⟨(sectionsBasePresheafFunctor R).obj M, isSheaf_sectionsBasePresheafFunctor_obj R M⟩

end AlgebraicGeometry.Scheme.Modules
