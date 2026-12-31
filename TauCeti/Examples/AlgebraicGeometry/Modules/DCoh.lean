/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh

import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Tests for complexes with coherent cohomology

For any model of the derived category of `𝒪_X`-modules, the structure sheaf placed in degree zero
lies in `D^b_Coh(𝒪_X)`, hence in `D_Coh(𝒪_X)` and in `D⁺_QCoh(𝒪_X)`. On `Spec ℤ`, the sheaf
`(ℤ/2)~` associated with the finitely presented `ℤ`-module `ℤ/2`, placed in any degree, lies in
`D^b_Coh(𝒪_{Spec ℤ})`. On a locally Noetherian scheme, `D_Coh(𝒪_X)` is closed under cones.
-/

open CategoryTheory Limits DerivedCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Coherent

universe w u

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- `𝒪_X[0] ∈ D^b_Coh(𝒪_X)`. -/
example : DCohBounded X ((singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) :=
  (DCohBounded.singleFunctor_obj_mem_iff _ 0).2 inferInstance

/-- `𝒪_X[0] ∈ D⁺_QCoh(𝒪_X)`, as an object of `D^b_Coh(𝒪_X)`. -/
example : DQCohPlus X ((singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) :=
  DCohBounded.le_DQCohPlus X _ ((DCohBounded.singleFunctor_obj_mem_iff _ 0).2 inferInstance)

/-- On a locally Noetherian scheme, the third vertex of a distinguished triangle whose first two
vertices have coherent cohomology has coherent cohomology. -/
example [IsLocallyNoetherian X] (T : Pretriangulated.Triangle (DerivedCategory X.Modules))
    (hT : T ∈ distTriang _) (h₁ : DCoh X T.obj₁) (h₂ : DCoh X T.obj₂) : DCoh X T.obj₃ :=
  (DCoh X).ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- On `Spec ℤ`, `(ℤ/2)~[n] ∈ D^b_Coh(𝒪_{Spec ℤ})`. -/
example [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules] (n : ℤ) :
    DCohBounded (Spec (.of ℤ))
      ((singleFunctor _ n).obj ((tilde.functor (.of ℤ)).obj (.of _ (ZMod 2)))) := by
  have : Module.FinitePresentation ℤ (ZMod 2) := Module.finitePresentation_of_finite _ _
  exact (DCohBounded.singleFunctor_obj_mem_iff _ n).2
    ((ModuleCat.isFinitePresentation_tilde_iff _).2 this)

end TauCeti.AlgebraicGeometry.Coherent
