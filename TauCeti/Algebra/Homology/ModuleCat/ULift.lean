/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive

/-!
# Restriction of scalars to a universe-lifted ring on module cochain complexes

`TauCeti.uliftRestrictScalarsFunctor` applies restriction of scalars along
`ULift.ringEquiv : ULift S ≃+* S` termwise to cochain complexes of `S`-modules, producing cochain
complexes of `ULift S`-modules in the same module universe.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uLift v

variable (S : Type uR) [CommRing S]

/-- Restriction of scalars along `ULift.ringEquiv`, applied termwise to cochain complexes. -/
noncomputable abbrev uliftRestrictScalarsFunctor :
    CochainComplex (ModuleCat.{v} S) ℤ ⥤ CochainComplex (ModuleCat.{v} (ULift.{uLift} S)) ℤ :=
  (ModuleCat.restrictScalars (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom
    ).mapHomologicalComplex (ComplexShape.up ℤ)

end TauCeti
