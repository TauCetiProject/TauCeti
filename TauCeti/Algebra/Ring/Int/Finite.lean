/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finiteness of the image of the integers

The image of `ℤ` in any ring is a finitely generated `ℤ`-module, since it is a quotient of `ℤ`.
The instance `TauCeti.instModuleFiniteIntCastRange` supplies this coefficient-ring finiteness
when working with submodules defined by integer coefficients.
-/

public section

namespace TauCeti

/-- The image of the integers in any ring is a finitely generated `ℤ`-module. -/
instance instModuleFiniteIntCastRange {A : Type*} [Ring A] :
    Module.Finite ℤ (Int.castRingHom A).range :=
  .of_surjective (Int.castRingHom A).rangeRestrict.toIntAlgHom.toLinearMap
    (Int.castRingHom A).rangeRestrict_surjective

end TauCeti
