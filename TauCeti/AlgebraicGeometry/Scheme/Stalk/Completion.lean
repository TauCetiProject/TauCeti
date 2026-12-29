/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Subring
public import Mathlib.RingTheory.AdicCompletion.LocalRing

/-!
# Completion of the stalk subring

The image of the stalk in the function field is local as a quotient of the stalk.
Its maximal-ideal completion is defined even when the stalk has zero divisors.
-/

public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IrreducibleSpace X] (x : X)

/-- The maximal-ideal completion of the local ring viewed inside the function field. -/
abbrev completedStalkSubring :=
  AdicCompletion (IsLocalRing.maximalIdeal (X.stalkSubring x)) (X.stalkSubring x)

end AlgebraicGeometry.Scheme
