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

Transport the local and Noetherian ring structures along the stalk equivalence
to form the maximal-ideal completion inside the local lattice construction.
-/

public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IrreducibleSpace X] (x : X) [IsDomain (X.presheaf.stalk x)]

instance isLocalRing_stalkSubring : IsLocalRing (X.stalkSubring x) :=
  (X.stalkSubringEquiv x).isLocalRing

instance isNoetherianRing_stalkSubring [IsNoetherianRing (X.presheaf.stalk x)] :
    IsNoetherianRing (X.stalkSubring x) :=
  isNoetherianRing_of_ringEquiv _ (X.stalkSubringEquiv x)

/-- The maximal-ideal completion of the local ring viewed inside the function field. -/
abbrev completedStalkSubring :=
  AdicCompletion (IsLocalRing.maximalIdeal (X.stalkSubring x)) (X.stalkSubring x)

end AlgebraicGeometry.Scheme
