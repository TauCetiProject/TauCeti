/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Rational algebra structures induced by a counit

The counit sends the rational scalars of a bialgebra to its base ring.
-/

public section

namespace TauCeti

/-- A rational algebra structure on a bialgebra induces one on its base by the counit. -/
@[instance_reducible]
noncomputable def Bialgebra.algebraRatOfCounit (R H : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Algebra ℚ H] : Algebra ℚ R :=
  ((Bialgebra.counitAlgHom R H : H →+* R).comp (algebraMap ℚ H)).toAlgebra

end TauCeti
