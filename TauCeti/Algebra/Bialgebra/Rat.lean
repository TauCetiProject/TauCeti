/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
import TauCeti.Algebra.Algebra.NatCast

/-!
# Rational algebra structures induced by a counit

The counit sends the rational scalars of a bialgebra to its base ring. In particular, nonzero
natural numbers are invertible in the base ring.
-/

public section

namespace TauCeti

/-- A rational algebra structure on a bialgebra induces one on its base by the counit. -/
@[instance_reducible]
noncomputable def Bialgebra.algebraRatOfCounit (R H : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Algebra ℚ H] : Algebra ℚ R :=
  ((Bialgebra.counitAlgHom R H : H →+* R).comp (algebraMap ℚ H)).toAlgebra

/-- If a bialgebra over `R` is a `ℚ`-algebra, then nonzero natural numbers are invertible in `R`. -/
theorem Bialgebra.isUnit_natCast_of_ne_zero (R H : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Algebra ℚ H] {m : ℕ} (hm : m ≠ 0) : IsUnit (m : R) :=
  let _ := algebraRatOfCounit R H
  TauCeti.isUnit_natCast_of_ne_zero ℚ hm

end TauCeti
