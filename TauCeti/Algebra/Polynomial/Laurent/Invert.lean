/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Laurent inversion as a scalar twist

Laurent inversion is its own inverse, so it can twist semilinear equivalences.
-/

public section

namespace LaurentPolynomial

variable {R : Type*} [CommSemiring R]

instance : RingHomInvPair (invert (R := R)).toRingEquiv.toRingHom
    (invert (R := R)).toRingEquiv.toRingHom :=
  -- By `invert_symm`, the inverse of this ring equivalence is definitionally itself.
  RingHomInvPair.of_ringEquiv (invert (R := R)).toRingEquiv

end LaurentPolynomial
