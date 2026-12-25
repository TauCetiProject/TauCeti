/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# The dimension of the general linear group

Over a field, the coordinate ring of `GLₙ` is the localization of the polynomial ring in the `n²`
matrix entries away from the determinant, so its Krull dimension is `n²`.

## Main declarations

* `TauCeti.GeneralLinear.ringKrullDim_coordinateHopfAlgebra`: the dimension of `GLₙ`.
-/

public section

namespace TauCeti

namespace GeneralLinear

/-- **The general linear group `GLₙ` over a field has dimension `n²`.** -/
@[simp]
theorem ringKrullDim_coordinateHopfAlgebra (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (coordinateHopfAlgebra k n) = (n ^ 2 : ℕ) := by
  rw [← ringKrullDim_eq_of_ringEquiv (coordinateHopfAlgebraAlgEquiv k n).toRingEquiv,
    ringKrullDim_localization_away k (Matrix.det_mvPolynomialX_ne_zero (Fin n) k),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp [sq]

end GeneralLinear

end TauCeti
