/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint

/-!
# The general linear group in size at most one is commutative

The coordinate Hopf algebra of `GLₙ` is cocommutative when `n ≤ 1`: matrices of size at most one
commute. This covers `GL₁`, the multiplicative group in its presentation by matrices, and the
trivial group `GL₀`.
-/

public section

namespace TauCeti.GeneralLinear

/-- `GLₙ` is commutative for `n ≤ 1`, in particular `GL₁` is. The condition on `n` is stated as
`Subsingleton (Fin n)`, which is found by instance search for `n = 0` and `n = 1`. -/
instance isCocomm_coordinateHopfAlgebra (R : Type*) [CommRing R] (n : ℕ) [Subsingleton (Fin n)] :
    Coalgebra.IsCocomm R (coordinateHopfAlgebra R n) := by
  rw [← HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm, commute_iff_eq]
  apply (pointsMulEquiv n).injective
  rw [map_mul, map_mul]
  ext i j
  obtain rfl := Subsingleton.elim i j
  simp only [Units.val_mul, Matrix.mul_apply, Fintype.sum_subsingleton _ i, mul_comm]

end TauCeti.GeneralLinear
