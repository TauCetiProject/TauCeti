/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign

/-!
# The fixed-point determinant of a finite-order real action

For a finite-order endomorphism `f` of a real vector space, the determinant of `1 - f` is
nonnegative. In finite dimension it is positive exactly when `f` has no nonzero
fixed vector, including on the zero-dimensional space. Both statements specialize the ones for an
endomorphism with no real eigenvalue greater than one,
`LinearMap.det_one_sub_nonneg_of_not_hasEigenvalue` and
`LinearMap.det_one_sub_pos_iff_of_not_hasEigenvalue`: every eigenvalue of a finite-order
endomorphism is a root of unity (`Module.End.pow_eq_one_of_hasEigenvalue`), hence not greater than
one (`Module.End.not_hasEigenvalue_of_pow_eq_one_of_one_lt`).

Consider a finite-order diffeomorphism and a component of its fixed locus. If the action induced
by the differential on the normal space has no nonzero fixed vector, these results give the
positive normal sign in the local fixed-point index. On the tangent space of the ambient manifold
the differential `f` can have nonzero fixed vectors, and then `det (1 - f) = 0`. No orientation or
invariant inner product is needed.

## Main results

* `LinearMap.det_one_sub_pos_iff_of_pow_eq_one`, `LinearMap.det_one_sub_nonneg_of_pow_eq_one`: the
  sign of `det (1 - f)` for `f` of finite order.

## References

* S. Shen, *Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*,
  Progress in Mathematics 338 (2021), §2.1, pp.256–257, for the fixed-point index
  and its normal determinant sign.
-/

public section

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A finite-order real endomorphism has positive fixed-point determinant exactly when
it has no nonzero fixed vector. -/
theorem det_one_sub_pos_iff_of_pow_eq_one [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V) {n : ℕ}
    (hn : 0 < n) (hf : f ^ n = 1) :
    0 < LinearMap.det (1 - f) ↔ ∀ v, f v = v → v = 0 :=
  det_one_sub_pos_iff_of_not_hasEigenvalue fun _ ↦
    Module.End.not_hasEigenvalue_of_pow_eq_one_of_one_lt hn.ne' hf

/-- The fixed-point determinant of a finite-order real endomorphism is nonnegative.
It can vanish when the endomorphism has a nonzero fixed vector. -/
theorem det_one_sub_nonneg_of_pow_eq_one (f : V →ₗ[ℝ] V) {n : ℕ}
    (hn : 0 < n) (hf : f ^ n = 1) : 0 ≤ LinearMap.det (1 - f) :=
  det_one_sub_nonneg_of_not_hasEigenvalue fun _ ↦
    Module.End.not_hasEigenvalue_of_pow_eq_one_of_one_lt hn.ne' hf

end LinearMap
