/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.Eigenspace.Det
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign

/-!
# The fixed-point determinant of a finite-order real action

For a finite-order endomorphism `f` of a finite-dimensional real vector space, the
determinant of `1 - f` is nonnegative. It is positive exactly when `f` has no nonzero
fixed vector, including on the zero-dimensional space. Both statements hold more generally
for an endomorphism with no real eigenvalue greater than one.

Consider a finite-order diffeomorphism and a component of its fixed locus. If the action induced
by the differential on the normal space has no nonzero fixed vector, these results give the
positive normal sign in the local fixed-point index. On the tangent space of the ambient manifold
the differential `f` can have nonzero fixed vectors, and then `det (1 - f) = 0`. No orientation or
invariant inner product is needed.

`LinearMap.det_one_sub_nonneg_of_not_hasEigenvalue` gives the sign of `det (1 - f)` from the
location of the real eigenvalues, and `Module.End.pow_eq_one_of_hasEigenvalue` shows that every
eigenvalue of a finite-order endomorphism is a root of unity, so that no real eigenvalue is
greater than one.

## Main results

* `LinearMap.det_one_sub_ne_zero_iff_forall_eq_zero`: `det (1 - f) ≠ 0` exactly when `f` has no
  nonzero fixed vector.
* `LinearMap.det_one_sub_pos_iff_of_not_hasEigenvalue`: if `f` has no real eigenvalue `μ > 1`, then
  `det (1 - f) > 0` exactly when `f` has no nonzero fixed vector.
* `LinearMap.det_one_sub_pos_iff_of_pow_eq_one`, `LinearMap.det_one_sub_nonneg_of_pow_eq_one`: the
  sign of `det (1 - f)` for `f` of finite order.

## References

* S. Shen, *Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*,
  Progress in Mathematics 338 (2021), §2.1, pp.256–257, for the fixed-point index
  and its normal determinant sign.
-/

public section

namespace LinearMap

/-- The determinant of `1 - f` is nonzero exactly when `f` has no nonzero fixed vector. -/
theorem det_one_sub_ne_zero_iff_forall_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] V) :
    LinearMap.det (1 - f) ≠ 0 ↔ ∀ v, f v = v → v = 0 := by
  rw [← one_smul K (1 : Module.End K V), Module.End.det_smul_one_sub_ne_zero_iff,
    Module.End.eigenspace_one_eq_fixedSubmodule, Submodule.eq_bot_iff]
  simp only [mem_fixedSubmodule_iff]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A real endomorphism with no eigenvalue greater than one has positive fixed-point determinant
exactly when it has no nonzero fixed vector. -/
theorem det_one_sub_pos_iff_of_not_hasEigenvalue {f : Module.End ℝ V}
    (hf : ∀ μ : ℝ, 1 < μ → ¬ f.HasEigenvalue μ) :
    0 < LinearMap.det (1 - f) ↔ ∀ v, f v = v → v = 0 :=
  (det_one_sub_nonneg_of_not_hasEigenvalue hf).lt_iff_ne'.trans
    (det_one_sub_ne_zero_iff_forall_eq_zero f)

omit [FiniteDimensional ℝ V] in
/-- A finite-order real endomorphism has no eigenvalue greater than one. -/
private theorem not_hasEigenvalue_of_pow_eq_one {f : Module.End ℝ V} {n : ℕ} (hn : 0 < n)
    (hf : f ^ n = 1) (μ : ℝ) (hμ : 1 < μ) : ¬ f.HasEigenvalue μ := fun he ↦
  (one_lt_pow₀ hμ hn.ne').ne' (Module.End.pow_eq_one_of_hasEigenvalue hf he)

/-- A finite-order real endomorphism has positive fixed-point determinant exactly when
it has no nonzero fixed vector. -/
theorem det_one_sub_pos_iff_of_pow_eq_one (f : V →ₗ[ℝ] V) {n : ℕ}
    (hn : 0 < n) (hf : f ^ n = 1) :
    0 < LinearMap.det (1 - f) ↔ ∀ v, f v = v → v = 0 :=
  det_one_sub_pos_iff_of_not_hasEigenvalue (not_hasEigenvalue_of_pow_eq_one hn hf)

/-- The fixed-point determinant of a finite-order real endomorphism is nonnegative.
It can vanish when the endomorphism has a nonzero fixed vector. -/
theorem det_one_sub_nonneg_of_pow_eq_one (f : V →ₗ[ℝ] V) {n : ℕ}
    (hn : 0 < n) (hf : f ^ n = 1) : 0 ≤ LinearMap.det (1 - f) :=
  det_one_sub_nonneg_of_not_hasEigenvalue (not_hasEigenvalue_of_pow_eq_one hn hf)

end LinearMap
