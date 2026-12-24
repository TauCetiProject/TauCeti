/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.LinearAlgebra.FixedSubmodule

/-!
# Eigenvalues and the determinant

An endomorphism `f` of a finite free module over an integral domain has the eigenvalue `μ` exactly
when `det (f - μ • 1) = 0`. Mathlib states the same fact through the characteristic polynomial
(`Module.End.hasEigenvalue_iff_isRoot_charpoly`); the determinant form is the one to use for
continuity arguments, since the determinant of an operator depends continuously on it.

## Main results

* `Module.End.hasEigenvalue_iff_det_sub_eq_zero`: `f` has the eigenvalue `μ` if and only if
  `det (f - μ • 1) = 0`.
* `Module.End.det_smul_one_sub_ne_zero_iff`: the `μ`-eigenspace of `f` is trivial if and only if
  `det (μ • 1 - f) ≠ 0`.
* `LinearMap.det_one_sub_ne_zero_iff_forall_eq_zero`: `det (1 - f) ≠ 0` if and only if `f` has no
  nonzero fixed vector.
* `Matrix.hasEigenvalue_toLin'_iff_det_smul_one_sub_eq_zero`: the same criterion for a square
  matrix `M`, which has the eigenvalue `μ` if and only if `det (μ • 1 - M) = 0`.
* `Module.End.map_det_eq_one_of_hasEigenvalue`: over an algebraically closed field, a
  multiplicative map that is `1` at every eigenvalue of an endomorphism is `1` at its determinant.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- An endomorphism `f` of a finite free module over an integral domain has the eigenvalue `μ`
exactly when `det (f - μ • 1) = 0`. -/
theorem hasEigenvalue_iff_det_sub_eq_zero (f : End R M) (μ : R) :
    f.HasEigenvalue μ ↔ LinearMap.det (f - μ • 1) = 0 := by
  rw [hasEigenvalue_iff, eigenspace_def, LinearMap.det_eq_zero_iff_ker_ne_bot]

/-- The `μ`-eigenspace of an endomorphism `f` of a finite free module over an integral domain is
trivial exactly when `det (μ • 1 - f) ≠ 0`. -/
theorem det_smul_one_sub_ne_zero_iff (f : End R M) (μ : R) :
    LinearMap.det (μ • 1 - f) ≠ 0 ↔ f.eigenspace μ = ⊥ := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, ← neg_sub, LinearMap.ker_neg,
    eigenspace_def]

end Module.End

/-- The determinant of `1 - f` is nonzero exactly when `f` has no nonzero fixed vector. -/
theorem LinearMap.det_one_sub_ne_zero_iff_forall_eq_zero {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) :
    LinearMap.det (1 - f) ≠ 0 ↔ ∀ v, f v = v → v = 0 := by
  rw [← one_smul R (1 : Module.End R M), Module.End.det_smul_one_sub_ne_zero_iff,
    Module.End.eigenspace_one_eq_fixedSubmodule, Submodule.eq_bot_iff]
  simp only [mem_fixedSubmodule_iff]

namespace Matrix

variable {R n : Type*} [CommRing R] [IsDomain R] [Fintype n] [DecidableEq n]

/-- A square matrix `M` over an integral domain has the eigenvalue `μ` exactly when
`det (μ • 1 - M) = 0`. -/
theorem hasEigenvalue_toLin'_iff_det_smul_one_sub_eq_zero (M : Matrix n n R) (μ : R) :
    Module.End.HasEigenvalue (toLin' M) μ ↔ (μ • 1 - M).det = 0 := by
  have h : toLin' M - μ • 1 = (M - μ • 1).mulVecLin := LinearMap.ext fun x ↦ by simp
  rw [Module.End.hasEigenvalue_iff_det_sub_eq_zero, h, det_mulVecLin, ← neg_sub, det_neg,
    mul_eq_zero, or_iff_right (pow_ne_zero _ (by simp))]

end Matrix

namespace Module.End

/-- **A multiplicative map at a determinant.** Over an algebraically closed field, a
multiplicative map `v` that is `1` at every eigenvalue of an endomorphism `f` is `1` at the
determinant of `f`: in finite dimension this is the product of the eigenvalues, and otherwise it
is `1`. -/
theorem map_det_eq_one_of_hasEigenvalue {K V F M : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [CommMonoid M] [FunLike F K M]
    [MonoidHomClass F K M] (f : Module.End K V) (v : F)
    (h : ∀ r, f.HasEigenvalue r → v r = 1) : v (LinearMap.det f) = 1 := by
  by_cases hV : Module.Finite K V
  swap
  · rw [LinearMap.det_eq_one_of_not_module_finite hV, map_one]
  rw [det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_prod]
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact h r ((hasEigenvalue_iff_isRoot_charpoly _ r).mpr
    (Polynomial.isRoot_of_mem_roots hr))

end Module.End
