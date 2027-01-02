/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleModule.Basic

import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Inner inverses of matrices

A matrix `D` is an *inner inverse* (or generalized inverse) of a matrix `A` when `A * D * A = A`.
Such a `D` splits the source and the target of `A`: `D * A` and `A * D` are idempotent, the
idempotent `1 - D * A` has range the kernel of `A`, and the idempotent `1 - A * D` has kernel the
range of `A`. When `A` is surjective, `D` is a right inverse of `A`; when `A` is injective, it is a
left inverse.

Inner inverses with explicit entries are the way effective linear algebra writes down projections
onto kernels and sections of surjections; see `TauCeti.LinearAlgebra.Matrix.Adjugate.Cramer.Inverse`
for the inner inverse built from a nonzero maximal minor.

## Main results

* `Matrix.isIdempotentElem_mul_of_mul_mul_eq_self` and
  `Matrix.isIdempotentElem_mul_of_mul_mul_eq_self'`: `D * A` and `A * D` are idempotent.
* `Matrix.mul_mul_mul_eq_self_and_mul_mul_eq_self`: if `Y` and `Z` are inner inverses of `A`, then
  `Y * A * Z` is a reflexive generalized inverse of `A`.
* `Matrix.range_mulVecLin_one_sub_mul_of_mul_mul_eq_self`: `1 - D * A` has range `ker A`.
* `Matrix.ker_mulVecLin_one_sub_mul_of_mul_mul_eq_self`: `1 - A * D` has kernel `range A`.
* `Matrix.mul_eq_one_of_mul_mul_eq_self_of_surjective` and
  `Matrix.mul_eq_one_of_mul_mul_eq_self_of_injective`: one-sided inverses.
* `Matrix.exists_mul_mul_eq_self`: every matrix over a semisimple ring has an inner inverse,
  the matrix of a pseudo-inverse of its linear map (`LinearMap.exists_comp_comp_eq_self`).
* `Matrix.exists_mul_mul_eq_self_and_mul_mul_eq_self`: every matrix over a semisimple ring has
  a reflexive generalized inverse, obtained from an inner inverse `D` as `D * A * D`
  (`Matrix.mul_mul_mul_eq_self_and_mul_mul_eq_self`).
* `Matrix.exists_mul_add_mul_eq_one_of_ker_le_range`: over a field, if the kernel of `x` lies in
  the column space of `y`, then `y * e + b * x = 1` for some matrices `e` and `b`.
* `Matrix.ker_mulVecLin_eq_range_of_mul_add_mul_eq_one`: conversely, if `x * y = 0` and
  `y * e + b * x = 1`, the kernel of `x` is the column space of `y`.
-/

public section

namespace Matrix

variable {R m n : Type*} [Fintype m] [Fintype n]

section Semiring

variable [Semiring R] {A : Matrix m n R} {D : Matrix n m R}

/-- If `D` is an inner inverse of `A` (`A * D * A = A`), then `D * A` is idempotent. -/
theorem isIdempotentElem_mul_of_mul_mul_eq_self (h : A * D * A = A) : IsIdempotentElem (D * A) := by
  rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc A, h]

/-- If `D` is an inner inverse of `A` (`A * D * A = A`), then `A * D` is idempotent. -/
theorem isIdempotentElem_mul_of_mul_mul_eq_self' (h : A * D * A = A) :
    IsIdempotentElem (A * D) := by
  rw [IsIdempotentElem, ← Matrix.mul_assoc, h]

/-- An inner inverse `D` of a surjective matrix `A` (`A * D * A = A`) is a right inverse. -/
theorem mul_eq_one_of_mul_mul_eq_self_of_surjective [DecidableEq m] (h : A * D * A = A)
    (hA : Function.Surjective A.mulVec) : A * D = 1 := by
  refine ext_iff_mulVec.2 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hA y
  rw [mulVec_mulVec, h, one_mulVec]

/-- An inner inverse `D` of an injective matrix `A` (`A * D * A = A`) is a left inverse. -/
theorem mul_eq_one_of_mul_mul_eq_self_of_injective [DecidableEq n] (h : A * D * A = A)
    (hA : Function.Injective A.mulVec) : D * A = 1 := by
  refine ext_iff_mulVec.2 fun x ↦ hA ?_
  rw [mulVec_mulVec, ← Matrix.mul_assoc, h, one_mulVec]

end Semiring

section NonUnitalSemiring

variable [NonUnitalSemiring R] {A : Matrix m n R}

/-- If `Y` and `Z` are inner inverses of `A`, then `Y * A * Z` is a reflexive generalized inverse
of `A`. In particular, taking `Y = Z = D`, the matrix `D * A * D` is a reflexive generalized
inverse of `A` for any inner inverse `D`. -/
theorem mul_mul_mul_eq_self_and_mul_mul_eq_self {Y Z : Matrix n m R}
    (hY : A * Y * A = A) (hZ : A * Z * A = A) :
    A * (Y * A * Z) * A = A ∧ (Y * A * Z) * A * (Y * A * Z) = Y * A * Z := by
  constructor
  · calc A * (Y * A * Z) * A = A * Y * A * Z * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hY, hZ]
  · calc (Y * A * Z) * A * (Y * A * Z) = Y * (A * Z * A) * (Y * A * Z) := by
          simp only [Matrix.mul_assoc]
      _ = Y * (A * Y * A) * Z := by rw [hZ]; simp only [Matrix.mul_assoc]
      _ = Y * A * Z := by rw [hY]

end NonUnitalSemiring

section CommSemiring

variable [CommSemiring R]

/-- **The kernel of a matrix with a complementary factor.** If `x * y = 0` and
`y * e + b * x = 1`, the kernel of `x` is the column space of `y`. -/
theorem ker_mulVecLin_eq_range_of_mul_add_mul_eq_one {l : Type*} [Fintype l] [DecidableEq n]
    {x : Matrix m n R} {y : Matrix n l R} {e : Matrix l n R} {b : Matrix n m R}
    (hxy : x * y = 0) (h : y * e + b * x = 1) :
    LinearMap.ker x.mulVecLin = LinearMap.range y.mulVecLin := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · -- `v = (y e + b x) v = y (e v)`, since `x v = 0`.
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    refine ⟨e *ᵥ v, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec]
    conv_rhs => rw [← one_mulVec v, ← h]
    rw [add_mulVec, ← mulVec_mulVec v b x, hv, mulVec_zero, add_zero]
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hxy, zero_mulVec]

end CommSemiring

section CommRing

variable [CommRing R] {A : Matrix m n R} {D : Matrix n m R}

/-- If `D` is an inner inverse of `A` (`A * D * A = A`), then the range of `1 - D * A` is the
kernel of `A`: the idempotent `1 - D * A` projects onto `ker A`. -/
theorem range_mulVecLin_one_sub_mul_of_mul_mul_eq_self [DecidableEq n] (h : A * D * A = A) :
    LinearMap.range (1 - D * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  refine le_antisymm ?_ fun x hx ↦ ⟨x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub,
      Matrix.mul_one, ← Matrix.mul_assoc, h, sub_self, zero_mulVec]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, hx, mulVec_zero, sub_zero]

/-- If `D` is an inner inverse of `A` (`A * D * A = A`), then the kernel of `1 - A * D` is the
range of `A`: the idempotent `1 - A * D` vanishes exactly on `range A`. -/
theorem ker_mulVecLin_one_sub_mul_of_mul_mul_eq_self [DecidableEq m] (h : A * D * A = A) :
    LinearMap.ker (1 - A * D).mulVecLin = LinearMap.range A.mulVecLin := by
  apply le_antisymm
  · intro y hy
    refine ⟨D *ᵥ y, ?_⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hy
    rw [mulVecLin_apply, mulVec_mulVec, ← hy]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul,
      Matrix.one_mul, h, sub_self, zero_mulVec]

end CommRing

/-- **Every matrix over a semisimple ring has an inner inverse**: some `D` has `A * D * A = A`.
It is the matrix of a pseudo-inverse of the linear map of `A`
(`LinearMap.exists_comp_comp_eq_self`). -/
theorem exists_mul_mul_eq_self [Ring R] [IsSemisimpleRing R] (A : Matrix m n R) :
    ∃ D : Matrix n m R, A * D * A = A := by
  classical
  obtain ⟨f, hf⟩ := A.toLinearMapRight'.exists_comp_comp_eq_self
  refine ⟨LinearMap.toMatrixRight' f, Matrix.toLinearMapRight'.injective ?_⟩
  simpa [LinearMap.comp_assoc] using hf

/-- Every matrix over a semisimple ring has a reflexive generalized inverse: a matrix `X` with
`A * X * A = A` and `X * A * X = X`. -/
theorem exists_mul_mul_eq_self_and_mul_mul_eq_self [Ring R] [IsSemisimpleRing R]
    (A : Matrix m n R) :
    ∃ X : Matrix n m R, A * X * A = A ∧ X * A * X = X := by
  obtain ⟨D, hD⟩ := exists_mul_mul_eq_self A
  exact ⟨D * A * D, mul_mul_mul_eq_self_and_mul_mul_eq_self hD hD⟩

/-- Over a field, if the kernel of `x` lies in the column space of `y`, then `y * e + b * x = 1`
for some matrices `e` and `b`: take for `b` an inner inverse of `x`, so that the columns of
`1 - b * x` lie in the kernel of `x`. Adapted from `New.exists_mul_add_mul_eq_one` in
`src/Lib/General/LinearAlgebra/IntegralLattices.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean). -/
theorem exists_mul_add_mul_eq_one_of_ker_le_range {K l : Type*} [Field K] [Fintype l]
    [DecidableEq n] {x : Matrix m n K} {y : Matrix n l K}
    (h : LinearMap.ker x.mulVecLin ≤ LinearMap.range y.mulVecLin) :
    ∃ (e : Matrix l n K) (b : Matrix n m K), y * e + b * x = 1 := by
  obtain ⟨b, hb⟩ := x.exists_mul_mul_eq_self
  obtain ⟨e, he⟩ : ∃ e : Matrix l n K, y * e = 1 - b * x := by
    refine exists_mul_eq_of_range_le fun j ↦ h ?_
    rw [← range_mulVecLin_one_sub_mul_of_mul_mul_eq_self hb]
    exact col_mem_range_mulVecLin _ j
  exact ⟨e, b, by rw [he, sub_add_cancel]⟩

end Matrix
