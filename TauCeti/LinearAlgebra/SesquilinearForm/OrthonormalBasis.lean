/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.BilinearForm.Dual.Family

/-!
# Orthonormal bases of a sesquilinear form

Let `h` be a form on a module over a commutative semiring that is linear in the second variable and
semilinear in the first, for any ring endomorphism `σ` of the scalars. A basis `b` is orthonormal
for `h` if `h (b i) (b j)` is `1` for `i = j` and `0` otherwise. In such a basis the coordinates of
a vector `v` are `h (b i) v`, and the trace of an endomorphism `T` is `∑ i, h (b i) (T (b i))`. No
symmetry of `h` is assumed.

## Main results

* `LinearMap.repr_apply_eq_of_orthonormal` and `LinearMap.sum_apply_smul_eq_of_orthonormal`: the
  coordinates in an orthonormal basis.
* `LinearMap.trace_eq_sum_of_orthonormal`: the trace in an orthonormal basis.
-/

public section

namespace LinearMap

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}
  {h : M →ₛₗ[σ] M →ₗ[R] R} [DecidableEq ι] {b : Module.Basis ι R M}

/-- In a basis `b` that is orthonormal for a sesquilinear form `h`, the coordinates of `v` are
`h (b i) v`. -/
theorem repr_apply_eq_of_orthonormal (hb : ∀ i j, h (b i) (b j) = if i = j then 1 else 0) (v : M)
    (i : ι) : b.repr v i = h (b i) v := by
  -- `b` is dual to itself for the flipped form
  simpa only [flip_apply] using b.repr_apply_eq_apply_of_dual (B := h.flip) (v := b)
    (fun i j ↦ by simp only [flip_apply, hb, eq_comm]) v i

variable [Fintype ι]

/-- **Expansion in an orthonormal basis.** If the basis `b` is orthonormal for a sesquilinear form
`h`, then `v = ∑ i, h (b i) v • b i`. -/
theorem sum_apply_smul_eq_of_orthonormal (hb : ∀ i j, h (b i) (b j) = if i = j then 1 else 0)
    (v : M) : ∑ i, h (b i) v • b i = v := by
  simp only [← repr_apply_eq_of_orthonormal hb, b.sum_repr]

/-- **The trace in an orthonormal basis.** If the basis `b` is orthonormal for a sesquilinear form
`h`, then the trace of an endomorphism `T` is `∑ i, h (b i) (T (b i))`. -/
theorem trace_eq_sum_of_orthonormal (hb : ∀ i j, h (b i) (b j) = if i = j then 1 else 0)
    (T : Module.End R M) : LinearMap.trace R M T = ∑ i, h (b i) (T (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace R b T]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    repr_apply_eq_of_orthonormal hb]

end LinearMap
