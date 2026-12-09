/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# The determinant of `1 + f²` over the reals is nonnegative

For a real square matrix `A`, viewed as a complex matrix `B`, the factorization
`1 + B² = (1 + i B) (1 - i B)` and the fact that `1 - i B` is the entrywise conjugate of `1 + i B`
give

`det (1 + A²) = |det (1 + i A)|²`

(`Matrix.det_one_add_mul_self_eq_normSq`), so `det (1 + A²) ≥ 0`
(`Matrix.det_one_add_mul_self_nonneg`). The same holds for every endomorphism `f` of a real
vector space, `det (1 + f ∘ₗ f) ≥ 0` (`LinearMap.det_one_add_comp_self_nonneg`): in finite
dimension through the matrix of `f` in a basis, and in infinite dimension because the determinant
is then `1`.

With the factorization `det (1 - f ∘ₗ f) = det (1 - f) * det (1 + f)`
(`LinearMap.det_one_sub_comp_self`), applied to `f ∘ₗ f`, this says that the fourth iterate of a
nondegenerate fixed point has the sign of the second: if `det (1 - f⁴) ≠ 0`, then
`sign det (1 - f⁴) = sign det (1 - f²)`. This is how the fixed-point index of the fourth iterate
of a map reads the signs of its points of period two.

## Main results

* `Matrix.det_one_add_mul_self_eq_normSq`: `det (1 + A²) = |det (1 + i A)|²` for a real matrix
  `A`.
* `Matrix.det_one_add_mul_self_nonneg`: `0 ≤ det (1 + A²)` for a real matrix `A`.
* `LinearMap.det_one_add_comp_self_nonneg`: `0 ≤ det (1 + f ∘ₗ f)` for a real-linear
  endomorphism `f`.
-/

public section

open Complex

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **`det (1 + A²) = |det (1 + i A)|²`** for a real square matrix `A`, viewed as a complex
matrix: `1 + A² = (1 + i A) (1 - i A)`, and `1 - i A` is the entrywise conjugate of `1 + i A`. -/
theorem det_one_add_mul_self_eq_normSq (A : Matrix n n ℝ) :
    (1 + A * A).det = normSq (1 + I • A.map ((↑) : ℝ → ℂ)).det := by
  set B := A.map ((↑) : ℝ → ℂ)
  -- The entrywise conjugate of `1 + i B` is `1 - i B`, since `B` is real.
  have hconj : (1 + I • B).map (starRingEnd ℂ) = 1 - I • B := by
    ext i j
    by_cases h : i = j <;> simp [B, h, sub_eq_add_neg]
  -- `1 + B² = (1 + i B) (1 - i B)`.
  have hfac : (1 + A * A).map ((↑) : ℝ → ℂ) = (1 + I • B) * (1 - I • B) := by
    have h : (1 + I • B) * (1 - I • B) = 1 - (I • B) * (I • B) := by
      rw [add_mul, one_mul, mul_sub, mul_one]
      abel
    rw [h, smul_mul_smul_comm, I_mul_I, neg_one_smul, sub_neg_eq_add,
      ← map_ofReal_mul, ← map_ofReal_one]
    exact Matrix.map_add _ (by simp) _ _
  apply ofReal_injective
  rw [← det_map_ofReal, hfac, det_mul, ← hconj, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, mul_conj]

/-- **`det (1 + A²) ≥ 0`** for a real square matrix `A`: it is `|det (1 + i A)|²`. -/
theorem det_one_add_mul_self_nonneg (A : Matrix n n ℝ) : 0 ≤ (1 + A * A).det := by
  rw [det_one_add_mul_self_eq_normSq]
  exact normSq_nonneg _

end Matrix

namespace LinearMap

/-- **`det (1 + f²) ≥ 0`** for every endomorphism `f` of a real vector space: in finite dimension
this is `Matrix.det_one_add_mul_self_nonneg` for the matrix of `f` in a basis, and otherwise the
determinant is `1`. -/
theorem det_one_add_comp_self_nonneg {M : Type*} [AddCommGroup M] [Module ℝ M] (f : M →ₗ[ℝ] M) :
    0 ≤ (1 + f ∘ₗ f).det := by
  by_cases hM : Module.Finite ℝ M
  · let b := Module.finBasis ℝ M
    rw [← det_toMatrix b, map_add, toMatrix_comp b b b, Module.End.one_eq_id, toMatrix_id]
    exact Matrix.det_one_add_mul_self_nonneg _
  · rw [det_eq_one_of_not_module_finite hM]
    exact zero_le_one

end LinearMap
