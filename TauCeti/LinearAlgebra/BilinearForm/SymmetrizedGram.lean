/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import TauCeti.LinearAlgebra.LinearIndependent.Smul

/-!
# Linear independence of the rows of a symmetrizable matrix

Let `B` be a bilinear form that vanishes on the diagonal only at `0`, and let `v` be a linearly
independent family of vectors. Then the rows `j ↦ B (v i) (v j)` of the Gram matrix of `v` are
linearly independent. The family `v` can be infinite, so this is not a statement about a
determinant. The converse, for a finite family and any bilinear form, is
`LinearMap.BilinForm.linearIndependent_of_nonsingular`.

The main result applies this to a matrix `N` whose rows are positive multiples of the rows of such a
Gram matrix, as the Cartan matrix of a root system is: `N i j = 2 B (v i) (v j) / B (v i) (v i)`. If
`B` is positive definite, the entries of `N` off the diagonal are nonpositive, and the vectors `v i`
lie in an open half-space, then the rows of `N` are linearly independent. The vectors `v i` are not
assumed to be linearly independent: this is Mathlib's
`LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero`.

## Main results

* `LinearMap.BilinForm.linearIndependent_apply_of_anisotropic`: the rows of the Gram matrix of a
  linearly independent family are linearly independent.
* `LinearMap.BilinForm.linearIndependent_of_apply_eq_mul`: the rows of a matrix with nonpositive
  entries off the diagonal are linearly independent, if it is symmetrized by a positive definite
  form and vectors in an open half-space.

## References

* J.-P. Serre, *Complex Semisimple Lie Algebras* (1987), Chapter V, §9.
-/

public section

namespace LinearMap.BilinForm

/-- For a bilinear form `B` with `B x x ≠ 0` for all `x ≠ 0`, the rows of the Gram matrix of a
linearly independent family are linearly independent. -/
theorem linearIndependent_apply_of_anisotropic {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : LinearMap.BilinForm R M) (hB : B.toQuadraticMap.Anisotropic) {v : ι → M}
    (hv : LinearIndependent R v) : LinearIndependent R fun i j ↦ B (v i) (v j) := by
  refine linearIndependent_iff'.mpr fun s a ha ↦ linearIndependent_iff'.mp hv s a (hB _ ?_)
  have h (j : ι) : B (∑ i ∈ s, a i • v i) (v j) = 0 := by
    simpa [LinearMap.sum_apply] using congrFun ha j
  rw [LinearMap.BilinMap.toQuadraticMap_apply, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, h, smul_zero]

/-- **The rows of a symmetrizable matrix are linearly independent.** Let `B` be a positive definite
form and let `v i` be vectors on which a linear functional `f` is positive. Let `N` be a matrix with
nonpositive entries off the diagonal, and suppose that `B (v i) (v j) = d i * N i j` with `d i > 0`.
Then the rows of `N` are linearly independent. -/
theorem linearIndependent_of_apply_eq_mul {R M ι : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] (B : LinearMap.BilinForm R M)
    (hB : B.toQuadraticMap.PosDef) (f : Module.Dual R M) {v : ι → M} (hf : ∀ i, 0 < f (v i))
    {N : ι → ι → R} {d : ι → R} (hd : ∀ i, 0 < d i) (hN : ∀ i j, B (v i) (v j) = d i * N i j)
    (hN₀ : Pairwise fun i j ↦ N i j ≤ 0) : LinearIndependent R N := by
  have hv : LinearIndependent R v := B.linearIndependent_of_pairwise_le_zero hB f v hf
    fun i j hij ↦ (hN i j).trans_le (mul_nonpos_of_nonneg_of_nonpos (hd i).le (hN₀ hij))
  refine LinearIndependent.of_smul (w := d) ?_
  convert B.linearIndependent_apply_of_anisotropic hB.anisotropic hv using 1
  ext i j
  simp [hN]

end LinearMap.BilinForm
