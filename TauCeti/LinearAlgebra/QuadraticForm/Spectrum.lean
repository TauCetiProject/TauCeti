/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.QuadraticForm.Matrix

/-!
# Orthogonal diagonalization of a real quadratic form

The Gram matrix `A` of the polar form `B_Q (x, y) = Q (x + y) - Q x - Q y` of a quadratic form `Q`
on `R^ι` is symmetric (`QuadraticMap.isHermitian_toMatrix'_polarBilin`). Over `ℝ` the spectral
theorem then diagonalizes `Q` by an orthogonal change of variables: in the orthonormal eigenbasis
`U` of `A`, `Q (U x) = ∑ (λᵢ / 2) xᵢ²`, where `λᵢ` are the eigenvalues of `A`
(`QuadraticMap.comp_mulVecLin_eigenvectorUnitary`). When `B_Q` is nondegenerate no eigenvalue
vanishes (`QuadraticMap.eigenvalues_toMatrix'_polarBilin_ne_zero`), so `Q` is orthogonally
equivalent to a diagonal form with nonzero coefficients
(`QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares`).

Over any commutative ring, the change of variables `x ↦ U x` by an orthogonal matrix `U` is an
isometric equivalence from `Q ∘ U` to `Q` (`QuadraticMap.isometryEquivCompMulVecLin`).

## Main results

* `QuadraticMap.isometryEquivCompMulVecLin`: `x ↦ U x` as an isometry `Q ∘ U ≃ Q`.
* `QuadraticMap.comp_mulVecLin_eigenvectorUnitary`: `Q (U x) = ∑ (λᵢ / 2) xᵢ²`.
* `QuadraticMap.eigenvalues_toMatrix'_polarBilin_ne_zero`: for nondegenerate `B_Q`, no eigenvalue
  of `A` is zero.
* `QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares`: a nondegenerate
  real form becomes `∑ wᵢ xᵢ²`, with every `wᵢ ≠ 0`, after an orthogonal change of variables.
-/

public section

open Matrix

namespace QuadraticMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section OrthogonalChange

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- For an orthogonal matrix `U`, the change of variables `x ↦ U x` is an isometric equivalence
from `Q ∘ U` to `Q`; its inverse is `x ↦ Uᵀ x`. -/
def isometryEquivCompMulVecLin (Q : QuadraticMap R (ι → R) N) {U : Matrix ι ι R}
    (hU : U ∈ orthogonalGroup ι R) : (Q.comp U.mulVecLin).IsometryEquiv Q where
  toLinearEquiv := LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, (mem_orthogonalGroup_iff _ _).mp hU, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, (mem_orthogonalGroup_iff' _ _).mp hU, Matrix.mulVecLin_one])
  map_app' _ := rfl

/-- The isometry `isometryEquivCompMulVecLin Q hU` acts by `x ↦ U x`. -/
@[simp]
theorem isometryEquivCompMulVecLin_apply (Q : QuadraticMap R (ι → R) N) {U : Matrix ι ι R}
    (hU : U ∈ orthogonalGroup ι R) (x : ι → R) :
    isometryEquivCompMulVecLin Q hU x = U *ᵥ x := by
  change U.mulVecLin x = U *ᵥ x
  rfl

/-- For an orthogonal matrix `U`, the quadratic maps `Q ∘ U` and `Q` are equivalent. -/
theorem equivalent_comp_mulVecLin (Q : QuadraticMap R (ι → R) N) {U : Matrix ι ι R}
    (hU : U ∈ orthogonalGroup ι R) : (Q.comp U.mulVecLin).Equivalent Q :=
  ⟨isometryEquivCompMulVecLin Q hU⟩

end OrthogonalChange

/-- **Orthogonal diagonalization of a real quadratic form.** If `A` is the (symmetric) Gram matrix
of the polar form of a real quadratic form `Q`, then in the orthonormal eigenbasis of `A`,
`Q (U x) = ∑ (λᵢ / 2) xᵢ²`, where `λᵢ` are the eigenvalues of `A`. -/
theorem comp_mulVecLin_eigenvectorUnitary (Q : QuadraticMap ℝ (ι → ℝ) ℝ)
    (hA : (LinearMap.BilinForm.toMatrix' (polarBilin Q)).IsHermitian) :
    Q.comp (hA.eigenvectorUnitary : Matrix ι ι ℝ).mulVecLin =
      weightedSumSquares ℝ fun i ↦ hA.eigenvalues i / 2 := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hD : Uᵀ * LinearMap.BilinForm.toMatrix' (polarBilin Q) * U = diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  ext x
  have h2 : polar Q (U *ᵥ x) (U *ᵥ x) = 2 * Q (U *ᵥ x) := by
    rw [polar_self, two_nsmul, two_mul]
  have hpol : polar Q (U *ᵥ x) (U *ᵥ x) = x ⬝ᵥ (diagonal hA.eigenvalues *ᵥ x) := by
    rw [polar_eq_dotProduct_toMatrix'_mulVec, ← hD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x Uᵀ, Matrix.vecMul_transpose]
  have hQ : Q (U *ᵥ x) = (x ⬝ᵥ (diagonal hA.eigenvalues *ᵥ x)) / 2 := by
    rw [← hpol, h2]
    ring
  rw [comp_apply, Matrix.mulVecLin_apply, weightedSumSquares_apply, hQ, dotProduct,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, smul_eq_mul]
  ring

/-- If the polar form of a real quadratic form `Q` is nondegenerate, no eigenvalue of its Gram
matrix vanishes. -/
theorem eigenvalues_toMatrix'_polarBilin_ne_zero {Q : QuadraticMap ℝ (ι → ℝ) ℝ}
    (hQ : (polarBilin Q).Nondegenerate) (i : ι) :
    (isHermitian_toMatrix'_polarBilin Q).eigenvalues i ≠ 0 := by
  have hdet := LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ
  rw [(isHermitian_toMatrix'_polarBilin Q).det_eq_prod_eigenvalues] at hdet
  simpa using Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)

/-- A real quadratic form with nondegenerate polar form becomes a diagonal form `∑ wᵢ xᵢ²` with no
zero coefficient after an orthogonal change of variables: take for `U` the orthonormal eigenbasis
of the polar Gram matrix and `wᵢ = λᵢ / 2`. -/
theorem exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares
    {Q : QuadraticMap ℝ (ι → ℝ) ℝ} (hQ : (polarBilin Q).Nondegenerate) :
    ∃ U ∈ orthogonalGroup ι ℝ, ∃ w : ι → ℝ, (∀ i, w i ≠ 0) ∧
      Q.comp U.mulVecLin = weightedSumSquares ℝ w :=
  ⟨_, (isHermitian_toMatrix'_polarBilin Q).eigenvectorUnitary.property, _,
    fun i ↦ div_ne_zero (eigenvalues_toMatrix'_polarBilin_ne_zero hQ i) two_ne_zero,
    comp_mulVecLin_eigenvectorUnitary Q _⟩

end QuadraticMap
