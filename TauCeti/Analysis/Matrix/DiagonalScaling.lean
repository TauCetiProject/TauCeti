/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import TauCeti.Data.Matrix.DotProduct

/-!
# Unit diagonal scaling

For a real matrix with positive diagonal, scaling both axes by the reciprocal square roots
of the diagonal entries gives a matrix with unit diagonal.

## Main definitions

* `Matrix.unitDiagonalScaling A`: the matrix with entries `A i j / √(A i i * A j j)`.

## Main results

* `Matrix.unitDiagonalScaling_apply_self`: the diagonal entry at `i` is `1` when `0 < A i i`.
* `Matrix.unitDiagonalScaling_submatrix`: scaling commutes with taking a principal submatrix.
* `Matrix.unitDiagonalScaling_eq_diagonal_mul_mul_diagonal`: for a nonnegative diagonal the scaling
  is `S * A * S` with `S` the diagonal matrix of the reciprocals `(√(A i i))⁻¹` (with `0⁻¹ = 0`);
  for a positive diagonal `S = D⁻¹` with `D` the diagonal matrix of the square roots.
* `Matrix.dotProduct_unitDiagonalScaling_mulVec`: for a nonnegative diagonal the quadratic form of
  the scaling at `v` is that of `A` at `D⁻¹ v`.
* `Real.sqrt_mul_dotProduct_sqrt_mul`: for nonnegative weights `d`, multiplying both vectors
  coordinatewise by `√d` turns their dot product into the `d`-weighted dot product.
* `Matrix.diagonal_inv_sqrt_mulVec_sqrt_mul` and
  `Matrix.dotProduct_diagonal_inv_sqrt_mul_mul_diagonal_mulVec_sqrt_mul`: for positive weights
  `d` and `D = diag(√d)`, inverse scaling recovers `v` from `D v` and the quadratic form of
  `D⁻¹ M D⁻¹` at `D v` equals that of `M` at `v`.
* `Matrix.dotProduct_unitDiagonalScaling_mulVec_sqrt_mul`: for a positive diagonal, the scaled
  quadratic form at `D v` equals the original form at `v`, with `d` the diagonal of `A`.
* `Matrix.lt_dotProduct_unitDiagonalScaling_mulVec_iff`: for a positive diagonal, a strict
  Rayleigh bound for the scaled matrix is equivalent to the corresponding weighted bound
  for the original matrix.
* `Matrix.diag_pos_of_lt_dotProduct_unitDiagonalScaling_mulVec` and
  `Matrix.lt_one_of_lt_dotProduct_unitDiagonalScaling_mulVec`: a nonnegative strict lower bound
  forces positive diagonal entries. Every strict lower bound is below one for nonempty indices.
* `Matrix.IsSymm.posDef_of_lt_dotProduct_unitDiagonalScaling_mulVec`: a symmetric matrix
  is positive definite if its scaled Rayleigh quotients exceed a nonnegative threshold.
-/

public section

noncomputable section

namespace Matrix

variable {ι : Type*}

/-- The matrix with entries `A i j / √(A i i * A j j)`. For a positive diagonal it is
`D⁻¹ A D⁻¹` with `D = diag(A)^{1/2}`; a positive diagonal entry becomes `1`. -/
def unitDiagonalScaling (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j / Real.sqrt (A i i * A j j)

/-- The entries of the unit diagonal scaling. -/
@[simp]
theorem unitDiagonalScaling_apply (A : Matrix ι ι ℝ) (i j : ι) :
    unitDiagonalScaling A i j = A i j / Real.sqrt (A i i * A j j) :=
  by rw [unitDiagonalScaling, Matrix.of_apply]

/-- The unit diagonal scaling has diagonal entry `1` where `A` has a positive diagonal entry. -/
@[simp high]
theorem unitDiagonalScaling_apply_self {A : Matrix ι ι ℝ} {i : ι}
    (h : 0 < A i i) : unitDiagonalScaling A i i = 1 := by
  rw [unitDiagonalScaling_apply, Real.sqrt_mul_self h.le, div_self h.ne']

/-- Scaling commutes with reindexing rows and columns by the same map, in particular with taking a
principal submatrix. -/
@[simp]
theorem unitDiagonalScaling_submatrix {κ : Type*} (A : Matrix ι ι ℝ) (e : κ → ι) :
    (A.submatrix e e).unitDiagonalScaling = A.unitDiagonalScaling.submatrix e e := by
  ext i j
  simp only [unitDiagonalScaling_apply, submatrix_apply]

/-- For a nonnegative diagonal, the scaling is multiplication on both sides by the diagonal
matrix of reciprocal square roots, with `0⁻¹ = 0` at a zero diagonal entry. -/
theorem unitDiagonalScaling_eq_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : ∀ i, 0 ≤ A i i) :
    A.unitDiagonalScaling = diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
      diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) := by
  ext i j
  rw [unitDiagonalScaling_apply, mul_diagonal, diagonal_mul, Real.sqrt_mul (h i),
    div_eq_mul_inv, mul_inv]
  ac_rfl

/-- For a nonnegative diagonal, the quadratic form of the unit diagonal scaling at `v` is the
quadratic form of `A` at the vector `D⁻¹ v` of entries `v i / √(A i i)`. -/
theorem dotProduct_unitDiagonalScaling_mulVec [Fintype ι] (A : Matrix ι ι ℝ)
    (h : ∀ i, 0 ≤ A i i) (v : ι → ℝ) :
    v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v) =
      (fun i ↦ v i / Real.sqrt (A i i)) ⬝ᵥ (A *ᵥ fun i ↦ v i / Real.sqrt (A i i)) := by
  simp only [dotProduct, mulVec, unitDiagonalScaling_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.sqrt_mul (h i), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

variable [Fintype ι]

/-- For nonnegative weights `d`, the dot product after multiplying both vectors
coordinatewise by `√d` is the `d`-weighted dot product of the original vectors. -/
theorem _root_.Real.sqrt_mul_dotProduct_sqrt_mul (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (v w : ι → ℝ) :
    (fun i ↦ Real.sqrt (d i) * v i) ⬝ᵥ (fun i ↦ Real.sqrt (d i) * w i) =
      ∑ i, d i * v i * w i :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hd i), mul_assoc]

/-- For positive weights `d`, inverse square-root scaling cancels square-root scaling. -/
theorem diagonal_inv_sqrt_mulVec_sqrt_mul [DecidableEq ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (v : ι → ℝ) :
    diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *ᵥ (fun i ↦ Real.sqrt (d i) * v i) = v := by
  funext i
  rw [mulVec_diagonal]
  exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hd i)).ne' (v i)

/-- For positive weights `d` and `D = diag(√d)`, the quadratic form of `D⁻¹ M D⁻¹` at `D v`
equals that of `M` at `v`. The weights need not come from `M`. -/
theorem dotProduct_diagonal_inv_sqrt_mul_mul_diagonal_mulVec_sqrt_mul [DecidableEq ι]
    (M : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (v : ι → ℝ) :
    (fun i ↦ Real.sqrt (d i) * v i) ⬝ᵥ
      ((diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * M * diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)) *ᵥ
        (fun i ↦ Real.sqrt (d i) * v i)) = v ⬝ᵥ (M *ᵥ v) := by
  let D := diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  let w := fun i ↦ Real.sqrt (d i) * v i
  simpa only [D, w, diagonal_transpose, diagonal_inv_sqrt_mulVec_sqrt_mul d hd] using
    dotProduct_transpose_mul_mul_mulVec D M D w w

/-- For a positive diagonal, evaluating the scaled quadratic form at `D v`, where `D` is
the diagonal matrix of square roots, gives the original quadratic form at `v`. -/
theorem dotProduct_unitDiagonalScaling_mulVec_sqrt_mul (A : Matrix ι ι ℝ)
    (hA : ∀ i, 0 < A i i) (v : ι → ℝ) :
    (fun i ↦ Real.sqrt (A i i) * v i) ⬝ᵥ
      (A.unitDiagonalScaling *ᵥ (fun i ↦ Real.sqrt (A i i) * v i)) = v ⬝ᵥ (A *ᵥ v) := by
  classical
  rw [A.unitDiagonalScaling_eq_diagonal_mul_mul_diagonal (fun i ↦ (hA i).le)]
  exact dotProduct_diagonal_inv_sqrt_mul_mul_diagonal_mulVec_sqrt_mul A A.diag hA v

variable {A : Matrix ι ι ℝ} {t : ℝ}

/-- For a positive diagonal, a strict lower bound for the unit-diagonal scaling is
equivalent to a weighted lower bound for the original quadratic form. -/
theorem lt_dotProduct_unitDiagonalScaling_mulVec_iff (hA : ∀ i, 0 < A i i) (t : ℝ) :
    (∀ w : ι → ℝ, w ≠ 0 → t * (w ⬝ᵥ w) < w ⬝ᵥ (A.unitDiagonalScaling *ᵥ w)) ↔
      ∀ v : ι → ℝ, v ≠ 0 → t * (∑ i, A i i * v i ^ 2) < v ⬝ᵥ (A *ᵥ v) := by
  let f (i : ι) := (Real.sqrt (A i i) * · : ℝ → ℝ)
  have hf : Function.Bijective (Pi.map f) :=
    Function.Bijective.piMap fun i ↦ mulLeft_bijective₀ _ (Real.sqrt_pos.mpr (hA i)).ne'
  have hz : Pi.map f 0 = 0 := by funext i; simp [f]
  rw [hf.surjective.forall]
  refine forall_congr' fun v ↦ ?_
  have hn : Pi.map f v ≠ Pi.map f 0 ↔ v ≠ 0 := hf.injective.ne_iff
  rw [hz] at hn
  have he : Pi.map f v = fun i ↦ Real.sqrt (A i i) * v i := funext (Pi.map_apply f v)
  rw [hn, he, Real.sqrt_mul_dotProduct_sqrt_mul (fun i ↦ A i i) (fun i ↦ (hA i).le),
    A.dotProduct_unitDiagonalScaling_mulVec_sqrt_mul hA]
  simp only [sq, mul_assoc]

/-- A nonnegative strict lower bound for the scaled Rayleigh quotients forces every
diagonal entry of the original matrix to be positive. -/
theorem diag_pos_of_lt_dotProduct_unitDiagonalScaling_mulVec (ht : 0 ≤ t)
    (hH : ∀ v : ι → ℝ, v ≠ 0 → t * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v))
    (i : ι) : 0 < A i i := by
  have hi := ht.trans_lt (lt_apply_self_of_lt_dotProduct_mulVec hH i)
  rw [unitDiagonalScaling_apply] at hi
  by_contra! h
  exact hi.not_ge (div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _))

/-- A strict lower bound for the scaled Rayleigh quotients is less than one whenever
there is at least one coordinate. The diagonal need not be positive. -/
theorem lt_one_of_lt_dotProduct_unitDiagonalScaling_mulVec [Nonempty ι]
    (hH : ∀ v : ι → ℝ, v ≠ 0 → t * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v)) :
    t < 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := lt_apply_self_of_lt_dotProduct_mulVec hH i
  rw [unitDiagonalScaling_apply, Real.sqrt_mul_self_eq_abs] at hi
  exact hi.trans_le (div_le_one_of_le₀ (le_abs_self _) (abs_nonneg _))

/-- A nonnegative strict lower bound on the scaled Rayleigh quotients implies
positive definiteness of the original symmetric matrix. -/
theorem IsSymm.posDef_of_lt_dotProduct_unitDiagonalScaling_mulVec (hA : A.IsSymm)
    (ht : 0 ≤ t)
    (hH : ∀ v : ι → ℝ, v ≠ 0 → t * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v)) :
    A.PosDef := by
  have hd := diag_pos_of_lt_dotProduct_unitDiagonalScaling_mulVec ht hH
  rw [lt_dotProduct_unitDiagonalScaling_mulVec_iff hd] at hH
  refine posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hA, ?_⟩
  intro v hv
  rw [star_trivial]
  exact lt_of_le_of_lt (mul_nonneg ht (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hd i).le (sq_nonneg _))) (hH v hv)

end Matrix
