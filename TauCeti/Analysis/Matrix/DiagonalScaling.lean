/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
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
* `Matrix.dotProduct_sqrt_mul_self` and `Matrix.dotProduct_unitDiagonalScaling_mulVec_sqrt_mul`:
  at `w = D v`, the squared norm is the diagonal-weighted sum of squares and the scaled
  quadratic form equals the original form at `v`.
* `Matrix.lt_dotProduct_unitDiagonalScaling_mulVec_iff`: a strict Rayleigh bound for the
  scaled matrix is equivalent to the corresponding weighted bound for the original matrix.
* `Matrix.diag_pos_of_lt_unitDiagonalScaling_mulVec` and
  `Matrix.lt_one_of_lt_unitDiagonalScaling_mulVec`: a nonnegative strict lower bound forces
  positive diagonal entries, and any strict lower bound is below one for a nonempty index set.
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

variable [Fintype ι]

/-- Multiplying each coordinate by the square root of its diagonal entry turns the
squared norm into the sum of squares weighted by the diagonal. -/
theorem dotProduct_sqrt_mul_self (A : Matrix ι ι ℝ) (hA : ∀ i, 0 ≤ A i i) (v : ι → ℝ) :
    (fun i ↦ Real.sqrt (A i i) * v i) ⬝ᵥ (fun i ↦ Real.sqrt (A i i) * v i) =
      ∑ i, A i i * v i ^ 2 := by
  rw [dotProduct_self_eq_sum_sq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hA i)]

/-- Evaluating the scaled quadratic form at `D v`, where `D` is the diagonal matrix of
square roots, gives the original quadratic form at `v`. -/
theorem dotProduct_unitDiagonalScaling_mulVec_sqrt_mul (A : Matrix ι ι ℝ)
    (hA : ∀ i, 0 < A i i) (v : ι → ℝ) :
    (fun i ↦ Real.sqrt (A i i) * v i) ⬝ᵥ
      (A.unitDiagonalScaling *ᵥ (fun i ↦ Real.sqrt (A i i) * v i)) = v ⬝ᵥ (A *ᵥ v) := by
  classical
  let s := fun i ↦ (Real.sqrt (A i i))⁻¹
  let w := fun i ↦ Real.sqrt (A i i) * v i
  have hw : diagonal s *ᵥ w = v := by
    funext i
    rw [mulVec_diagonal]
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hA i)).ne' (v i)
  rw [A.unitDiagonalScaling_eq_diagonal_mul_mul_diagonal (fun i ↦ (hA i).le)]
  simpa only [diagonal_transpose, hw] using
    dotProduct_transpose_mul_mul_mulVec (diagonal s) A (diagonal s) w w

variable {A : Matrix ι ι ℝ} {t : ℝ}

/-- Transfer a strict lower bound for the unit-diagonal scaling to a weighted lower
bound for the original quadratic form, and conversely. -/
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
  rw [hn, he, A.dotProduct_sqrt_mul_self (fun i ↦ (hA i).le),
    A.dotProduct_unitDiagonalScaling_mulVec_sqrt_mul hA]

/-- Each diagonal entry of the scaled matrix is its Rayleigh quotient at a coordinate
vector and therefore exceeds any strict lower bound on those quotients. -/
theorem lt_unitDiagonalScaling_apply_self (A : Matrix ι ι ℝ)
    (h : ∀ v : ι → ℝ, v ≠ 0 → t * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v))
    (i : ι) : t < A.unitDiagonalScaling i i := by
  classical
  have hv : Pi.single i (1 : ℝ) ≠ (0 : ι → ℝ) := Pi.single_ne_zero_iff.mpr one_ne_zero
  simpa only [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
    col_apply] using h _ hv

/-- A nonnegative strict lower bound for the scaled Rayleigh quotients forces every
diagonal entry of the original matrix to be positive. -/
theorem diag_pos_of_lt_unitDiagonalScaling_mulVec (ht : 0 ≤ t)
    (hH : ∀ v : ι → ℝ, v ≠ 0 → t * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v))
    (i : ι) : 0 < A i i := by
  have hi := ht.trans_lt (A.lt_unitDiagonalScaling_apply_self hH i)
  rw [unitDiagonalScaling_apply] at hi
  by_contra! h
  exact hi.not_ge (div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _))

/-- A strict lower bound for the scaled Rayleigh quotients is less than one whenever
there is at least one coordinate. The diagonal need not be positive. -/
theorem lt_one_of_lt_unitDiagonalScaling_mulVec [Nonempty ι]
    (hH : ∀ v : ι → ℝ, v ≠ 0 → t * (v ⬝ᵥ v) < v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v)) :
    t < 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := A.lt_unitDiagonalScaling_apply_self hH i
  rw [unitDiagonalScaling_apply, Real.sqrt_mul_self_eq_abs] at hi
  exact hi.trans_le (div_le_one_of_le₀ (le_abs_self _) (abs_nonneg _))

end Matrix
