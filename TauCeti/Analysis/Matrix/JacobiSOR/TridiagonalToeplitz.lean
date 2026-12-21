/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.JacobiSOR.ConsistentlyOrdered
public import TauCeti.Analysis.Matrix.TridiagonalToeplitz
public import TauCeti.LinearAlgebra.Matrix.IrreduciblyDiagDominant
import TauCeti.Analysis.Matrix.JacobiSOR.YoungFormula
import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# The Jacobi and Gauss–Seidel iterations for tridiagonal Toeplitz matrices

The tridiagonal Toeplitz matrix `T = tridiagonalToeplitz n a b`, with `a` on the diagonal and `b`
on the two neighbouring diagonals, is the model matrix of the iterative methods for linear
systems; for `a = 2` and `b = -1` it is the second difference matrix, the discretisation of
`-u''` on `n` interior points with zero boundary values.

* *Irreducible diagonal dominance.* For `b ≠ 0` the pattern of `T` is the path graph, which is
  connected, so the matrix of norms of `T` is irreducible as soon as `a ≠ 0`. If moreover
  `2 ‖b‖ ≤ ‖a‖` and `n ≥ 1`, every row of `T` is weakly diagonally dominant and its first row
  strictly, as it has a single neighbour; so `T` is irreducibly diagonally dominant. Then `T` is
  invertible by Taussky's theorem (`Matrix.det_ne_zero_of_isIrreduciblyDiagDominant`), its Jacobi
  and Gauss–Seidel matrices have spectral radius less than one
  (`Matrix.IsIrreduciblyDiagDominant.spectralRadius_jacobiMatrix_lt_one` and
  `Matrix.IsIrreduciblyDiagDominant.spectralRadius_sorMatrix_one_lt_one`), and a real `T` with
  `b < 0` and `-2 b ≤ a` is a nonsingular M-matrix whose inverse is entrywise positive.
* *The Jacobi matrix.* For `a ≠ 0` the Jacobi matrix of `T` is
  `tridiagonalToeplitz n 0 (-(b / a))`. The discrete sine vector `ℓ ↦ sin (π (ℓ + 1) / (n + 1))`
  is a positive eigenvector of the nonnegative matrix `tridiagonalToeplitz n 0 1` with
  eigenvalue `2 cos (π / (n + 1))`, so by the Perron–Frobenius theory this is its spectral
  radius; scaling by `c` gives `2 ‖c‖ cos (π / (n + 1))` for `tridiagonalToeplitz n 0 c`. Hence
  the Jacobi matrix of `T` has spectral radius `2 ‖b / a‖ cos (π / (n + 1))`.
* *The Gauss–Seidel matrix.* A tridiagonal matrix is consistently ordered, so the Gauss–Seidel
  matrix of `T` has spectral radius `(2 ‖b / a‖ cos (π / (n + 1))) ^ 2`.

For the second difference matrix, the spectral radii are `ρ_J = cos (π / (n + 1))` and
`ρ_G = cos (π / (n + 1)) ^ 2`. For `n = 3` they are `√2 / 2` and `1 / 2`, and for every `n ≥ 2`
they satisfy `0 < ρ_G < ρ_J < 1`, the second case of the Stein–Rosenberg theorem
`Matrix.stein_rosenberg`.

The spectral radius of a real matrix is that of the complex matrix it defines, as in the
Perron–Frobenius files. For `n = 0` every matrix is empty with spectral radius `0`, and so is the
right-hand side `ENNReal.ofReal (2 * ‖c‖ * cos π)` of the formulas, as `cos π = -1`.

## Main results

* `TauCeti.isIrreducible_map_norm_tridiagonalToeplitz`: the matrix of norms is irreducible.
* `TauCeti.isIrreduciblyDiagDominant_tridiagonalToeplitz`: `T` is irreducibly diagonally dominant
  when `n ≠ 0`, `b ≠ 0` and `2 ‖b‖ ≤ ‖a‖`;
  `TauCeti.isIrreduciblyDiagDominant_tridiagonalToeplitz_two_neg_one` is the case of the second
  difference matrix.
* `TauCeti.inv_tridiagonalToeplitz_apply_pos`: for real `b < 0` and `-2 b ≤ a`, every entry of
  the inverse of `T` is positive.
* `TauCeti.spectralRadius_tridiagonalToeplitz_zero`: the spectral radius of the complex matrix
  `tridiagonalToeplitz n 0 c` is `2 ‖c‖ cos (π / (n + 1))`;
  `TauCeti.spectralRadius_map_tridiagonalToeplitz_zero` is the real case.
* `TauCeti.isConsistentlyOrdered_tridiagonalToeplitz`: `T` is consistently ordered.
* `TauCeti.matrixJacobiMatrix_tridiagonalToeplitz`: the Jacobi matrix of `T` is
  `tridiagonalToeplitz n 0 (-(b / a))`.
* `TauCeti.spectralRadius_matrixJacobiMatrix_tridiagonalToeplitz`,
  `TauCeti.spectralRadius_sorMatrix_one_tridiagonalToeplitz`: the spectral radii of the Jacobi
  and the Gauss–Seidel matrices of a complex `T`;
  `TauCeti.spectralRadius_map_matrixJacobiMatrix_tridiagonalToeplitz` and
  `TauCeti.spectralRadius_map_sorMatrix_one_tridiagonalToeplitz` are the real case.
* `TauCeti.spectralRadius_map_matrixJacobiMatrix_tridiagonalToeplitz_two_neg_one`,
  `TauCeti.spectralRadius_map_sorMatrix_one_tridiagonalToeplitz_two_neg_one`:
  `ρ_J = cos (π / (n + 1))` and `ρ_G = cos (π / (n + 1)) ^ 2` for the second difference matrix.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Definition 4.5 and Theorem 4.9, pp. 119–121.
* W. Auzinger and J. M. Melenk, *Iterative Solution of Large Linear Systems*, lecture notes,
  TU Wien, 2023: Definition 5.4 and Theorems 5.4 and 5.5, pp. 35–37.
* Richard S. Varga, *Matrix Iterative Analysis*, second edition, Springer, 2000: Section 4.1 and
  Corollary 4.5, the model problem and the Gauss–Seidel spectral radius.
-/

public section

open Finset Real

namespace TauCeti

variable {n : ℕ}

section Dominance

/-- The pattern of a tridiagonal Toeplitz matrix with nonzero coefficients is irreducible: the
matrix of norms of `tridiagonalToeplitz n a b` is irreducible when `a ≠ 0` and `b ≠ 0`, as the
path graph on the indices is connected. -/
theorem isIrreducible_map_norm_tridiagonalToeplitz {R : Type*} [NormedCommRing R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) : ((tridiagonalToeplitz n a b).map norm).IsIrreducible := by
  refine (Matrix.isIrreducible_iff_forall_transGen (A := (tridiagonalToeplitz n a b).map norm)
    fun _ _ ↦ by simp).2 fun i j ↦ ?_
  have hreach := (SimpleGraph.reachable_iff_reflTransGen i j).1
    (SimpleGraph.preconnected_pathGraph n i j)
  -- The positive diagonal entry at `i` makes the chain nonempty also when `i = j`.
  refine Relation.TransGen.head' (b := i) (by simpa using ha)
    (Relation.ReflTransGen.mono (fun k l hkl ↦ ?_) _ _ hreach)
  rw [Matrix.map_apply, tridiagonalToeplitz_apply, ite_eq_right hkl.ne,
    ite_eq_left (SimpleGraph.pathGraph_adj.1 hkl)]
  exact norm_pos_iff.2 hb

variable {K : Type*} [NormedField K] {a b : K}

/-- The sum of the norms of the off-diagonal entries in a row of a tridiagonal Toeplitz matrix:
one `‖b‖` for each neighbour of the row index. -/
private theorem sum_erase_norm_tridiagonalToeplitz_apply (i : Fin n) :
    ∑ j ∈ univ.erase i, ‖tridiagonalToeplitz n a b i j‖ =
      (if 0 < i.val then ‖b‖ else 0) + if i.val + 1 < n then ‖b‖ else 0 := by
  have h := sum_tridiagonalToeplitz_apply n ‖a‖ ‖b‖ i
  rw [← tridiagonalToeplitz_map n a b norm_zero, ← add_sum_erase _ _ (mem_univ i),
    Matrix.map_apply, tridiagonalToeplitz_apply_self] at h
  simp only [Matrix.map_apply] at h
  linarith

/-- A tridiagonal Toeplitz matrix of order `n ≥ 1` with `b ≠ 0` and `2 ‖b‖ ≤ ‖a‖` is irreducibly
diagonally dominant: every row is weakly diagonally dominant, and the first row strictly. -/
theorem isIrreduciblyDiagDominant_tridiagonalToeplitz (hn : n ≠ 0) (hb : b ≠ 0)
    (hab : 2 * ‖b‖ ≤ ‖a‖) : (tridiagonalToeplitz n a b).IsIrreduciblyDiagDominant := by
  have hb₀ : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha : a ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨isIrreducible_map_norm_tridiagonalToeplitz ha hb, fun i ↦ ?_,
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, ?_⟩⟩
  · rw [sum_erase_norm_tridiagonalToeplitz_apply, tridiagonalToeplitz_apply_self]
    split_ifs <;> linarith
  · rw [sum_erase_norm_tridiagonalToeplitz_apply, tridiagonalToeplitz_apply_self,
      ite_eq_right (by simp)]
    split_ifs <;> linarith

/-- The second difference matrix `tridiagonalToeplitz n 2 (-1)` of order `n ≥ 1` is irreducibly
diagonally dominant, its first and last rows being strictly dominant. -/
theorem isIrreduciblyDiagDominant_tridiagonalToeplitz_two_neg_one {𝕜 : Type*} [RCLike 𝕜]
    (hn : n ≠ 0) : (tridiagonalToeplitz n (2 : 𝕜) (-1)).IsIrreduciblyDiagDominant :=
  isIrreduciblyDiagDominant_tridiagonalToeplitz hn (by simp) (by simp [RCLike.norm_ofNat])

/-- Every entry of the inverse of a real tridiagonal Toeplitz matrix with `b < 0` and `-2 b ≤ a`
is positive. Such a matrix, for instance the second difference matrix `tridiag(-1, 2, -1)`, is
thus a nonsingular M-matrix: its off-diagonal entries are nonpositive, and its inverse is nonzero,
hence a true inverse. (For `n = 0` there are no entries.) -/
theorem inv_tridiagonalToeplitz_apply_pos {a b : ℝ} (hb : b < 0) (hab : -(2 * b) ≤ a)
    (i j : Fin n) : 0 < (tridiagonalToeplitz n a b)⁻¹ i j := by
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt i.isLt)
  refine (Matrix.isUnit_and_inv_pos_of_isIrreduciblyDiagDominant (fun _ ↦ ?_)
    (fun k l hkl ↦ ?_) (isIrreduciblyDiagDominant_tridiagonalToeplitz hn hb.ne ?_)).2 i j
  · rw [tridiagonalToeplitz_apply_self]
    linarith
  · rw [tridiagonalToeplitz_apply, ite_eq_right hkl]
    split_ifs <;> linarith
  · rw [Real.norm_of_nonpos hb.le, Real.norm_of_nonneg (by linarith)]
    linarith

end Dominance

/-- The zero-diagonal tridiagonal Toeplitz matrix `tridiagonalToeplitz n 0 c`, with `c` on the two
neighbouring diagonals, has spectral radius `2 ‖c‖ cos (π / (n + 1))`. (The value is taken through
`ENNReal.ofReal`, so that for `n = 0`, where `cos π = -1`, both sides are `0`.) -/
theorem spectralRadius_tridiagonalToeplitz_zero (n : ℕ) (c : ℂ) :
    spectralRadius ℂ (tridiagonalToeplitz n 0 c) =
      ENNReal.ofReal (2 * ‖c‖ * cos (π / (n + 1))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : 2 * ‖c‖ * cos (π / ((0 : ℕ) + 1)) ≤ 0 := by
      rw [Nat.cast_zero, zero_add, div_one, cos_pi]
      nlinarith [norm_nonneg c]
    rw [ENNReal.ofReal_of_nonpos this]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- The case `c = 1`, by the Perron–Frobenius theorem: the discrete sine vector is a positive
  -- eigenvector of the nonnegative real matrix `tridiagonalToeplitz n 0 1`.
  have key : spectralRadius ℂ (tridiagonalToeplitz n (0 : ℂ) 1) =
      ENNReal.ofReal (2 * cos (π / (n + 1))) := by
    have h : tridiagonalToeplitz n (0 : ℂ) 1 = (tridiagonalToeplitz n (0 : ℝ) 1).map (↑) := by
      simp
    rw [h]
    refine Matrix.spectralRadius_eq_of_mulVec_eq_smul (v := sineVector n ⟨0, hn⟩)
      (fun i j ↦ ?_) (fun l ↦ ?_) ?_
    · rw [tridiagonalToeplitz_apply]
      split_ifs <;> simp
    · have h := pi_mul_succ_div_succ_mem_Ioo l
      simpa [sineVector_apply] using sin_pos_of_pos_of_lt_pi h.1 h.2
    · rw [(tridiagonalToeplitz_mulVec_sineVector n 0 1 ⟨0, hn⟩).2]
      simp
  have hc : tridiagonalToeplitz n (0 : ℂ) c = c • tridiagonalToeplitz n 0 1 := by
    rw [smul_tridiagonalToeplitz, mul_zero, mul_one]
  rw [hc, spectralRadius_smul, key, mul_comm 2 ‖c‖, mul_assoc,
    ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

/-- The zero-diagonal real tridiagonal Toeplitz matrix `tridiagonalToeplitz n 0 c`, viewed as a
complex matrix, has spectral radius `2 |c| cos (π / (n + 1))`. (The value is taken through
`ENNReal.ofReal`, so that for `n = 0`, where `cos π = -1`, both sides are `0`.) -/
theorem spectralRadius_map_tridiagonalToeplitz_zero (n : ℕ) (c : ℝ) :
    spectralRadius ℂ ((tridiagonalToeplitz n 0 c).map ((↑) : ℝ → ℂ)) =
      ENNReal.ofReal (2 * |c| * cos (π / (n + 1))) := by
  simp [spectralRadius_tridiagonalToeplitz_zero]

/-- A tridiagonal Toeplitz matrix over a field is consistently ordered, as is every tridiagonal
matrix. -/
theorem isConsistentlyOrdered_tridiagonalToeplitz {K : Type*} [Field K] (a b : K) :
    (tridiagonalToeplitz n a b).IsConsistentlyOrdered := by
  have h := Matrix.IsSymm.isTridiagonal_of_isUpperHessenberg (isSymm_tridiagonalToeplitz n a b)
    (Matrix.isUpperHessenberg_fin_iff.2 fun _ _ hij ↦
      tridiagonalToeplitz_apply_eq_zero a b (Or.inr hij))
  exact Matrix.isConsistentlyOrdered_of_isUpperHessenberg_of_isUpperHessenberg_transpose
    h.isUpperHessenberg h.isUpperHessenberg_transpose

/-- The Jacobi matrix of the tridiagonal Toeplitz matrix with coefficients `a ≠ 0` and `b` is the
tridiagonal Toeplitz matrix with coefficients `0` and `-(b / a)`. -/
theorem matrixJacobiMatrix_tridiagonalToeplitz {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (b : K) :
    Matrix.jacobiMatrix (tridiagonalToeplitz n a b) = tridiagonalToeplitz n 0 (-(b / a)) := by
  ext i j
  rw [Matrix.jacobiMatrix_apply fun _ ↦ by simpa using ha.isUnit, tridiagonalToeplitz_apply_self,
    Ring.inverse_eq_inv', tridiagonalToeplitz_apply, tridiagonalToeplitz_apply]
  by_cases h : i = j
  · subst h
    simp [ha]
  · rw [Matrix.one_apply_ne h, ite_eq_right h, ite_eq_right h]
    split_ifs <;> field_simp <;> ring

/-- The Jacobi matrix of the complex tridiagonal Toeplitz matrix with coefficients `a ≠ 0` and `b`
has spectral radius `2 ‖b / a‖ cos (π / (n + 1))`. (The value is taken through
`ENNReal.ofReal`, so that for `n = 0`, where `cos π = -1`, both sides are `0`.) -/
theorem spectralRadius_matrixJacobiMatrix_tridiagonalToeplitz {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    spectralRadius ℂ (Matrix.jacobiMatrix (tridiagonalToeplitz n a b)) =
      ENNReal.ofReal (2 * ‖b / a‖ * cos (π / (n + 1))) := by
  rw [matrixJacobiMatrix_tridiagonalToeplitz ha, spectralRadius_tridiagonalToeplitz_zero, norm_neg]

/-- The Jacobi matrix of the real tridiagonal Toeplitz matrix with coefficients `a ≠ 0` and `b`
has spectral radius `2 |b / a| cos (π / (n + 1))`. (The value is taken through
`ENNReal.ofReal`, so that for `n = 0`, where `cos π = -1`, both sides are `0`.) -/
theorem spectralRadius_map_matrixJacobiMatrix_tridiagonalToeplitz {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    spectralRadius ℂ ((Matrix.jacobiMatrix (tridiagonalToeplitz n a b)).map ((↑) : ℝ → ℂ)) =
      ENNReal.ofReal (2 * |b / a| * cos (π / (n + 1))) := by
  rw [matrixJacobiMatrix_tridiagonalToeplitz ha, spectralRadius_map_tridiagonalToeplitz_zero,
    abs_neg]

/-- The Gauss–Seidel matrix `sorMatrix A 1` of the complex tridiagonal Toeplitz matrix `A` with
coefficients `a` and `b` has spectral radius `(2 ‖b / a‖ cos (π / (n + 1))) ^ 2`, the square of
the spectral radius of its Jacobi matrix when `a ≠ 0`. (The square is taken in `ℝ≥0∞`, so that for
`n = 0` both sides are `0`. For `a = 0` both sides are `0` as well: the lower triangular part
`D + L` of `A` is singular, so that `sorMatrix A 1 = 0`, and `b / 0 = 0`.) -/
theorem spectralRadius_sorMatrix_one_tridiagonalToeplitz (a b : ℂ) :
    spectralRadius ℂ (Matrix.sorMatrix (tridiagonalToeplitz n a b) 1) =
      ENNReal.ofReal (2 * ‖b / a‖ * cos (π / (n + 1))) ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h : Matrix.sorMatrix (tridiagonalToeplitz n (0 : ℂ) b) 1 = 0 := by
      rw [Matrix.sorMatrix_def, Matrix.nonsing_inv_apply_not_isUnit, Matrix.zero_mul]
      rw [Matrix.det_diagonal_add_smul_strictLowerPart]
      simp [hn.ne']
    simp [h]
  rw [(isConsistentlyOrdered_tridiagonalToeplitz _ _).spectralRadius_sorMatrix_one
      fun _ ↦ by simpa using ha, spectralRadius_matrixJacobiMatrix_tridiagonalToeplitz ha]

/-- The Gauss–Seidel matrix `sorMatrix A 1` of the real tridiagonal Toeplitz matrix `A` with
coefficients `a` and `b` has spectral radius `(2 |b / a| cos (π / (n + 1))) ^ 2`, the square of
the spectral radius of its Jacobi matrix when `a ≠ 0`. (The square is taken in `ℝ≥0∞`, so that for
`n = 0` both sides are `0`. For `a = 0` both sides are `0` as well.) -/
theorem spectralRadius_map_sorMatrix_one_tridiagonalToeplitz (a b : ℝ) :
    spectralRadius ℂ ((Matrix.sorMatrix (tridiagonalToeplitz n a b) 1).map ((↑) : ℝ → ℂ)) =
      ENNReal.ofReal (2 * |b / a| * cos (π / (n + 1))) ^ 2 := by
  -- `Complex.ofRealHom` is the coercion `(↑) : ℝ → ℂ`, bundled as a ring homomorphism.
  have hsor : (Matrix.sorMatrix (tridiagonalToeplitz n a b) 1).map ((↑) : ℝ → ℂ) =
      Matrix.sorMatrix ((tridiagonalToeplitz n a b).map ((↑) : ℝ → ℂ)) 1 := by
    have h := Matrix.sorMatrix_map Complex.ofRealHom (tridiagonalToeplitz n a b) 1
    rw [map_one] at h
    exact h
  rw [hsor, tridiagonalToeplitz_map _ _ _ Complex.ofReal_zero,
    spectralRadius_sorMatrix_one_tridiagonalToeplitz, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_eq_abs]

/-- The Jacobi matrix of the second difference matrix `tridiag(-1, 2, -1)` of order `n` has
spectral radius `cos (π / (n + 1))`. (The value is taken through
`ENNReal.ofReal`, so that for `n = 0`, where `cos π = -1`, both sides are `0`.) -/
theorem spectralRadius_map_matrixJacobiMatrix_tridiagonalToeplitz_two_neg_one :
    spectralRadius ℂ
        ((Matrix.jacobiMatrix (tridiagonalToeplitz n (2 : ℝ) (-1))).map ((↑) : ℝ → ℂ)) =
      ENNReal.ofReal (cos (π / (n + 1))) := by
  rw [spectralRadius_map_matrixJacobiMatrix_tridiagonalToeplitz two_ne_zero]
  norm_num

/-- The Gauss–Seidel matrix of the second difference matrix `tridiag(-1, 2, -1)` of order `n` has
spectral radius `cos (π / (n + 1)) ^ 2`, the square being taken in `ℝ≥0∞`. -/
theorem spectralRadius_map_sorMatrix_one_tridiagonalToeplitz_two_neg_one :
    spectralRadius ℂ
        ((Matrix.sorMatrix (tridiagonalToeplitz n (2 : ℝ) (-1)) 1).map ((↑) : ℝ → ℂ)) =
      ENNReal.ofReal (cos (π / (n + 1))) ^ 2 := by
  rw [spectralRadius_map_sorMatrix_one_tridiagonalToeplitz]
  norm_num

end TauCeti
