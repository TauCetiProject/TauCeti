/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Tridiagonal Toeplitz matrices and discrete sine vectors

The symmetric tridiagonal Toeplitz matrix `tridiag(b, a, b)` of order `n` is the Jacobi matrix
with constant coefficients. Its eigenvectors are the discrete sine vectors
`ℓ ↦ sin (π (j + 1) (ℓ + 1) / (n + 1))`, `j < n`, with eigenvalues
`a + 2 b cos (π (j + 1) / (n + 1))`, and these vectors are pairwise orthogonal with squared
Euclidean norm `(n + 1) / 2`.

## Main definitions

* `TauCeti.tridiagonalToeplitz n a b`: the `n × n` matrix with `a` on the diagonal and `b` on the
  two neighbouring diagonals.
* `TauCeti.sineVector n j`: the discrete sine vector of frequency `j + 1` on `n` interior points.

## Main results

* `TauCeti.tridiagonalToeplitz_add`, `TauCeti.tridiagonalToeplitz_sub`,
  `TauCeti.smul_tridiagonalToeplitz`, `TauCeti.tridiagonalToeplitz_one_zero`: sums, differences,
  scalar multiples and the identity stay tridiagonal Toeplitz, so `1 - c • T` is again of this
  form.
* `TauCeti.tridiagonalToeplitz_map`: a map sending `0` to `0`, applied entrywise, gives the
  tridiagonal Toeplitz matrix of the images of the coefficients.
* `TauCeti.tridiagonalToeplitz_mulVec_of_zero_boundary`: the matrix acts on the interior values
  of a sequence with zero boundary values by the three-point stencil
  `a w_i + b w_{i-1} + b w_{i+1}`.
* `TauCeti.l2_opNorm_adjMatrix_pathGraph_le_two`: the adjacency matrix of a path has spectral norm
  at most `2`.
* `TauCeti.norm_sq_tridiagonalToeplitz_neg_two_one_le`: `‖T x‖² ≤ -4 ⟪T x, x⟫` for
  `T = tridiag(1, -2, 1)`.
* `TauCeti.sum_tridiagonalToeplitz_apply`: the row sums.
* `TauCeti.tridiagonalToeplitz_mulVec_sineVector`: the sine vectors are nonzero eigenvectors of
  every `tridiagonalToeplitz n a b`, with eigenvalue `a + 2 b cos (π (j + 1) / (n + 1))`; for the
  discrete Dirichlet Laplacian `tridiag(-1, 2, -1)` the eigenvalue is
  `4 sin² (π (j + 1) / (2 (n + 1)))`
  (`TauCeti.tridiagonalToeplitz_two_neg_one_mulVec_sineVector`).
* `TauCeti.sineVector_dotProduct`: the sine vectors are pairwise orthogonal with squared norm
  `(n + 1) / 2`.

## References

* A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, 2nd ed.,
  Cambridge University Press, 2009, Lemma 12.5.

The zero-boundary stencil is adapted from `NASC.tridiagonalToeplitz_mulVec_of_zero_boundary` in
`NASC/FiniteDifferences/Stability.lean` of lean-NASC (https://github.com/bjbraams/lean-NASC).
The eigenpair computation reuses `SimpleGraph.adjMatrix_pathGraph_mulVec_pathSinVec` through
`TauCeti.sineVector_eq_pathSinVec` and the decomposition into identity and path adjacency matrices.
-/

public section

noncomputable section

open Finset Matrix Real

namespace TauCeti

section Ring

variable {R : Type*} [CommRing R]

/-- The symmetric tridiagonal Toeplitz matrix of order `n` with `a` on the diagonal and `b` on the
two neighbouring diagonals: the Jacobi matrix with constant coefficients. -/
def tridiagonalToeplitz (n : ℕ) (a b : R) : Matrix (Fin n) (Fin n) R :=
  jacobiMatrix (fun _ ↦ b) (fun _ ↦ a) (fun _ ↦ b) n

/-- `tridiagonalToeplitz n a b` is the Jacobi matrix with constant coefficients. -/
theorem tridiagonalToeplitz_def (n : ℕ) (a b : R) :
    tridiagonalToeplitz n a b = jacobiMatrix (fun _ ↦ b) (fun _ ↦ a) (fun _ ↦ b) n :=
  (rfl)

/-- The entries of `tridiagonalToeplitz n a b`. -/
theorem tridiagonalToeplitz_apply (n : ℕ) (a b : R) (i j : Fin n) :
    tridiagonalToeplitz n a b i j =
      if i = j then a else if i.val + 1 = j.val ∨ j.val + 1 = i.val then b else 0 := by
  rw [tridiagonalToeplitz_def, jacobiMatrix_apply]
  split_ifs <;> grind [Fin.ext_iff]

/-- The diagonal entries of `tridiagonalToeplitz n a b` are `a`. -/
@[simp]
theorem tridiagonalToeplitz_apply_self (n : ℕ) (a b : R) (i : Fin n) :
    tridiagonalToeplitz n a b i i = a :=
  jacobiMatrix_apply_self _ _ _ i

/-- The superdiagonal entries of `tridiagonalToeplitz n a b` are `b`. -/
theorem tridiagonalToeplitz_apply_superdiag {n : ℕ} (a b : R) {i j : Fin n}
    (h : (j : ℕ) = i + 1) : tridiagonalToeplitz n a b i j = b :=
  jacobiMatrix_apply_superdiag _ _ _ h

/-- The subdiagonal entries of `tridiagonalToeplitz n a b` are `b`. -/
theorem tridiagonalToeplitz_apply_subdiag {n : ℕ} (a b : R) {i j : Fin n}
    (h : (i : ℕ) = j + 1) : tridiagonalToeplitz n a b i j = b :=
  jacobiMatrix_apply_subdiag _ _ _ h

/-- The entries of `tridiagonalToeplitz n a b` off the three central diagonals vanish. -/
theorem tridiagonalToeplitz_apply_eq_zero {n : ℕ} (a b : R) {i j : Fin n}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : tridiagonalToeplitz n a b i j = 0 :=
  jacobiMatrix_apply_eq_zero _ _ _ h

/-- Tridiagonal Toeplitz matrices add entrywise in their coefficients. -/
theorem tridiagonalToeplitz_add (n : ℕ) (a b a' b' : R) :
    tridiagonalToeplitz n a b + tridiagonalToeplitz n a' b' =
      tridiagonalToeplitz n (a + a') (b + b') := by
  simp only [tridiagonalToeplitz_def, jacobiMatrix_add]
  rfl

/-- Tridiagonal Toeplitz matrices subtract entrywise in their coefficients. -/
theorem tridiagonalToeplitz_sub (n : ℕ) (a b a' b' : R) :
    tridiagonalToeplitz n a b - tridiagonalToeplitz n a' b' =
      tridiagonalToeplitz n (a - a') (b - b') := by
  simp only [tridiagonalToeplitz_def, jacobiMatrix_sub]
  rfl

/-- A scalar multiple of a tridiagonal Toeplitz matrix is tridiagonal Toeplitz. -/
theorem smul_tridiagonalToeplitz (n : ℕ) (c a b : R) :
    c • tridiagonalToeplitz n a b = tridiagonalToeplitz n (c * a) (c * b) := by
  simp only [tridiagonalToeplitz_def, smul_jacobiMatrix]
  rfl

/-- The tridiagonal Toeplitz matrix with coefficients `1` and `0` is the identity. -/
@[simp]
theorem tridiagonalToeplitz_one_zero (n : ℕ) : tridiagonalToeplitz n (1 : R) 0 = 1 := by
  ext i j
  rw [tridiagonalToeplitz_apply, Matrix.one_apply]
  split_ifs <;> rfl

/-- The tridiagonal Toeplitz matrix with coefficients `0` and `0` is zero. -/
@[simp]
theorem tridiagonalToeplitz_zero_zero (n : ℕ) : tridiagonalToeplitz n (0 : R) 0 = 0 := by
  ext i j
  rw [tridiagonalToeplitz_apply, Matrix.zero_apply]
  split_ifs <;> rfl

/-- A map sending `0` to `0`, applied entrywise, sends a tridiagonal Toeplitz matrix to the
tridiagonal Toeplitz matrix of the images of its coefficients. -/
@[simp]
theorem tridiagonalToeplitz_map {S : Type*} [CommRing S] (n : ℕ) (a b : R) {f : R → S}
    (hf : f 0 = 0) : (tridiagonalToeplitz n a b).map f = tridiagonalToeplitz n (f a) (f b) := by
  ext i j
  rw [Matrix.map_apply, tridiagonalToeplitz_apply, tridiagonalToeplitz_apply]
  split_ifs <;> simp [hf]

/-- A tridiagonal Toeplitz matrix is symmetric. -/
theorem isSymm_tridiagonalToeplitz (n : ℕ) (a b : R) : (tridiagonalToeplitz n a b).IsSymm :=
  (isSymm_jacobiMatrix_iff _ _ _).2 fun _ _ _ ↦ rfl

/-- A tridiagonal Toeplitz matrix is a scalar identity plus a scalar path adjacency matrix. -/
theorem tridiagonalToeplitz_eq_smul_one_add_smul_adjMatrix (n : ℕ) (a b : R) :
    tridiagonalToeplitz n a b =
      a • (1 : Matrix (Fin n) (Fin n) R) + b • (SimpleGraph.pathGraph n).adjMatrix R := by
  ext i j
  simp only [tridiagonalToeplitz_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, smul_eq_mul]
  split_ifs <;> simp_all

/-- A tridiagonal Toeplitz matrix acts on the interior values `w 1, …, w n` of a sequence with
`w 0 = 0` and `w (n + 1) = 0` by the three-point stencil `a w_{i+1} + b w_i + b w_{i+2}`. -/
theorem tridiagonalToeplitz_mulVec_of_zero_boundary {n : ℕ} (a b : R) {w : ℕ → R} (h₀ : w 0 = 0)
    (hₙ : w (n + 1) = 0) (i : Fin n) :
    (tridiagonalToeplitz n a b *ᵥ fun k : Fin n ↦ w (k + 1)) i =
      a * w (i + 1) + b * w i + b * w (i + 2) := by
  -- Reduce to the rows of the Jacobi matrix, applied to the shifted sequence `k ↦ w (k + 1)`.
  rw [tridiagonalToeplitz_def]
  obtain ⟨_ | m, hm⟩ := i
  · rw [jacobiMatrix_mulVec_apply_zero (w := fun k ↦ w (k + 1)) _ _ _ hₙ hm, h₀]
    ring
  · rw [jacobiMatrix_mulVec_apply_succ (w := fun k ↦ w (k + 1)) _ _ _ hₙ hm]
    ring

/-- The row sums of a tridiagonal Toeplitz matrix: the diagonal entry `a`, and one entry `b` for
each of the neighbours `i - 1` and `i + 1` that lies in the index range. -/
theorem sum_tridiagonalToeplitz_apply (n : ℕ) (a b : R) (i : Fin n) :
    ∑ j, tridiagonalToeplitz n a b i j =
      a + (if 0 < i.val then b else 0) + if i.val + 1 < n then b else 0 := by
  -- Apply the stencil to the indicator of `1, …, n`.
  have h := tridiagonalToeplitz_mulVec_of_zero_boundary a b
    (w := fun k ↦ if 0 < k ∧ k ≤ n then 1 else 0) (by simp) (by simp) i
  simpa [mulVec, dotProduct, Nat.succ_le_iff, i.isLt.le] using h

end Ring

open scoped Matrix.Norms.L2Operator in
/-- The adjacency matrix of a path has spectral norm at most `2`, a bound for the degrees. -/
theorem l2_opNorm_adjMatrix_pathGraph_le_two (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    ‖(SimpleGraph.pathGraph m).adjMatrix 𝕜‖ ≤ 2 := by
  classical
  refine mod_cast IsHermitian.l2_opNorm_le_of_card_row_support_le (N := 2)
    (SimpleGraph.isHermitian_adjMatrix _ _) (fun i j ↦ ?_) fun i ↦ ?_
  · rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  · simp only [SimpleGraph.adjMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not, ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
    rw [SimpleGraph.degree_pathGraph]
    split_ifs <;> norm_num

open scoped InnerProductSpace Matrix.Norms.L2Operator in
/-- The second-difference matrix `T = tridiag(1, -2, 1)` satisfies `‖T x‖² ≤ -4 ⟪T x, x⟫`. Since
`T` is symmetric, this says that its eigenvalues lie in `[-4, 0]`. -/
theorem norm_sq_tridiagonalToeplitz_neg_two_one_le (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖toEuclideanCLM (𝕜 := ℝ) (tridiagonalToeplitz m (-2) 1) x‖ ^ 2 ≤
      -4 * ⟪toEuclideanCLM (𝕜 := ℝ) (tridiagonalToeplitz m (-2) 1) x, x⟫_ℝ := by
  set J : Matrix (Fin m) (Fin m) ℝ := (SimpleGraph.pathGraph m).adjMatrix ℝ with hJ
  have hJx : ‖toEuclideanCLM (𝕜 := ℝ) J x‖ ≤ 2 * ‖x‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [l2_opNorm_toEuclideanCLM]
    gcongr
    exact l2_opNorm_adjMatrix_pathGraph_le_two ℝ m
  have hT : toEuclideanCLM (𝕜 := ℝ) (tridiagonalToeplitz m (-2) 1) x =
      toEuclideanCLM (𝕜 := ℝ) J x - (2 : ℝ) • x := by
    rw [tridiagonalToeplitz_eq_smul_one_add_smul_adjMatrix, ← hJ]
    simp only [map_add, map_smul, map_one, one_smul, _root_.add_apply, _root_.smul_apply,
      one_apply_eq_self]
    module
  simp only [hT, norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hJx 2]

/-- The discrete sine vector of frequency `j + 1` on `n` interior points:
`ℓ ↦ sin (π (j + 1) (ℓ + 1) / (n + 1))`. -/
def sineVector (n : ℕ) (j : Fin n) : Fin n → ℝ :=
  fun l ↦ sin (π * ((j : ℝ) + 1) * ((l : ℝ) + 1) / (n + 1))

/-- The entries of `sineVector n j`. -/
theorem sineVector_apply (n : ℕ) (j l : Fin n) :
    sineVector n j l = sin (π * ((j : ℝ) + 1) * ((l : ℝ) + 1) / (n + 1)) :=
  (rfl)

/-- The discrete sine vector is the path sine vector with frequency index shifted by one. -/
theorem sineVector_eq_pathSinVec (n : ℕ) (j : Fin n) :
    sineVector n j = pathSinVec n (j + 1) := by
  funext l
  rw [sineVector_apply, pathSinVec_apply]
  congr 1
  push_cast
  ring

/-- The frequency `π (j + 1) / (n + 1)` of the sine vector `sineVector n j` lies strictly between
`0` and `π`. -/
theorem pi_mul_succ_div_succ_mem_Ioo {n : ℕ} (j : Fin n) :
    π * ((j : ℝ) + 1) / (n + 1) ∈ Set.Ioo 0 π := by
  have hj : (j : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).2 ?_⟩
  nlinarith [pi_pos]

/-- The sine vectors are nonzero: their first entry is `sin (π (j + 1) / (n + 1)) > 0`. -/
theorem sineVector_ne_zero (n : ℕ) (j : Fin n) : sineVector n j ≠ 0 := by
  rw [sineVector_eq_pathSinVec]
  exact pathSinVec_ne_zero (by omega) j.isLt

/-- The sine vectors are nonzero eigenvectors of every symmetric tridiagonal Toeplitz matrix:
the eigenvalue of `tridiagonalToeplitz n a b` at `sineVector n j` is
`a + 2 b cos (π (j + 1) / (n + 1))`. -/
theorem tridiagonalToeplitz_mulVec_sineVector (n : ℕ) (a b : ℝ) (j : Fin n) :
    sineVector n j ≠ 0 ∧
      tridiagonalToeplitz n a b *ᵥ sineVector n j =
        (a + 2 * b * cos (π * ((j : ℝ) + 1) / (n + 1))) • sineVector n j := by
  refine ⟨sineVector_ne_zero n j, ?_⟩
  rw [tridiagonalToeplitz_eq_smul_one_add_smul_adjMatrix, sineVector_eq_pathSinVec,
    add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    SimpleGraph.adjMatrix_pathGraph_mulVec_pathSinVec, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- The sine vector `sineVector n j` is an eigenvector of the discrete Dirichlet Laplacian
`tridiag(-1, 2, -1)` of order `n`, with the eigenvalue `2 - 2 cos (π (j + 1) / (n + 1))` in the
half-angle form `4 sin² (π (j + 1) / (2 (n + 1)))`. -/
theorem tridiagonalToeplitz_two_neg_one_mulVec_sineVector (n : ℕ) (j : Fin n) :
    tridiagonalToeplitz n 2 (-1) *ᵥ sineVector n j =
      (4 * sin (π * ((j : ℝ) + 1) / (2 * (n + 1))) ^ 2) • sineVector n j := by
  have h : π * ((j : ℝ) + 1) / (n + 1) = 2 * (π * ((j : ℝ) + 1) / (2 * (n + 1))) := by
    field_simp
  rw [(tridiagonalToeplitz_mulVec_sineVector n 2 (-1) j).2, h, cos_two_mul', cos_sq']
  congr 1
  ring

/-- Sine vectors of different frequencies are orthogonal. -/
theorem sineVector_dotProduct_of_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    sineVector n j ⬝ᵥ sineVector n k = 0 := by
  -- Eigenvectors of the symmetric matrix `tridiag(1, 0, 1)` for distinct eigenvalues.
  set c : Fin n → ℝ := fun j ↦ cos (π * ((j : ℝ) + 1) / (n + 1))
  have hT (j : Fin n) :
      tridiagonalToeplitz n 0 1 *ᵥ sineVector n j = (2 * c j) • sineVector n j := by
    simpa using (tridiagonalToeplitz_mulVec_sineVector n 0 1 j).2
  have hc : c k ≠ c j := by
    intro h
    have hk := pi_mul_succ_div_succ_mem_Ioo k
    have hj := pi_mul_succ_div_succ_mem_Ioo j
    have h' := injOn_cos (Set.Ioo_subset_Icc_self hk) (Set.Ioo_subset_Icc_self hj) h
    field_simp at h'
    have hkj : (k : ℝ) = j := by nlinarith [pi_pos]
    exact hjk (Fin.ext (by exact_mod_cast hkj.symm))
  apply (isSymm_tridiagonalToeplitz n (0 : ℝ) 1).dotProduct_eq_zero_of_mem_eigenspace
    (μ := 2 * c j) (ν := 2 * c k) (by intro h; exact hc (by linarith))
  · exact Module.End.mem_eigenspace_iff.2 (by simpa [Matrix.toLin'_apply'] using hT j)
  · exact Module.End.mem_eigenspace_iff.2 (by simpa [Matrix.toLin'_apply'] using hT k)

/-- The squared Euclidean norm of every sine vector is `(n + 1) / 2`. -/
theorem sineVector_dotProduct_self (n : ℕ) (j : Fin n) :
    sineVector n j ⬝ᵥ sineVector n j = ((n : ℝ) + 1) / 2 := by
  set θ := π * ((j : ℝ) + 1) / (n + 1) with hθ
  have hθ' := pi_mul_succ_div_succ_mem_Ioo j
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2).ne'
  have hN : sin ((n + 1) * θ) = 0 := by
    rw [mul_comm, hθ, div_mul_cancel₀ _ (by positivity), mul_comm]
    simpa using sin_nat_mul_pi (j + 1)
  -- The sum of `cos (2 θ (i + 1))` over `i < n` is `-1`.
  have hsum : ∑ i ∈ range n, cos (2 * θ * i + 2 * θ) = -1 := by
    have h := sin_mul_sum_cos n (2 * θ) (2 * θ)
    rw [show 2 * θ / 2 = θ by ring, show (n : ℝ) * (2 * θ) / 2 = (n + 1) * θ - θ by ring,
      show ((n : ℝ) - 1) * (2 * θ) / 2 + 2 * θ = (n + 1) * θ by ring, sin_sub, hN] at h
    have hc : cos ((n + 1) * θ) ^ 2 = 1 := by rw [cos_sq', hN]; ring
    apply mul_left_cancel₀ hs
    linear_combination h - sin θ * hc
  have hterm (l : Fin n) : sineVector n j l * sineVector n j l =
      1 / 2 - cos (2 * θ * (l : ℕ) + 2 * θ) / 2 := by
    rw [← sq, sineVector_apply, sin_sq_eq_half_sub, hθ]
    congr 3
    ring
  simp only [dotProduct, hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / 2 - cos (2 * θ * i + 2 * θ) / 2)]
  simp [sum_sub_distrib, ← Finset.sum_div, hsum]
  ring

/-- The sine vectors are pairwise orthogonal, with squared Euclidean norm `(n + 1) / 2`. -/
theorem sineVector_dotProduct (n : ℕ) (j k : Fin n) :
    sineVector n j ⬝ᵥ sineVector n k = if j = k then ((n : ℝ) + 1) / 2 else 0 := by
  split_ifs with h
  · rw [h, sineVector_dotProduct_self]
  · exact sineVector_dotProduct_of_ne h

end TauCeti
