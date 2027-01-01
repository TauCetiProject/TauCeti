/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.LinearAlgebra.Lagrange.Secular
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.Analysis.Matrix.Eigenvalues.Nodal
import TauCeti.Analysis.Matrix.Eigenvalues.PrincipalSubmatrix
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Determinant.SparseRowCol
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Corner
import TauCeti.MeasureTheory.Polynomial.Lagrange

/-!
# Real symmetric tridiagonal matrices: eigenvalues and spectral weights

A sequence `p = ((a₀, b₀), …, (aₙ, bₙ))` of real pairs gives the symmetric tridiagonal matrix with
diagonal `a₀, …, aₙ` and off-diagonal `b₀, …, bₙ₋₁`. This file relates its ordered eigenvalues and
the squares `wⱼ` of the first coordinates of its unit eigenvectors, the *spectral weights*, to those
of the matrix with the first row and column deleted, whose entries are the tail of `p`.

Let `y₀ ≥ ⋯ ≥ yₙ` be the eigenvalues, let `x₀ ≥ ⋯ ≥ xₙ₋₁` be those of the deleted matrix and let
`w'` be the weights of the deleted matrix. Then
* `a₀ = ∑ⱼ yⱼ - ∑ᵢ xᵢ`;
* `wⱼ = ∏ᵢ (yⱼ - xᵢ) / ∏_{k ≠ j} (yⱼ - yₖ)` if the eigenvalue `yⱼ` is simple;
* `b₀² w'ᵢ = -∏ⱼ (xᵢ - yⱼ) / ∏_{k ≠ i} (xᵢ - xₖ)` if the eigenvalue `xᵢ` is simple.

If no off-diagonal entry vanishes, then all eigenvalues of both matrices are simple and the `xᵢ`
strictly interlace the `yⱼ`.

These identities turn the passage from size `n` to size `n + 1` into an explicit change of variables
between `(x, y)` and `(x, a₀, b₀² w')`, which is how
`TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Tridiagonal.Law` finds the joint law of
the eigenvalues and the weights of the Dumitriu–Edelman matrices.

There is a second recursion on the size, by Gaussian elimination. One step on the matrix `T` with
first entries `(a, b)`, `a ≠ 0`, leaves the tridiagonal matrix of the tail of `p` with `b² / a`
subtracted from its corner entry. So the operation `T ↦ T + c e₀ e₀ᵀ`, written
`TauCeti.tridiagonalCornerShift` on the parameters, is part of this recursion, which decides whether
`T` is positive definite and finds its determinant.

## Main definitions

* `TauCeti.tridiagonalModel`: the symmetric tridiagonal matrix of a sequence of pairs.
* `TauCeti.tridiagonalWeight`: its spectral weights at the first basis vector.
* `TauCeti.tridiagonalCornerShift`: the parameters of the tridiagonal matrix `T + c e₀ e₀ᵀ`.

## Main results

* `TauCeti.strictAnti_orderedEigenvalues_tridiagonalModel`,
  `TauCeti.strictInterlacing_orderedEigenvalues_tridiagonalModel`: simplicity of the spectrum and
  strict interlacing.
* `TauCeti.tridiagonalWeight_eq`, `TauCeti.fst_zero_eq_sum_orderedEigenvalues_sub`,
  `TauCeti.snd_zero_sq_mul_tridiagonalWeight`: the three identities above.
* `TauCeti.secularCoeff_orderedEigenvalues_tridiagonalModel`: the first and the third of them in
  terms of `Lagrange.secularCoeff`.
* `TauCeti.trace_tridiagonalModel`, `TauCeti.sum_orderedEigenvalues_tridiagonalModel`,
  `TauCeti.sum_orderedEigenvalues_tridiagonalModel_sq`: the trace and the sums of the eigenvalues
  and of their squares in terms of the entries.
* `TauCeti.measurable_orderedEigenvalues_tridiagonalModel`,
  `TauCeti.aemeasurable_tridiagonalWeight_of_ae_injective`: the ordered eigenvalues are measurable
  functions of the entries, and the weights are almost everywhere measurable for every measure under
  which the spectrum is almost everywhere simple.
* `TauCeti.posDef_tridiagonalModel_cons_iff`, `TauCeti.det_tridiagonalModel_cons`: positive
  definiteness and determinant by elimination of the first column.

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.5.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory Polynomial selfAdjoint

namespace TauCeti

variable {n : ℕ}

/-- The real symmetric tridiagonal matrix with the diagonal `(p 0).1, …, (p (n - 1)).1` and the
off-diagonal entries `(p 0).2, …, (p (n - 2)).2`, where `(p k).2` is the entry at `(k, k + 1)` and
`(k + 1, k)`. The last off-diagonal parameter `(p (n - 1)).2` is not used; it makes the parameters
of the matrix without its first row and column the tail of `p`. -/
def tridiagonalModel (p : Fin n → ℝ × ℝ) : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨jacobiMatrix (Function.extend Fin.val (fun i ↦ (p i).2) 0)
      (Function.extend Fin.val (fun i ↦ (p i).1) 0)
      (fun k ↦ Function.extend Fin.val (fun i ↦ (p i).2) 0 (k - 1)) n,
    isHermitian_iff_isSymm.2 ((isSymm_jacobiMatrix_iff _ _ _).2 fun _ _ _ ↦ rfl)⟩

/-- The matrix `TauCeti.tridiagonalModel` as a Jacobi matrix, with the parameters
extended by zero to all natural numbers. -/
theorem coe_tridiagonalModel (p : Fin n → ℝ × ℝ) :
    (tridiagonalModel p : Matrix (Fin n) (Fin n) ℝ) =
      jacobiMatrix (Function.extend Fin.val (fun i ↦ (p i).2) 0)
        (Function.extend Fin.val (fun i ↦ (p i).1) 0)
        (fun k ↦ Function.extend Fin.val (fun i ↦ (p i).2) 0 (k - 1)) n :=
  (rfl)

/-- The entries of `TauCeti.tridiagonalModel`. -/
theorem tridiagonalModel_apply (p : Fin n → ℝ × ℝ) (i j : Fin n) :
    (tridiagonalModel p : Matrix (Fin n) (Fin n) ℝ) i j =
      if i = j then (p i).1 else if (j : ℕ) = i + 1 then (p i).2
        else if (i : ℕ) = j + 1 then (p j).2 else 0 := by
  rw [coe_tridiagonalModel, jacobiMatrix_apply, Fin.val_injective.extend_apply,
    Fin.val_injective.extend_apply]
  simp only [Fin.ext_iff, eq_comm (a := (i : ℕ)) (b := j)]
  split_ifs with h₁ h₂ h₃
  · rfl
  · rfl
  · rw [show (i : ℕ) - 1 = j by omega, Fin.val_injective.extend_apply]
  · rfl

/-- With zero off-diagonal entries, the tridiagonal matrix is the diagonal matrix. -/
@[simp]
theorem tridiagonalModel_prodMk_zero (a : Fin n → ℝ) :
    tridiagonalModel (fun i ↦ (a i, 0)) = selfAdjointDiagonal (𝕜 := ℝ) a := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  simp [tridiagonalModel_apply, diagonal_apply]

/-- The trace is the sum of the diagonal entries. -/
@[simp]
theorem trace_tridiagonalModel (p : Fin n → ℝ × ℝ) :
    (tridiagonalModel p : Matrix (Fin n) (Fin n) ℝ).trace = ∑ i, (p i).1 := by
  simp [Matrix.trace, tridiagonalModel_apply]

/-- Deleting the first row and column gives the tridiagonal matrix of the tail of the
parameters. -/
@[simp]
theorem tridiagonalModel_submatrix_succ (p : Fin (n + 1) → ℝ × ℝ) :
    (tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix Fin.succ Fin.succ =
      tridiagonalModel fun i ↦ p i.succ := by
  ext i j
  simp [tridiagonalModel_apply]

/-- Expansion of the characteristic polynomial along the first row. -/
theorem charpoly_tridiagonalModel_add_two (p : Fin (n + 2) → ℝ × ℝ) :
    (tridiagonalModel p : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).charpoly =
      (X - C (p 0).1) *
          (tridiagonalModel fun i ↦ p i.succ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).charpoly -
        C ((p 0).2 ^ 2) *
          (tridiagonalModel fun i ↦ p i.succ.succ : Matrix (Fin n) (Fin n) ℝ).charpoly := by
  rw [charpoly, det_succ_succ_eq_sub_of_sparse_row_col _
    (fun i ↦ by simp [tridiagonalModel_apply, Fin.ext_iff])
    (fun i ↦ by simp [tridiagonalModel_apply, Fin.ext_iff]), ← submatrix_submatrix]
  -- Both minors are characteristic polynomials of tridiagonal matrices.
  simp only [← charmatrix_submatrix _ (Fin.succ_injective _), tridiagonalModel_submatrix_succ]
  rw [← charpoly, ← charpoly]
  simp [tridiagonalModel_apply, sq]

/-- The **spectral weights** of a tridiagonal matrix at the first basis vector:
`tridiagonalWeight p j` is the square of the first coordinate of the unit eigenvector for the `j`-th
largest eigenvalue, in Mathlib's eigenbasis. At a simple eigenvalue it does not depend on the choice
of the eigenbasis (`TauCeti.tridiagonalWeight_eq`). If no off-diagonal entry vanishes, then all
eigenvalues are simple. -/
def tridiagonalWeight (p : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) : ℝ :=
  ((isHermitian_coe (tridiagonalModel p)).eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin _) (Fin.cast (Fintype.card_fin _).symm j)) 0) ^ 2

/-- Defining formula for `TauCeti.tridiagonalWeight`. -/
theorem tridiagonalWeight_def (p : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) :
    tridiagonalWeight p j = ((isHermitian_coe (tridiagonalModel p)).eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin _) (Fin.cast (Fintype.card_fin _).symm j)) 0) ^ 2 :=
  (rfl)

/-- The spectral weights are nonnegative. -/
theorem tridiagonalWeight_nonneg (p : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) :
    0 ≤ tridiagonalWeight p j :=
  sq_nonneg _

/-- The eigenvalues of a tridiagonal matrix without vanishing off-diagonal entries are simple. -/
theorem strictAnti_orderedEigenvalues_tridiagonalModel {p : Fin (n + 1) → ℝ × ℝ}
    (hp : ∀ i : Fin n, (p i.castSucc).2 ≠ 0) :
    StrictAnti (orderedEigenvalues (tridiagonalModel p)) := by
  have hA : IsHermitian (tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    isHermitian_coe _
  have hJ := hA
  rw [coe_tridiagonalModel] at hJ
  have hanti := hJ.eigenvalues₀_strictAnti_of_jacobiMatrix fun i hi ↦ by
    have := hp ⟨i, hi⟩
    rwa [← Fin.val_injective.extend_apply (fun i ↦ (p i).2) 0] at this
  rw [← IsHermitian.eigenvalues₀_congr (coe_tridiagonalModel p) hA hJ] at hanti
  exact hanti.comp_strictMono (Fin.castOrderIso (Fintype.card_fin (n + 1)).symm).strictMono

/-- `selfAdjoint.charpoly_eq_nodal_orderedEigenvalues` for the real matrix `tridiagonalModel p`,
without coercions of the eigenvalues. -/
private theorem charpoly_tridiagonalModel_eq_nodal (p : Fin n → ℝ × ℝ) :
    (tridiagonalModel p : Matrix (Fin n) (Fin n) ℝ).charpoly =
      Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel p)) := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    charpoly_eq_nodal_orderedEigenvalues (tridiagonalModel p)

/-- The characteristic polynomial of the matrix without its first row and column, in the indexing of
the eigenvector–eigenvalue identity. -/
private theorem charpoly_tridiagonalModel_submatrix_ne_zero (p : Fin (n + 1) → ℝ × ℝ) :
    ((tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix
      (Subtype.val : {i : Fin (n + 1) // i ≠ 0} → Fin (n + 1)) Subtype.val).charpoly =
        Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ)) := by
  rw [← charpoly_tridiagonalModel_eq_nodal, ← tridiagonalModel_submatrix_succ,
    ← charpoly_reindex (finSuccAboveEquiv 0).symm, reindex_apply, Equiv.symm_symm,
    submatrix_submatrix]
  simp only [Function.comp_def, finSuccAboveEquiv_apply, Fin.succAbove_zero]

/-- The eigenvector–eigenvalue identity for the spectral weights, valid also at repeated
eigenvalues. -/
theorem tridiagonalWeight_mul_eval_derivative_nodal (p : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) :
    tridiagonalWeight p j *
        (derivative (Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel p)))).eval
          (orderedEigenvalues (tridiagonalModel p) j) =
      (Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ))).eval
        (orderedEigenvalues (tridiagonalModel p) j) := by
  have hA : IsHermitian (tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    isHermitian_coe _
  have h := hA.norm_sq_eigenvectorBasis_mul_eval_derivative_charpoly
    (Fintype.equivOfCardEq (Fintype.card_fin _) (Fin.cast (Fintype.card_fin _).symm j)) 0
  rw [charpoly_tridiagonalModel_submatrix_ne_zero, hA.eigenvalues_apply_equivOfCardEq,
    charpoly_tridiagonalModel_eq_nodal] at h
  simpa [tridiagonalWeight, orderedEigenvalues] using h

/-- If no off-diagonal entry vanishes, then no eigenvector has a vanishing first coordinate. -/
theorem tridiagonalWeight_pos {p : Fin (n + 1) → ℝ × ℝ}
    (hp : ∀ i : Fin n, (p i.castSucc).2 ≠ 0) (j : Fin (n + 1)) : 0 < tridiagonalWeight p j := by
  have hA : IsHermitian (tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    isHermitian_coe _
  set k := Fintype.equivOfCardEq (Fintype.card_fin _) (Fin.cast (Fintype.card_fin (n + 1)).symm j)
  have hJ := hA.mulVec_eigenvectorBasis k
  conv_lhs at hJ => enter [1]; rw [coe_tridiagonalModel]
  refine sq_pos_of_ne_zero fun h₀ ↦ hA.eigenvectorBasis.orthonormal.ne_zero k ?_
  refine WithLp.ofLp_injective 2 (eq_zero_of_jacobiMatrix_mulVec_eq_smul _ _ _
    (fun i hi x hx ↦ (mul_eq_zero.1 hx).resolve_right ?_) hJ h₀)
  rw [← Fin.val_mk (n := n + 1) (by omega : i < n + 1), Fin.val_injective.extend_apply]
  exact hp ⟨i, hi⟩

/-- **The spectral weights in terms of the eigenvalues.** At a simple eigenvalue `yⱼ` of the matrix
the weight is the Lagrange weight `∏ᵢ (yⱼ - xᵢ) / ∏_{k ≠ j} (yⱼ - yₖ)` of the eigenvalues `x` of the
matrix without its first row and column at the eigenvalues `y` of the matrix. -/
theorem tridiagonalWeight_eq {p : Fin (n + 1) → ℝ × ℝ} {j : Fin (n + 1)}
    (hj : ∀ k ≠ j, orderedEigenvalues (tridiagonalModel p) k ≠
      orderedEigenvalues (tridiagonalModel p) j) :
    tridiagonalWeight p j =
      Lagrange.nodalWeight univ (orderedEigenvalues (tridiagonalModel p)) j *
        (Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ))).eval
          (orderedEigenvalues (tridiagonalModel p) j) := by
  rw [← tridiagonalWeight_mul_eval_derivative_nodal,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ j), mul_comm, mul_assoc,
    mul_inv_cancel₀, mul_one]
  exact Lagrange.eval_derivative_nodal_ne_zero (mem_univ j) fun k _ hk ↦ (hj k hk).symm

/-- If no off-diagonal entry vanishes, then the eigenvalues of the matrix without its first row and
column strictly interlace those of the matrix. -/
theorem strictInterlacing_orderedEigenvalues_tridiagonalModel {p : Fin (n + 1) → ℝ × ℝ}
    (hp : ∀ i : Fin n, (p i.castSucc).2 ≠ 0) (i : Fin n) :
    orderedEigenvalues (tridiagonalModel p) i.succ <
        orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i ∧
      orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i <
        orderedEigenvalues (tridiagonalModel p) i.castSucc := by
  have hA : IsHermitian (tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    isHermitian_coe _
  -- No eigenvalue is shared, since the weights are positive.
  have hne (j : Fin (n + 1)) : orderedEigenvalues (tridiagonalModel p) j ≠
      orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i := fun h ↦ by
    have hw := (tridiagonalWeight_pos hp j).ne'
    rw [tridiagonalWeight_eq fun k hk ↦
      (strictAnti_orderedEigenvalues_tridiagonalModel hp).injective.ne hk, h,
      Lagrange.eval_nodal_at_node (mem_univ i), mul_zero] at hw
    exact hw rfl
  obtain ⟨-, h₁, h₂⟩ := interlaces_iff.1 (hA.interlaces_eigenvalues₀_submatrix (Fin.succEmb n))
  have hsub : (hA.submatrix (Fin.succEmb n)).eigenvalues₀ =
      (isHermitian_coe (tridiagonalModel fun i ↦ p i.succ)).eigenvalues₀ :=
    IsHermitian.eigenvalues₀_congr (tridiagonalModel_submatrix_succ p) _ _
  simp only [hsub] at h₁ h₂
  refine ⟨lt_of_le_of_ne ?_ (hne _), lt_of_le_of_ne ?_ (hne _).symm⟩
  · exact h₂ (Fin.cast (Fintype.card_fin n).symm i) (Fin.cast (Fintype.card_fin _).symm i.succ)
      (by simp)
  · exact h₁ (Fin.cast (Fintype.card_fin n).symm i) (Fin.cast (Fintype.card_fin _).symm i.castSucc)
      (by simp)

/-- The eigenvalues sum to the trace, the sum of the diagonal entries. -/
theorem sum_orderedEigenvalues_tridiagonalModel (p : Fin n → ℝ × ℝ) :
    ∑ i, orderedEigenvalues (tridiagonalModel p) i = ∑ i, (p i).1 := by
  rw [sum_orderedEigenvalues, trace_tridiagonalModel, RCLike.re_to_real]

open scoped SelfAdjointMatrix in
/-- The squares of the eigenvalues sum to the trace of the square of the matrix, in which every
off-diagonal entry counts twice. -/
theorem sum_orderedEigenvalues_tridiagonalModel_sq (p : Fin (n + 1) → ℝ × ℝ) :
    ∑ i, orderedEigenvalues (tridiagonalModel p) i ^ 2 =
      ∑ i, (p i).1 ^ 2 + 2 * ∑ i : Fin n, (p i.castSucc).2 ^ 2 := by
  rw [sum_orderedEigenvalues_sq, norm_sq_eq_rclike_re_trace_sq]
  simp only [RCLike.re_to_real]
  induction n with
  | zero => simp [Matrix.trace, tridiagonalModel_apply, sq, Matrix.mul_apply]
  | succ n ih =>
    have hsub (i j : Fin (n + 1)) :
        (tridiagonalModel p : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i.succ j.succ =
          (tridiagonalModel fun i ↦ p i.succ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j :=
      congrFun (congrFun (tridiagonalModel_submatrix_succ p) i) j
    have h := ih fun i ↦ p i.succ
    simp only [Matrix.trace, Matrix.diag_apply, sq (_ : Matrix _ _ ℝ), Matrix.mul_apply] at h ⊢
    -- Split off the first row and column.
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := n + 1), hsub, sum_add_distrib, h]
    simp [tridiagonalModel_apply, Fin.sum_univ_succ]
    ring

/-- The first diagonal entry is the difference of the traces, that is, of the sums of the
eigenvalues. -/
theorem fst_zero_eq_sum_orderedEigenvalues_sub (p : Fin (n + 1) → ℝ × ℝ) :
    (p 0).1 = ∑ j, orderedEigenvalues (tridiagonalModel p) j -
      ∑ i, orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i := by
  rw [sum_orderedEigenvalues_tridiagonalModel, sum_orderedEigenvalues_tridiagonalModel,
    Fin.sum_univ_succ, add_sub_cancel_right]

/-- The square of the first off-diagonal entry times a spectral weight of the matrix without its
first row and column, at a simple eigenvalue of that smaller matrix, in terms of the eigenvalues of
both matrices. If the off-diagonal entries of the smaller matrix do not vanish, then all its
eigenvalues are simple; the first off-diagonal entry of the full matrix may vanish. -/
theorem snd_zero_sq_mul_tridiagonalWeight {p : Fin (n + 2) → ℝ × ℝ} {i : Fin (n + 1)}
    (hi : ∀ k ≠ i, orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) k ≠
      orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i) :
    (p 0).2 ^ 2 * tridiagonalWeight (fun i ↦ p i.succ) i =
      -(Lagrange.nodalWeight univ (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ)) i *
        (Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel p))).eval
          (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i)) := by
  rw [tridiagonalWeight_eq hi]
  have h := congrArg (eval (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i))
    (charpoly_tridiagonalModel_add_two p)
  simp only [charpoly_tridiagonalModel_eq_nodal, eval_sub, eval_mul, eval_C,
    Lagrange.eval_nodal_at_node (mem_univ i), mul_zero, zero_sub] at h
  rw [h]
  ring

/-- **The first row in terms of the eigenvalues.** If the matrix without its first row and column
has simple spectrum, then the secular coefficients of the eigenvalues of the matrix, relative to
those of the smaller matrix, are the first diagonal entry and the products of the squared first
off-diagonal entry with the spectral weights of the smaller matrix. -/
theorem secularCoeff_orderedEigenvalues_tridiagonalModel {p : Fin (n + 2) → ℝ × ℝ}
    (hp : Function.Injective (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ))) :
    Lagrange.secularCoeff (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ))
        (orderedEigenvalues (tridiagonalModel p)) =
      Fin.cons (p 0).1 fun i ↦ (p 0).2 ^ 2 * tridiagonalWeight (fun i ↦ p i.succ) i := by
  refine funext (Fin.cases ?_ fun i ↦ ?_)
  · rw [Lagrange.secularCoeff_zero, Fin.cons_zero, ← fst_zero_eq_sum_orderedEigenvalues_sub]
  · rw [Lagrange.secularCoeff_succ, Fin.cons_succ,
      snd_zero_sq_mul_tridiagonalWeight fun k hk ↦ hp.ne hk]

/-- The spectral weights sum to `1`. -/
@[simp]
theorem sum_tridiagonalWeight (p : Fin (n + 1) → ℝ × ℝ) : ∑ j, tridiagonalWeight p j = 1 := by
  have hA : IsHermitian (tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    isHermitian_coe _
  have h := hA.eigenvectorBasis.sum_sq_norm_inner_right (EuclideanSpace.single 0 1)
  simp only [EuclideanSpace.inner_single_right, PiLp.norm_single, norm_one, one_pow,
    one_mul, conj_trivial, Real.norm_eq_abs, sq_abs] at h
  rw [← h]
  exact Fintype.sum_equiv ((finCongr (Fintype.card_fin (n + 1)).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))) _ _ fun j ↦ rfl

/-- The tridiagonal matrix depends continuously on its parameters. -/
@[fun_prop]
theorem continuous_tridiagonalModel : Continuous (tridiagonalModel (n := n)) := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_apply, tridiagonalModel_apply]
  split_ifs <;> fun_prop

/-- The ordered eigenvalues are a measurable function of the entries. -/
theorem measurable_orderedEigenvalues_tridiagonalModel :
    Measurable fun p : Fin n → ℝ × ℝ ↦ orderedEigenvalues (tridiagonalModel p) :=
  (continuous_orderedEigenvalues.comp continuous_tridiagonalModel).measurable

/-- The spectral weights are almost everywhere measurable functions of the entries, for every
measure on the entries under which the eigenvalues are almost everywhere simple. -/
theorem aemeasurable_tridiagonalWeight_of_ae_injective {μ : Measure (Fin (n + 1) → ℝ × ℝ)}
    (h : ∀ᵐ p ∂μ, Function.Injective (orderedEigenvalues (tridiagonalModel p))) :
    AEMeasurable tridiagonalWeight μ := by
  have hx : Measurable fun p : Fin (n + 1) → ℝ × ℝ ↦
      orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) :=
    measurable_orderedEigenvalues_tridiagonalModel.comp (by fun_prop)
  exact ⟨_, (Lagrange.measurable_nodalWeight_mul_eval_nodal univ univ).comp
    (measurable_orderedEigenvalues_tridiagonalModel.prodMk hx),
    h.mono fun p hp ↦ funext fun j ↦ tridiagonalWeight_eq fun k hk ↦ hp.ne hk⟩

/-! ### Shifting the corner entry of a tridiagonal matrix -/

/-- The parameters of the tridiagonal matrix `T + c e₀ e₀ᵀ`, where `T` has the parameters `p`: the
number `c` is added to the first diagonal entry. In size zero there is nothing to change. -/
def tridiagonalCornerShift (c : ℝ) (p : Fin n → ℝ × ℝ) (k : Fin n) : ℝ × ℝ :=
  ((p k).1 + if (k : ℕ) = 0 then c else 0, (p k).2)

/-- Defining formula for `TauCeti.tridiagonalCornerShift`. -/
theorem tridiagonalCornerShift_apply (c : ℝ) (p : Fin n → ℝ × ℝ) (k : Fin n) :
    tridiagonalCornerShift c p k = ((p k).1 + if (k : ℕ) = 0 then c else 0, (p k).2) :=
  (rfl)

/-- Adding zero to the corner entry changes nothing. -/
@[simp]
theorem tridiagonalCornerShift_zero (p : Fin n → ℝ × ℝ) : tridiagonalCornerShift 0 p = p := by
  ext k <;> simp [tridiagonalCornerShift_apply]

/-- Two successive shifts add up. -/
@[simp]
theorem tridiagonalCornerShift_tridiagonalCornerShift (c d : ℝ) (p : Fin n → ℝ × ℝ) :
    tridiagonalCornerShift c (tridiagonalCornerShift d p) = tridiagonalCornerShift (d + c) p := by
  ext k
  · simp only [tridiagonalCornerShift_apply]
    split_ifs <;> ring
  · simp [tridiagonalCornerShift_apply]

/-- The shift changes only the first pair of parameters. -/
@[simp]
theorem tridiagonalCornerShift_cons (c : ℝ) (z : ℝ × ℝ) (p : Fin n → ℝ × ℝ) :
    tridiagonalCornerShift c (Fin.cons z p : Fin (n + 1) → ℝ × ℝ) =
      Fin.cons (z.1 + c, z.2) p := by
  refine funext (Fin.cases ?_ fun k ↦ ?_) <;> simp [tridiagonalCornerShift_apply]

/-- The shifted parameters are a measurable function of the shift and the parameters. -/
@[fun_prop]
theorem measurable_uncurry_tridiagonalCornerShift :
    Measurable fun z : ℝ × (Fin n → ℝ × ℝ) ↦ tridiagonalCornerShift z.1 z.2 := by
  refine .of_eval fun k ↦ ?_
  simp only [tridiagonalCornerShift_apply]
  fun_prop

/-- The entries of the tridiagonal matrix with shifted corner entry. -/
theorem tridiagonalModel_tridiagonalCornerShift_apply (c : ℝ) (p : Fin n → ℝ × ℝ) (i j : Fin n) :
    (tridiagonalModel (tridiagonalCornerShift c p) : Matrix (Fin n) (Fin n) ℝ) i j =
      (tridiagonalModel p : Matrix (Fin n) (Fin n) ℝ) i j +
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0 := by
  simp only [tridiagonalModel_apply, tridiagonalCornerShift_apply]
  grind

/-! ### Elimination of the first column of a tridiagonal matrix -/

/-- The Schur complement of the first diagonal entry `a` of a tridiagonal matrix is the tridiagonal
matrix of the tail of the parameters with `b² / a` subtracted from its corner entry. -/
private theorem schur_tridiagonalModel_cons (a b : ℝ) (p : Fin n → ℝ × ℝ) :
    (of fun i j : Fin n ↦
      (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i.succ j.succ -
        (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i.succ 0 *
          (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 j.succ /
        (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0) =
      tridiagonalModel (tridiagonalCornerShift (-(b ^ 2 / a)) p) := by
  ext i j
  have h := congrFun (congrFun (tridiagonalModel_submatrix_succ
    (Fin.cons (a, b) p : Fin (n + 1) → ℝ × ℝ)) i) j
  simp only [submatrix_apply, Fin.cons_succ] at h
  rw [tridiagonalModel_tridiagonalCornerShift_apply, of_apply, h]
  simp only [tridiagonalModel_apply, Fin.cons_zero, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
    Fin.val_succ, Fin.val_zero, ↓reduceIte]
  grind

/-- **Positive definiteness by elimination.** The tridiagonal matrix with first diagonal and
off-diagonal entries `a` and `b` is positive definite exactly when `a > 0` and the tridiagonal
matrix of the other parameters, with `b² / a` subtracted from its corner entry, is positive
definite. -/
theorem posDef_tridiagonalModel_cons_iff (a b : ℝ) (p : Fin n → ℝ × ℝ) :
    (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef ↔
      0 < a ∧ (tridiagonalModel (tridiagonalCornerShift (-(b ^ 2 / a)) p) :
        Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [(isHermitian_coe _).posDef_iff_pos_and_posDef_sub_div, schur_tridiagonalModel_cons]
  simp [tridiagonalModel_apply]

/-- **The determinant by elimination.** The determinant of the tridiagonal matrix with first
diagonal entry `a ≠ 0` and first off-diagonal entry `b` is `a` times the determinant of the
tridiagonal matrix of the other parameters with `b² / a` subtracted from its corner entry. -/
theorem det_tridiagonalModel_cons {a : ℝ} (ha : a ≠ 0) (b : ℝ) (p : Fin n → ℝ × ℝ) :
    (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det =
      a * (tridiagonalModel (tridiagonalCornerShift (-(b ^ 2 / a)) p) :
        Matrix (Fin n) (Fin n) ℝ).det := by
  have h₀ : (tridiagonalModel (Fin.cons (a, b) p) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 =
    a := by simp [tridiagonalModel_apply]
  rw [det_eq_mul_det_sub_div _ (h₀.symm ▸ ha), schur_tridiagonalModel_cons, h₀]

end TauCeti
