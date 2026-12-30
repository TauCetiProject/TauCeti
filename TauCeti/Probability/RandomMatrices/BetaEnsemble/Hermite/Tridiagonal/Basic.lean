/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Lagrange.Secular
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.Analysis.Matrix.Eigenvalues.PrincipalSubmatrix
import TauCeti.LinearAlgebra.Lagrange

/-!
# Random tridiagonal matrices: eigenvalues and spectral weights

A sequence `p = ((a₀, b₀), …, (aₙ, bₙ))` of real pairs gives the symmetric tridiagonal matrix with
diagonal `a₀, …, aₙ` and off-diagonal `b₀, …, bₙ₋₁`. This file relates its ordered eigenvalues and
the squares `wⱼ` of the first coordinates of its unit eigenvectors, the *spectral weights*, to those
of the matrix with the first row and column deleted, whose entries are the tail of `p`.

If no off-diagonal entry vanishes, then the eigenvalues `y₀ > ⋯ > yₙ` are simple, they strictly
interlace the eigenvalues `x₀ > ⋯ > xₙ₋₁` of the deleted matrix, and
* `wⱼ = ∏ᵢ (yⱼ - xᵢ) / ∏_{k ≠ j} (yⱼ - yₖ)`;
* `a₀ = ∑ⱼ yⱼ - ∑ᵢ xᵢ`;
* `b₀² w'ᵢ = -∏ⱼ (xᵢ - yⱼ) / ∏_{k ≠ i} (xᵢ - xₖ)`, where `w'` are the weights of the deleted matrix.

These identities turn the passage from size `n` to size `n + 1` into an explicit change of variables
between `(x, y)` and `(x, a₀, b₀² w')`, which is how
`TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Tridiagonal.Law` finds the joint law of
the eigenvalues and the weights of the Dumitriu–Edelman matrices.

## Main definitions

* `TauCeti.Probability.tridiagonalModel`: the symmetric tridiagonal matrix of a sequence of pairs.
* `TauCeti.Probability.tridiagonalWeight`: its spectral weights at the first basis vector.

## Main results

* `TauCeti.Probability.strictAnti_orderedEigenvalues_tridiagonalModel`,
  `TauCeti.Probability.strictInterlacing_orderedEigenvalues_tridiagonalModel`: simplicity of the
  spectrum and strict interlacing.
* `TauCeti.Probability.tridiagonalWeight_eq`,
  `TauCeti.Probability.fst_zero_eq_sum_orderedEigenvalues_sub`,
  `TauCeti.Probability.snd_zero_sq_mul_tridiagonalWeight`: the three identities above.
* `TauCeti.Probability.secularCoeff_orderedEigenvalues_tridiagonalModel`: the last two of them in
  terms of `Lagrange.secularCoeff`.

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.5.
-/

public section

noncomputable section

open Finset Matrix Polynomial selfAdjoint

namespace TauCeti.Probability

variable {n : ℕ}

/-- The real symmetric tridiagonal matrix with the diagonal `(p 0).1, …, (p (n - 1)).1` and the
off-diagonal entries `(p 0).2, …, (p (n - 2)).2`, where `(p k).2` is the entry at `(k, k + 1)` and
`(k + 1, k)`. The last off-diagonal parameter `(p (n - 1)).2` is not used; it makes the parameters
of the matrix without its first row and column the tail of `p`. -/
def tridiagonalModel (p : Fin n → ℝ × ℝ) : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨of fun i j ↦ if i = j then (p i).1 else if (j : ℕ) = i + 1 then (p i).2
    else if (i : ℕ) = j + 1 then (p j).2 else 0, by
    refine IsHermitian.ext fun i j ↦ ?_
    simp only [of_apply, star_trivial]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h.ne, h.ne', show ¬ (i : ℕ) = j + 1 by omega, ite_false]
    · rfl
    · simp only [h.ne, h.ne', show ¬ (j : ℕ) = i + 1 by omega, ite_false]⟩

/-- The entries of `TauCeti.Probability.tridiagonalModel`. -/
theorem tridiagonalModel_apply (p : Fin n → ℝ × ℝ) (i j : Fin n) :
    (tridiagonalModel p : Matrix (Fin n) (Fin n) ℝ) i j =
      if i = j then (p i).1 else if (j : ℕ) = i + 1 then (p i).2
        else if (i : ℕ) = j + 1 then (p j).2 else 0 :=
  (rfl)

/-- Extension by zero of a tuple to all natural numbers, the form in which `Matrix.jacobiMatrix`
takes its coefficients. -/
private def ext0 (f : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then f ⟨k, h⟩ else 0

private theorem ext0_coe (f : Fin n → ℝ) (i : Fin n) : ext0 f i = f i := by simp [ext0]

private theorem ext0_succ (f : Fin (n + 1) → ℝ) (k : ℕ) :
    ext0 f (k + 1) = ext0 (fun i ↦ f i.succ) k := by
  simp [ext0]

private theorem coe_tridiagonalModel (p : Fin n → ℝ × ℝ) :
    (tridiagonalModel p : Matrix (Fin n) (Fin n) ℝ) =
      jacobiMatrix (ext0 fun i ↦ (p i).2) (ext0 fun i ↦ (p i).1)
        (fun k ↦ ext0 (fun i ↦ (p i).2) (k - 1)) n := by
  ext i j
  rw [tridiagonalModel_apply, jacobiMatrix_apply, ext0_coe, ext0_coe]
  simp only [Fin.ext_iff, eq_comm (a := (i : ℕ)) (b := j)]
  split_ifs with h₁ h₂ h₃
  · rfl
  · rfl
  · rw [show (i : ℕ) - 1 = j by omega, ext0_coe]
  · rfl

/-- Deleting the first row and column gives the tridiagonal matrix of the tail of the
parameters. -/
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
  have h₀ (f : Fin (n + 2) → ℝ) : ext0 f 0 = f 0 := ext0_coe f 0
  have h₁ : monicThreeTerm (fun k ↦ ext0 (fun i ↦ (p i).1) (k + 1))
      (fun k ↦ ext0 (fun i ↦ (p i).2) (k + 1 - 1) * ext0 (fun i ↦ (p i).2) (k + 1 - 1)) (n + 1) =
      monicThreeTerm (ext0 fun i ↦ (p i.succ).1)
        (fun k ↦ ext0 (fun i ↦ (p i.succ).2) (k - 1) * ext0 (fun i ↦ (p i.succ).2) (k - 1))
          (n + 1) := by
    refine monicThreeTerm_congr (fun k _ ↦ ext0_succ _ k) fun k hk _ ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, ext0_succ]
  have h₂ : monicThreeTerm (fun k ↦ ext0 (fun i ↦ (p i).1) (k + 2))
      (fun k ↦ ext0 (fun i ↦ (p i).2) (k + 2 - 1) * ext0 (fun i ↦ (p i).2) (k + 2 - 1)) n =
      monicThreeTerm (ext0 fun i ↦ (p i.succ.succ).1)
        (fun k ↦ ext0 (fun i ↦ (p i.succ.succ).2) (k - 1) *
          ext0 (fun i ↦ (p i.succ.succ).2) (k - 1)) n := by
    refine monicThreeTerm_congr (fun k _ ↦ by rw [ext0_succ, ext0_succ]) fun k hk _ ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, show k + 1 + 2 - 1 = k + 1 + 1 by omega,
      ext0_succ]
  rw [coe_tridiagonalModel p, coe_tridiagonalModel fun i ↦ p i.succ,
    coe_tridiagonalModel fun i ↦ p i.succ.succ, charpoly_jacobiMatrix, charpoly_jacobiMatrix,
    charpoly_jacobiMatrix, monicThreeTerm_add_two_eq_shift, h₁, h₂]
  simp only [Nat.sub_self, h₀, sq]

/-- The **spectral weights** of a tridiagonal matrix at the first basis vector:
`tridiagonalWeight p j` is the square of the first coordinate of the unit eigenvector for the `j`-th
largest eigenvalue, in Mathlib's eigenbasis. If no off-diagonal entry vanishes, then the eigenvalues
are simple and the weights do not depend on the choice of the eigenbasis
(`TauCeti.Probability.tridiagonalWeight_eq`). -/
def tridiagonalWeight (p : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) : ℝ :=
  ((isHermitian_coe (tridiagonalModel p)).eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin _) (Fin.cast (Fintype.card_fin _).symm j)) 0) ^ 2

/-- The characteristic polynomial of a symmetric matrix as the nodal polynomial of its ordered
eigenvalues. -/
private theorem charpoly_eq_nodal_orderedEigenvalues
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (A : Matrix (Fin n) (Fin n) ℝ).charpoly = Lagrange.nodal univ (orderedEigenvalues A) := by
  rw [(isHermitian_coe A).charpoly_eq_prod_eigenvalues₀, Lagrange.nodal_eq]
  exact (Fintype.prod_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun i ↦ by simp).symm

/-- The index in Mathlib's eigenbasis that is used in `TauCeti.Probability.tridiagonalWeight`
belongs to the `j`-th ordered eigenvalue. -/
private theorem eigenvalues_equiv (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (j : Fin n) : (isHermitian_coe A).eigenvalues
      (Fintype.equivOfCardEq (Fintype.card_fin _) (Fin.cast (Fintype.card_fin _).symm j)) =
        orderedEigenvalues A j := by
  simp [IsHermitian.eigenvalues]

/-- The eigenvalues of a tridiagonal matrix without vanishing off-diagonal entries are simple. -/
theorem strictAnti_orderedEigenvalues_tridiagonalModel {p : Fin (n + 1) → ℝ × ℝ}
    (hp : ∀ i : Fin n, (p i.castSucc).2 ≠ 0) :
    StrictAnti (orderedEigenvalues (tridiagonalModel p)) := by
  have hJ := isHermitian_coe (tridiagonalModel p)
  have h : (jacobiMatrix (ext0 fun i ↦ (p i).2) (ext0 fun i ↦ (p i).1)
      (fun k ↦ ext0 (fun i ↦ (p i).2) (k - 1)) (n + 1)).IsHermitian :=
    coe_tridiagonalModel p ▸ hJ
  have hanti := h.eigenvalues₀_strictAnti_of_jacobiMatrix fun i hi ↦ by
    have := hp ⟨i, hi⟩
    rwa [← ext0_coe (fun i ↦ (p i).2)] at this
  rw [← hJ.eigenvalues₀_congr (coe_tridiagonalModel p) h] at hanti
  exact hanti.comp_strictMono (Fin.castOrderIso (Fintype.card_fin (n + 1)).symm).strictMono

/-- The characteristic polynomial of the matrix without its first row and column, in the indexing of
the eigenvector–eigenvalue identity. -/
private theorem charpoly_tridiagonalModel_submatrix_ne_zero (p : Fin (n + 1) → ℝ × ℝ) :
    ((tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix
      (Subtype.val : {i : Fin (n + 1) // i ≠ 0} → Fin (n + 1)) Subtype.val).charpoly =
        Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ)) := by
  rw [← charpoly_eq_nodal_orderedEigenvalues, ← tridiagonalModel_submatrix_succ,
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
  rw [charpoly_tridiagonalModel_submatrix_ne_zero, eigenvalues_equiv,
    charpoly_eq_nodal_orderedEigenvalues] at h
  simpa [tridiagonalWeight] using h

/-- If no off-diagonal entry vanishes, then no eigenvector has a vanishing first coordinate. -/
theorem tridiagonalWeight_pos {p : Fin (n + 1) → ℝ × ℝ}
    (hp : ∀ i : Fin n, (p i.castSucc).2 ≠ 0) (j : Fin (n + 1)) : 0 < tridiagonalWeight p j := by
  have hA : IsHermitian (tridiagonalModel p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    isHermitian_coe _
  set k := Fintype.equivOfCardEq (Fintype.card_fin _) (Fin.cast (Fintype.card_fin (n + 1)).symm j)
  have hv := (congrArg (· *ᵥ ⇑(hA.eigenvectorBasis k)) (coe_tridiagonalModel p)).symm.trans
    (hA.mulVec_eigenvectorBasis k)
  refine sq_pos_of_ne_zero fun h₀ ↦ hA.eigenvectorBasis.orthonormal.ne_zero k ?_
  refine WithLp.ofLp_injective 2 (eq_zero_of_jacobiMatrix_mulVec_eq_smul _ _ _
    (fun i hi x hx ↦ (mul_eq_zero.1 hx).resolve_right ?_) hv h₀)
  rw [← Fin.val_mk (n := n + 1) (by omega : i < n + 1), ext0_coe]
  exact hp ⟨i, hi⟩

/-- **The spectral weights in terms of the eigenvalues.** If no off-diagonal entry vanishes, then
the weights are the Lagrange weights `∏ᵢ (yⱼ - xᵢ) / ∏_{k ≠ j} (yⱼ - yₖ)` of the eigenvalues `x` of
the matrix without its first row and column at the eigenvalues `y` of the matrix. -/
theorem tridiagonalWeight_eq {p : Fin (n + 1) → ℝ × ℝ}
    (hp : ∀ i : Fin n, (p i.castSucc).2 ≠ 0) (j : Fin (n + 1)) :
    tridiagonalWeight p j =
      Lagrange.nodalWeight univ (orderedEigenvalues (tridiagonalModel p)) j *
        (Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ))).eval
          (orderedEigenvalues (tridiagonalModel p) j) := by
  have hy := (strictAnti_orderedEigenvalues_tridiagonalModel hp).injective
  rw [← tridiagonalWeight_mul_eval_derivative_nodal,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ j), mul_comm, mul_assoc,
    mul_inv_cancel₀, mul_one]
  exact Lagrange.eval_derivative_nodal_ne_zero (mem_univ j) fun _ _ h ↦ hy.ne h.symm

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
    rw [tridiagonalWeight_eq hp, h, Lagrange.eval_nodal_at_node (mem_univ i), mul_zero] at hw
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

/-- The first diagonal entry is the difference of the traces, that is, of the sums of the
eigenvalues. -/
theorem fst_zero_eq_sum_orderedEigenvalues_sub (p : Fin (n + 1) → ℝ × ℝ) :
    (p 0).1 = ∑ j, orderedEigenvalues (tridiagonalModel p) j -
      ∑ i, orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i := by
  have h {m : ℕ} (q : Fin m → ℝ × ℝ) :
      ∑ i, orderedEigenvalues (tridiagonalModel q) i = ∑ i, (q i).1 := by
    refine (Fintype.sum_equiv (finCongr (Fintype.card_fin m).symm) _ _ fun _ ↦ rfl).trans
      ((isHermitian_coe (tridiagonalModel q)).sum_eigenvalues₀_eq_re_trace.trans ?_)
    simp [Matrix.trace, tridiagonalModel_apply]
  rw [h, h, Fin.sum_univ_succ, add_sub_cancel_right]

/-- The square of the first off-diagonal entry times the spectral weights of the matrix without its
first row and column, in terms of the eigenvalues of both matrices. Only the off-diagonal entries of
the smaller matrix need not vanish. -/
theorem snd_zero_sq_mul_tridiagonalWeight {p : Fin (n + 2) → ℝ × ℝ}
    (hp : ∀ i : Fin n, (p i.castSucc.succ).2 ≠ 0) (i : Fin (n + 1)) :
    (p 0).2 ^ 2 * tridiagonalWeight (fun i ↦ p i.succ) i =
      -(Lagrange.nodalWeight univ (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ)) i *
        (Lagrange.nodal univ (orderedEigenvalues (tridiagonalModel p))).eval
          (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i)) := by
  rw [tridiagonalWeight_eq hp]
  have h := congrArg (eval (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) i))
    (charpoly_tridiagonalModel_add_two p)
  simp only [charpoly_eq_nodal_orderedEigenvalues, eval_sub, eval_mul, eval_C,
    Lagrange.eval_nodal_at_node (mem_univ i), mul_zero, zero_sub] at h
  rw [h]
  ring

/-- **The first row in terms of the eigenvalues.** The secular coefficients of the eigenvalues of
the matrix, relative to those of the matrix without its first row and column, are the first diagonal
entry and the products of the squared first off-diagonal entry with the spectral weights of the
smaller matrix. -/
theorem secularCoeff_orderedEigenvalues_tridiagonalModel {p : Fin (n + 2) → ℝ × ℝ}
    (hp : ∀ i : Fin n, (p i.castSucc.succ).2 ≠ 0) :
    Lagrange.secularCoeff (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ))
        (orderedEigenvalues (tridiagonalModel p)) =
      Fin.cons (p 0).1 fun i ↦ (p 0).2 ^ 2 * tridiagonalWeight (fun i ↦ p i.succ) i := by
  refine funext (Fin.cases ?_ fun i ↦ ?_)
  · rw [Lagrange.secularCoeff_zero, Fin.cons_zero, ← fst_zero_eq_sum_orderedEigenvalues_sub]
  · rw [Lagrange.secularCoeff_succ, Fin.cons_succ, snd_zero_sq_mul_tridiagonalWeight hp]

/-- The spectral weights sum to `1`. -/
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
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  simp only [of_apply]
  split_ifs <;> fun_prop

end TauCeti.Probability
