/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import TauCeti.Analysis.Matrix.JacobiSOR

/-!
# Consistently ordered matrices and Young's eigenvalue relation

Write a square matrix `A` over a field as `A = D + L + U`, with `D` its diagonal part and `L`, `U`
its strictly lower and strictly upper triangular parts, and put `L' = D⁻¹ * L`, `U' = D⁻¹ * U`.
When the diagonal entries of `A` are nonzero, the Jacobi matrix is `-(L' + U')`. The matrix `A` is
*consistently ordered* (`Matrix.IsConsistentlyOrdered`) if the characteristic polynomial of
`z • L' + z⁻¹ • U'` does not depend on `z ≠ 0`. This is the hypothesis of D. M. Young's theory of
successive over-relaxation, which relates the eigenvalues of the SOR matrix to those of the
Jacobi matrix and so determines the optimal relaxation parameter.

The criterion `Matrix.isConsistentlyOrdered_of_levels` is Varga's definition by an ordering
vector: if the indices carry levels `b i` such that every nonzero off-diagonal entry `A i j`, or
`A j i`, with `i < j` has `b j = b i + 1`, then `A` is consistently ordered, since conjugating
`L' + U'` by `diagonal (z ^ b ·)` multiplies `L'` by `z` and `U'` by `z⁻¹`. Monotone levels
joining adjacent indices (`Matrix.isConsistentlyOrdered_of_monotone`) and tridiagonal matrices
(`Matrix.isConsistentlyOrdered_of_isUpperHessenberg`) are special cases.

Young's relation is proved through the determinant identity
`det (t - sorMatrix A ω) = det ((t + ω - 1) • 1 + ω • (t • L' + U'))`. For `t = z ^ 2` the matrix
`t • L' + U'` is `z • (z • L' + z⁻¹ • U')`, whose characteristic polynomial consistent ordering
replaces by that of `L' + U'`.

## Main declarations

* `Matrix.IsConsistentlyOrdered A`: the characteristic polynomial of `z • L' + z⁻¹ • U'` does not
  depend on `z ≠ 0`.
* `Matrix.isConsistentlyOrdered_of_levels`, `Matrix.isConsistentlyOrdered_of_monotone`,
  `Matrix.isConsistentlyOrdered_of_isUpperHessenberg`: criteria for consistent ordering.
* `Matrix.IsConsistentlyOrdered.charpoly_smul_add_inv_smul_eq_charpoly_jacobiMatrix`: for
  `z ≠ 0`, `z • L' + z⁻¹ • U'` has the characteristic polynomial of the Jacobi matrix.
* `Matrix.IsConsistentlyOrdered.neg_mem_spectrum_jacobiMatrix`: the spectrum of the Jacobi matrix
  of a consistently ordered matrix is symmetric about `0`.
* `Matrix.IsConsistentlyOrdered.sq_mem_spectrum_sorMatrix_iff`: for `z ≠ 0` and `ω ≠ 0`,
  `z ^ 2` is an eigenvalue of the SOR matrix exactly when `(z ^ 2 + ω - 1) / (ω * z)` is an
  eigenvalue of the Jacobi matrix.
* `Matrix.IsConsistentlyOrdered.mem_spectrum_sorMatrix_iff_of_isSquare`,
  `Matrix.IsConsistentlyOrdered.mem_spectrum_sorMatrix_iff`: **Young's relation**: a nonzero
  square `λ` (for `ω ≠ 0`), or any `λ` over an algebraically closed field, is an eigenvalue of the
  SOR matrix exactly when `(λ + ω - 1) ^ 2 = λ * ω ^ 2 * μ ^ 2` for an eigenvalue `μ` of the Jacobi
  matrix.

## References

* Richard S. Varga, *Matrix Iterative Analysis*, second edition, Springer, 2000: Definition 4.3,
  p. 115, and Theorem 4.4, p. 120.
* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Springer, 2016: Criterion 4.24, p. 79, and (4.29b), p. 82, in the proof of Theorem 4.27.
* David M. Young, *Iterative methods for solving partial difference equations of elliptic type*,
  Trans. Amer. Math. Soc. 76 (1954), 92–111.
-/

public section

open Polynomial

namespace Matrix

variable {ι K : Type*} [Fintype ι] [Field K]

section Defs

variable [DecidableEq ι] [LT ι] [DecidableLT ι]

/-- A square matrix `A` is *consistently ordered* if the characteristic polynomial of
`z • (D⁻¹ * L) + z⁻¹ • (D⁻¹ * U)` is the same for every `z ≠ 0`, where `D`, `L` and `U` are the
diagonal, the strictly lower and the strictly upper triangular parts of `A`. -/
def IsConsistentlyOrdered (A : Matrix ι ι K) : Prop :=
  ∀ z : K, z ≠ 0 →
    (z • ((diagonal A.diag)⁻¹ * strictLowerPart A) +
        z⁻¹ • ((diagonal A.diag)⁻¹ * strictUpperPart A)).charpoly =
      ((diagonal A.diag)⁻¹ * strictLowerPart A + (diagonal A.diag)⁻¹ * strictUpperPart A).charpoly

/-- The defining property of a consistently ordered matrix. -/
theorem isConsistentlyOrdered_iff {A : Matrix ι ι K} :
    A.IsConsistentlyOrdered ↔ ∀ z : K, z ≠ 0 →
      (z • ((diagonal A.diag)⁻¹ * strictLowerPart A) +
          z⁻¹ • ((diagonal A.diag)⁻¹ * strictUpperPart A)).charpoly =
        ((diagonal A.diag)⁻¹ * strictLowerPart A +
          (diagonal A.diag)⁻¹ * strictUpperPart A).charpoly :=
  Iff.rfl

end Defs

variable [LinearOrder ι]

section Criteria

/-- **Varga's criterion for consistent ordering.** If the indices carry levels `b` such that
`b j = b i + 1` whenever `i < j` and `A i j ≠ 0` or `A j i ≠ 0`, then `A` is consistently
ordered. -/
theorem isConsistentlyOrdered_of_levels (A : Matrix ι ι K) (b : ι → ℕ)
    (hb : ∀ i j, i < j → (A i j ≠ 0 ∨ A j i ≠ 0) → b j = b i + 1) :
    A.IsConsistentlyOrdered := by
  intro z hz
  -- Conjugation by `diagonal (z ^ b ·)` takes `L' + U'` to `z • L' + z⁻¹ • U'`.
  have hS : (z • ((diagonal A.diag)⁻¹ * strictLowerPart A) +
        z⁻¹ • ((diagonal A.diag)⁻¹ * strictUpperPart A)) * diagonal (fun i ↦ z ^ b i) =
      diagonal (fun i ↦ z ^ b i) *
        ((diagonal A.diag)⁻¹ * strictLowerPart A + (diagonal A.diag)⁻¹ * strictUpperPart A) := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.smul_apply, inv_diagonal,
      strictLowerPart_apply, strictUpperPart_apply, smul_eq_mul]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.not_gt, ite_true, ite_false, mul_zero, zero_add]
      by_cases hA : A i j = 0
      · simp [hA]
      · rw [hb i j h (Or.inl hA), pow_succ]
        field_simp
    · simp
    · simp only [h, h.not_gt, ite_true, ite_false, mul_zero, add_zero]
      by_cases hA : A i j = 0
      · simp [hA]
      · rw [hb j i h (Or.inr hA), pow_succ]
        ring
  have hdet : (diagonal fun i ↦ z ^ b i).det ≠ 0 := by
    simp [det_diagonal, Finset.prod_ne_zero_iff, hz]
  exact mul_left_cancel₀ (C_ne_zero.mpr hdet) (C_det_mul_charpoly_of_mul_eq_mul hS)

/-- **A criterion for consistent ordering.** If `b` is a monotone labelling of the indices by
levels and every nonzero off-diagonal entry of `A` joins adjacent levels, then `A` is
consistently ordered. -/
theorem isConsistentlyOrdered_of_monotone (A : Matrix ι ι K) (b : ι → ℕ) (hb : Monotone b)
    (hA : ∀ i j, i ≠ j → A i j ≠ 0 → b i = b j + 1 ∨ b j = b i + 1) :
    A.IsConsistentlyOrdered := by
  refine isConsistentlyOrdered_of_levels A b fun i j hij h ↦ ?_
  have hle := hb hij.le
  rcases h with h | h
  · rcases hA i j hij.ne h with h' | h' <;> omega
  · rcases hA j i hij.ne' h with h' | h' <;> omega

/-- A tridiagonal matrix, one whose entries off the three central diagonals vanish, is
consistently ordered. -/
theorem isConsistentlyOrdered_of_isUpperHessenberg {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsUpperHessenberg) (hAt : Aᵀ.IsUpperHessenberg) : A.IsConsistentlyOrdered := by
  rw [isUpperHessenberg_fin_iff] at hA hAt
  refine isConsistentlyOrdered_of_monotone A Fin.val (fun _ _ h ↦ h) fun i j hij h ↦ ?_
  have h₁ : ¬ (j : ℕ) + 1 < i := fun h' ↦ h (hA i j h')
  have h₂ : ¬ (i : ℕ) + 1 < j := fun h' ↦ h (hAt j i h')
  have : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
  omega

end Criteria

section Young

variable {A : Matrix ι ι K}

/-- If `A` is consistently ordered with nonzero diagonal entries, then for every `z ≠ 0` the
matrix `z • (D⁻¹ * L) + z⁻¹ • (D⁻¹ * U)` has the characteristic polynomial of the Jacobi matrix,
where `D`, `L` and `U` are the diagonal, the strictly lower and the strictly upper triangular parts
of `A`. -/
theorem IsConsistentlyOrdered.charpoly_smul_add_inv_smul_eq_charpoly_jacobiMatrix
    (hA : A.IsConsistentlyOrdered) (hD : ∀ i, A i i ≠ 0) {z : K} (hz : z ≠ 0) :
    (z • ((diagonal A.diag)⁻¹ * strictLowerPart A) +
        z⁻¹ • ((diagonal A.diag)⁻¹ * strictUpperPart A)).charpoly =
      (jacobiMatrix A).charpoly := by
  -- The Jacobi matrix is the case `z = -1`.
  have h := hA (-1) (by simp)
  simp only [inv_neg, inv_one, neg_smul, one_smul, ← neg_add] at h
  rw [jacobiMatrix_eq_neg_inv_mul_strictLowerPart_add_inv_mul_strictUpperPart
    fun i ↦ (hD i).isUnit, h, hA z hz]

/-- **The spectrum of the Jacobi matrix is symmetric.** If `A` is consistently ordered with
nonzero diagonal entries, then `-μ` is an eigenvalue of the Jacobi matrix whenever `μ` is. -/
theorem IsConsistentlyOrdered.neg_mem_spectrum_jacobiMatrix (hA : A.IsConsistentlyOrdered)
    (hD : ∀ i, A i i ≠ 0) {μ : K} (hμ : μ ∈ spectrum K (jacobiMatrix A)) :
    -μ ∈ spectrum K (jacobiMatrix A) := by
  -- `-jacobiMatrix A = D⁻¹ * L + D⁻¹ * U` is the case `z = 1`.
  have h := hA.charpoly_smul_add_inv_smul_eq_charpoly_jacobiMatrix hD one_ne_zero
  rw [inv_one, one_smul, one_smul, ← neg_neg (_ + _),
    ← jacobiMatrix_eq_neg_inv_mul_strictLowerPart_add_inv_mul_strictUpperPart
      fun i ↦ (hD i).isUnit] at h
  rw [← Set.neg_mem_neg, neg_neg, spectrum.neg_eq, mem_spectrum_iff_isRoot_charpoly, h,
    ← mem_spectrum_iff_isRoot_charpoly]
  exact hμ

/-- The determinant identity behind Young's relation:
`det (t - sorMatrix A ω) = det ((t + ω - 1) • 1 + ω • (t • (D⁻¹ * L) + D⁻¹ * U))` when the
diagonal entries of `A` are nonzero. -/
private theorem eval_charpoly_sorMatrix (hD : ∀ i, A i i ≠ 0) (ω t : K) :
    (sorMatrix A ω).charpoly.eval t =
      ((t + ω - 1) • 1 + ω • (t • ((diagonal A.diag)⁻¹ * strictLowerPart A) +
        (diagonal A.diag)⁻¹ * strictUpperPart A)).det := by
  have hu : ∀ i, IsUnit (A i i) := fun i ↦ (hD i).isUnit
  have hDD : diagonal A.diag * (diagonal A.diag)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_det_diagonal_diag hu)
  -- Multiply `t - sorMatrix A ω` on the left by `D + ω • L` and factor out `D`.
  have hP : (diagonal A.diag + ω • strictLowerPart A) * (scalar ι t - sorMatrix A ω) =
      diagonal A.diag * ((t + ω - 1) • 1 + ω • (t • ((diagonal A.diag)⁻¹ * strictLowerPart A) +
        (diagonal A.diag)⁻¹ * strictUpperPart A)) := by
    rw [Matrix.mul_sub, diagonal_add_smul_strictLowerPart_mul_sorMatrix hu, scalar_apply,
      ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hDD, Matrix.one_mul, Matrix.one_mul]
    module
  have hdet := congrArg det hP
  rw [det_mul, det_mul, det_diagonal_add_smul_strictLowerPart, det_diagonal] at hdet
  rw [eval_charpoly]
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD i) hdet

/-- **Young's relation, for a square eigenvalue.** If `A` is consistently ordered with nonzero
diagonal entries, `ω ≠ 0` and `z ≠ 0`, then `z ^ 2` is an eigenvalue of the SOR matrix with
relaxation parameter `ω` exactly when `(z ^ 2 + ω - 1) / (ω * z)` is an eigenvalue of the Jacobi
matrix. -/
theorem IsConsistentlyOrdered.sq_mem_spectrum_sorMatrix_iff (hA : A.IsConsistentlyOrdered)
    (hD : ∀ i, A i i ≠ 0) {ω z : K} (hω : ω ≠ 0) (hz : z ≠ 0) :
    z ^ 2 ∈ spectrum K (sorMatrix A ω) ↔
      (z ^ 2 + ω - 1) / (ω * z) ∈ spectrum K (jacobiMatrix A) := by
  set L' := (diagonal A.diag)⁻¹ * strictLowerPart A
  set U' := (diagonal A.diag)⁻¹ * strictUpperPart A
  have hωz : ω * z ≠ 0 := mul_ne_zero hω hz
  -- `(z ^ 2 + ω - 1) • 1 + ω • (z ^ 2 • L' + U')` is `ω * z` times `c • 1 - M` with
  -- `c = (z ^ 2 + ω - 1) / (ω * z)` and `M = -z • L' + (-z)⁻¹ • U'`, and `M` has the
  -- characteristic polynomial of the Jacobi matrix.
  have hcp : ((-z) • L' + (-z)⁻¹ • U').charpoly = (jacobiMatrix A).charpoly :=
    hA.charpoly_smul_add_inv_smul_eq_charpoly_jacobiMatrix hD (neg_ne_zero.mpr hz)
  have hmat : (z ^ 2 + ω - 1) • (1 : Matrix ι ι K) + ω • (z ^ 2 • L' + U') =
      (ω * z) • (scalar ι ((z ^ 2 + ω - 1) / (ω * z)) - ((-z) • L' + (-z)⁻¹ • U')) := by
    have h₀ : ω * z * ((z ^ 2 + ω - 1) / (ω * z)) = z ^ 2 + ω - 1 := by field_simp
    have h₁ : ω * z * -z = -(ω * z ^ 2) := by ring
    have h₂ : ω * z * (-z)⁻¹ = -ω := by field_simp
    rw [scalar_apply, ← smul_one_eq_diagonal]
    simp only [smul_sub, smul_add, smul_smul, h₀, h₁, h₂]
    module
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, IsRoot.def,
    IsRoot.def, eval_charpoly_sorMatrix hD, hmat, det_smul, ← eval_charpoly, hcp,
    mul_eq_zero_iff_left (pow_ne_zero _ hωz)]

/-- **Young's relation.** If `A` is consistently ordered with nonzero diagonal entries and
`ω ≠ 0`, a nonzero square `λ` is an eigenvalue of the SOR matrix with relaxation parameter `ω`
exactly when `(λ + ω - 1) ^ 2 = λ * ω ^ 2 * μ ^ 2` for an eigenvalue `μ` of the Jacobi matrix. -/
theorem IsConsistentlyOrdered.mem_spectrum_sorMatrix_iff_of_isSquare
    (hA : A.IsConsistentlyOrdered) (hD : ∀ i, A i i ≠ 0) {ω lam : K} (hω : ω ≠ 0)
    (hlam : lam ≠ 0) (hsq : IsSquare lam) :
    lam ∈ spectrum K (sorMatrix A ω) ↔
      ∃ μ ∈ spectrum K (jacobiMatrix A), (lam + ω - 1) ^ 2 = lam * ω ^ 2 * μ ^ 2 := by
  obtain ⟨z, rfl⟩ := hsq
  have hz : z ≠ 0 := by rintro rfl; simp at hlam
  have hωz : ω * z ≠ 0 := mul_ne_zero hω hz
  rw [← sq, hA.sq_mem_spectrum_sorMatrix_iff hD hω hz]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    field_simp
  · rintro ⟨μ, hμ, h⟩
    -- `(z ^ 2 + ω - 1) ^ 2 = (ω * z * μ) ^ 2`, so `(z ^ 2 + ω - 1) / (ω * z) = μ` or `-μ`.
    have h' : ((z ^ 2 + ω - 1) / (ω * z)) ^ 2 = μ ^ 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ hωz), h]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h'' | h''
    · rwa [h'']
    · rw [h'']
      exact hA.neg_mem_spectrum_jacobiMatrix hD hμ

/-- **Young's relation** over an algebraically closed field. If `A` is consistently ordered with
nonzero diagonal entries, then `λ` is an eigenvalue of the SOR matrix with relaxation parameter
`ω` exactly when `(λ + ω - 1) ^ 2 = λ * ω ^ 2 * μ ^ 2` for an eigenvalue `μ` of the Jacobi
matrix. -/
theorem IsConsistentlyOrdered.mem_spectrum_sorMatrix_iff [IsAlgClosed K]
    (hA : A.IsConsistentlyOrdered) (hD : ∀ i, A i i ≠ 0) (ω lam : K) :
    lam ∈ spectrum K (sorMatrix A ω) ↔
      ∃ μ ∈ spectrum K (jacobiMatrix A), (lam + ω - 1) ^ 2 = lam * ω ^ 2 * μ ^ 2 := by
  by_cases h : ω ≠ 0 ∧ lam ≠ 0
  · exact hA.mem_spectrum_sorMatrix_iff_of_isSquare hD h.1 h.2 (IsAlgClosed.isSquare lam)
  -- If `ω = 0` or `λ = 0`, both sides say that `λ + ω = 1` and that `ι` is nonempty.
  have hrel : ∀ μ : K, (lam + ω - 1) ^ 2 = lam * ω ^ 2 * μ ^ 2 ↔ lam + ω - 1 = 0 := fun μ ↦ by
    rcases not_and_or.mp h with h | h <;> simp [not_not.mp h]
  simp only [hrel]
  cases isEmpty_or_nonempty ι
  · simp [spectrum.of_subsingleton]
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K (jacobiMatrix A)
  rw [show (∃ μ ∈ spectrum K (jacobiMatrix A), lam + ω - 1 = 0) ↔ lam + ω - 1 = 0 from
    ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨μ, hμ, h⟩⟩]
  rcases not_and_or.mp h with hω | hlam
  · rw [not_not.mp hω, sorMatrix_zero fun i ↦ (hD i).isUnit, spectrum.one_eq,
      Set.mem_singleton_iff, add_zero, sub_eq_zero]
  · rw [not_not.mp hlam, spectrum.zero_mem_iff, isUnit_iff_isUnit_det,
      det_sorMatrix fun i ↦ (hD i).isUnit, isUnit_iff_ne_zero, not_not,
      pow_eq_zero_iff Fintype.card_ne_zero, zero_add, sub_eq_zero, sub_eq_zero, eq_comm]

end Young

end Matrix
