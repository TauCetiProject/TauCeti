/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.HoffmanWielandt
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Backward stability of sequences of unitary similarity transformations

Many eigenvalue algorithms (Householder tridiagonalization, Jacobi sweeps, QR sweeps by
reflectors or rotations) apply a sequence of two-sided steps `B_(k+1) = P_k (B_k + E_k) P_kᴴ`
with unitary (real orthogonal) `P_k`, where `E_k` is the error made by the computed step. If
every step has relative Frobenius error `‖E_k‖ ≤ ζ ‖B_k‖`, then the final matrix is an exact
unitary similarity `Q (B_0 + ΔA) Qᴴ`, `Q = P_(N-1) ⋯ P_0`, of a perturbation with
`‖ΔA‖ ≤ ((1 + ζ)^N - 1) ‖B_0‖`. When the steps diagonalize a real symmetric matrix `A`, the
diagonal entries, sorted decreasingly, differ from the eigenvalues of `A` by at most that bound.
All norms are Frobenius norms (`open scoped Matrix.Norms.Frobenius`).

## Main results

* `TauCeti.exists_eq_conj_of_two_sided_step`: a left and a right pass with relative error
  at most `K` each give a backward error of at most `2 K + K²` relative to the input.
* `TauCeti.exists_eq_conj_of_forall_norm_col_row_le`: the same for a left pass bounded column by
  column and a right pass bounded row by row, after clearing entries that vanish exactly.
* `TauCeti.exists_eq_conj_of_two_sided_steps`: accumulation of two-sided unitary steps.
* `TauCeti.abs_eigenvalues₀_sub_le_of_two_sided_steps`: backward stability of a symmetric
  diagonalization, with the eigenvalue bound from the Hoffman–Wielandt inequality.

## References

* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 3.5, p. 124, and the
  remark on backward stability, p. 198.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 29.1, p. 223.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 18.3, p. 367.
* Related prior formalizations in [lean-NASC](https://github.com/bjbraams/lean-NASC)
  (Apache 2.0), not ported: the one-sided step
  `NASC.exists_frobenius_norm_mul_sub_le_of_orthogonal_step` (`NASC/DirectMethods/QR.lean`) and
  the composition of two unitary reductions in the operator norm,
  `NASC.norm_conjTranspose_mul_sub_le_of_reductions` (`NASC/EigenvalueMethods/QRIteration.lean`).
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- A computed left multiplication followed by a computed right multiplication, each with
relative Frobenius error at most `K`, amounts to a single perturbation before the unitary
similarity. Any postprocessing that decreases the final error is allowed. -/
theorem exists_eq_conj_of_two_sided_step
    {P B C D B' : Matrix ι ι 𝕜} {K : ℝ} (hP : P ∈ unitaryGroup ι 𝕜)
    (hC : ‖C - P * B‖ ≤ K * ‖B‖) (hD : ‖D - C * Pᴴ‖ ≤ K * ‖C‖)
    (hB' : ‖B' - P * B * Pᴴ‖ ≤ ‖D - P * B * Pᴴ‖) :
    ∃ E : Matrix ι ι 𝕜, B' = P * (B + E) * Pᴴ ∧ ‖E‖ ≤ (2 * K + K ^ 2) * ‖B‖ := by
  let E := Pᴴ * (B' - P * B * Pᴴ) * P
  refine ⟨E, ?_, ?_⟩
  · have he : P * E * Pᴴ = B' - P * B * Pᴴ := by
      simpa only [E, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_symm_apply,
        Subtype.coe_mk, Matrix.star_eq_conjTranspose] using
        (Unitary.conjStarAlgAut 𝕜 (Matrix ι ι 𝕜) ⟨P, hP⟩).apply_symm_apply
          (B' - P * B * Pᴴ)
    rw [Matrix.mul_add, Matrix.add_mul, he, add_sub_cancel]
  have hright : K * ‖C‖ ≤ (K + K ^ 2) * ‖B‖ := by
    rcases le_total 0 K with hK | hK
    · have hc := norm_sub_norm_le C (P * B)
      rw [UnitaryGroup.frobenius_norm_mul_left ⟨P, hP⟩] at hc
      have hle := hc.trans hC
      linarith only [mul_le_mul_of_nonneg_left hle hK]
    · have := (norm_nonneg _).trans hC
      linarith [mul_nonpos_of_nonpos_of_nonneg hK (norm_nonneg C),
        mul_nonneg (sq_nonneg K) (norm_nonneg B)]
  calc
    ‖E‖ = ‖B' - P * B * Pᴴ‖ := frobenius_norm_conj_unitary P _ hP
    _ ≤ ‖D - P * B * Pᴴ‖ := hB'
    _ ≤ ‖D - C * Pᴴ‖ + ‖C * Pᴴ - P * B * Pᴴ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      have hp : Pᴴ ∈ unitaryGroup ι 𝕜 := Unitary.star_mem hP
      rw [← Matrix.sub_mul, UnitaryGroup.frobenius_norm_mul_right ⟨Pᴴ, hp⟩]
      linarith

/-- **Two passes given column by column and row by row.** Let the columns of `C` be computed values
of `P *ᵥ b` for the columns `b` of `B`, and the rows of `D` computed values of `x ᵥ* Pᴴ` for the
rows `x` of `C`, each with relative Euclidean error at most `K`. If `B'` arises from `D` by setting
to `0` entries at which the exact similarity `P * B * Pᴴ` vanishes, then `B' = P * (B + E) * Pᴴ`
with `‖E‖ ≤ (2 K + K²) ‖B‖`. -/
theorem exists_eq_conj_of_forall_norm_col_row_le
    {P B C D B' : Matrix ι ι 𝕜} {K : ℝ} (hP : P ∈ unitaryGroup ι 𝕜)
    (hC : ∀ j, ‖WithLp.toLp 2 (C.col j - P *ᵥ B.col j)‖ ≤ K * ‖WithLp.toLp 2 (B.col j)‖)
    (hD : ∀ i, ‖WithLp.toLp 2 (D.row i - C.row i ᵥ* Pᴴ)‖ ≤ K * ‖WithLp.toLp 2 (C.row i)‖)
    (hB' : ∀ i j, B' i j = D i j ∨ B' i j = 0 ∧ (P * B * Pᴴ) i j = 0) :
    ∃ E : Matrix ι ι 𝕜, B' = P * (B + E) * Pᴴ ∧ ‖E‖ ≤ (2 * K + K ^ 2) * ‖B‖ := by
  refine exists_eq_conj_of_two_sided_step (C := C) (D := D) hP ?_ ?_ ?_
  · refine frobenius_norm_le_of_forall_norm_col_le fun j ↦ ?_
    simpa only [Matrix.col_sub, Pi.sub_apply, Matrix.col_mul_eq_mulVec_col] using hC j
  · rw [← frobenius_norm_transpose, ← frobenius_norm_transpose C]
    refine frobenius_norm_le_of_forall_norm_col_le fun i ↦ ?_
    simpa only [Matrix.col_transpose, Matrix.row_sub, Pi.sub_apply,
      Matrix.row_mul_eq_vecMul_row] using hD i
  · refine frobenius_norm_le_of_norm_le fun i j ↦ ?_
    rcases hB' i j with h | ⟨h, h0⟩
    · rw [Matrix.sub_apply, Matrix.sub_apply, h]
    · rw [Matrix.sub_apply, h, h0, sub_zero, norm_zero]
      exact norm_nonneg _

/-- **Accumulation of two-sided unitary steps.** Let `B_(k+1) = P_k (B_k + E_k) P_kᴴ` for
`k < N`, with `P_kᴴ P_k = 1` and `‖E_k‖ ≤ ζ ‖B_k‖` in the Frobenius norm. Then
`B_N = Q (B_0 + ΔA) Qᴴ` with `Q = P_(N-1) ⋯ P_0` and `‖ΔA‖ ≤ ((1 + ζ)^N - 1) ‖B_0‖`. No sign
condition on `ζ` is needed: for `ζ < 0` and `N > 0` the hypotheses force `B_0 = 0`. -/
theorem exists_eq_conj_of_two_sided_steps {N : ℕ} {ζ : ℝ}
    (P : Fin N → Matrix ι ι 𝕜) (hP : ∀ k, (P k)ᴴ * P k = 1)
    (B : Fin (N + 1) → Matrix ι ι 𝕜) (E : Fin N → Matrix ι ι 𝕜)
    (hB : ∀ k : Fin N, B k.succ = P k * (B k.castSucc + E k) * (P k)ᴴ)
    (hE : ∀ k, ‖E k‖ ≤ ζ * ‖B k.castSucc‖) :
    ∃ ΔA : Matrix ι ι 𝕜,
      B (Fin.last N) = (List.ofFn fun k : Fin N ↦ P k.rev).prod * (B 0 + ΔA) *
        ((List.ofFn fun k : Fin N ↦ P k.rev).prod)ᴴ ∧
      ‖ΔA‖ ≤ ((1 + ζ) ^ N - 1) * ‖B 0‖ := by
  induction N with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨ΔA, hBN, hΔ⟩ := ih (fun k ↦ P k.castSucc) (fun k ↦ hP _) (fun k ↦ B k.castSucc)
      (fun k ↦ E k.castSucc) (fun k ↦ by rw [← Fin.succ_castSucc]; exact hB _) (fun k ↦ hE _)
    simp only [Fin.castSucc_zero] at hBN hΔ
    set Q := (List.ofFn fun k : Fin N ↦ P k.rev.castSucc).prod
    have hQ : Q ∈ unitaryGroup ι 𝕜 :=
      list_prod_mem_unitaryGroup (List.forall_mem_ofFn_iff.2 fun _ ↦ hP _)
    have hprod : (List.ofFn fun k : Fin (N + 1) ↦ P k.rev).prod = P (Fin.last N) * Q := by
      rw [List.ofFn_succ, List.prod_cons, Fin.rev_zero]
      simp only [Fin.rev_succ, Q]
    have hEQ : ‖Qᴴ * E (Fin.last N) * Q‖ = ‖E (Fin.last N)‖ :=
      frobenius_norm_conj_unitary Q _ hQ
    have hBnorm : ‖B (Fin.last N).castSucc‖ = ‖B 0 + ΔA‖ := by
      rw [hBN]
      exact UnitaryGroup.frobenius_norm_conj ⟨Q, hQ⟩ _
    -- The step error is at most `ζ (1 + ζ)^N ‖B_0‖`; for `ζ < 0` this uses `B_0 = 0`.
    have hstep : ζ * ‖B 0 + ΔA‖ ≤ ζ * (1 + ζ) ^ N * ‖B 0‖ := by
      rcases le_or_gt 0 ζ with hζ | hζ
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hζ
        linarith
      · have h0 := (norm_nonneg _).trans (hE 0)
        rw [Fin.castSucc_zero] at h0
        have hB0 : ‖B 0‖ = 0 := le_antisymm (nonpos_of_mul_nonneg_right h0 hζ) (norm_nonneg _)
        rw [hB0, mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hζ.le (norm_nonneg _)
    -- Conjugation `X ↦ Q X Qᴴ` is additive and undoes `X ↦ Qᴴ X Q` on the step error.
    have hc : Q * (B 0 + (ΔA + Qᴴ * E (Fin.last N) * Q)) * Qᴴ =
        Q * (B 0 + ΔA) * Qᴴ + E (Fin.last N) := by
      have h := map_add (Unitary.conjStarAlgAut 𝕜 _ ⟨Q, hQ⟩) (B 0 + ΔA)
        ((Unitary.conjStarAlgAut 𝕜 _ ⟨Q, hQ⟩).symm (E (Fin.last N)))
      rw [StarAlgEquiv.apply_symm_apply, Unitary.conjStarAlgAut_symm_apply, add_assoc] at h
      simpa [star_eq_conjTranspose] using h
    refine ⟨ΔA + Qᴴ * E (Fin.last N) * Q, ?_, ?_⟩
    · rw [hprod, ← Fin.succ_last, hB, hBN, conjTranspose_mul, ← hc]
      simp only [Matrix.mul_assoc]
    · have hEk := hE (Fin.last N)
      rw [hBnorm] at hEk
      calc ‖ΔA + Qᴴ * E (Fin.last N) * Q‖ ≤ ‖ΔA‖ + ‖E (Fin.last N)‖ :=
            (norm_add_le _ _).trans_eq (by rw [hEQ])
        _ ≤ ((1 + ζ) ^ (N + 1) - 1) * ‖B 0‖ := by
            rw [pow_succ]
            nlinarith

/-- **Backward stability of a symmetric diagonalization.** Let `A` be real symmetric and
`B_0 = A, …, B_N = diag(d)` a sequence of two-sided orthogonal steps
`B_(k+1) = P_k (B_k + E_k) P_kᵀ` with `‖E_k‖ ≤ ζ ‖B_k‖` in the Frobenius norm. Then
`A + ΔA = Qᵀ diag(d) Q` is symmetric for `Q = P_(N-1) ⋯ P_0` and some `ΔA` with
`‖ΔA‖ ≤ ((1 + ζ)^N - 1) ‖A‖`, and the entries of `d`, sorted decreasingly, differ from the
decreasingly sorted eigenvalues of `A` by at most the same bound. -/
theorem abs_eigenvalues₀_sub_le_of_two_sided_steps {N : ℕ} {ζ : ℝ}
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (P : Fin N → Matrix ι ι ℝ) (hP : ∀ k, (P k)ᵀ * P k = 1)
    (B : Fin (N + 1) → Matrix ι ι ℝ) (E : Fin N → Matrix ι ι ℝ)
    (hB0 : B 0 = A) (hB : ∀ k : Fin N, B k.succ = P k * (B k.castSucc + E k) * (P k)ᵀ)
    (hE : ∀ k, ‖E k‖ ≤ ζ * ‖B k.castSucc‖) {d : ι → ℝ} (hd : B (Fin.last N) = diagonal d) :
    ∃ ΔA : Matrix ι ι ℝ,
      A + ΔA = ((List.ofFn fun k : Fin N ↦ P k.rev).prod)ᵀ * diagonal d *
        (List.ofFn fun k : Fin N ↦ P k.rev).prod ∧ (A + ΔA).IsHermitian ∧
      ‖ΔA‖ ≤ ((1 + ζ) ^ N - 1) * ‖A‖ ∧
      ∀ j, |hA.eigenvalues₀ j - (isHermitian_diagonal d).eigenvalues₀ j| ≤
        ((1 + ζ) ^ N - 1) * ‖A‖ := by
  have hP' : ∀ k, (P k)ᴴ * P k = 1 := fun k ↦ by
    rw [conjTranspose_eq_transpose_of_trivial]; exact hP k
  obtain ⟨ΔA, hBN, hΔ⟩ := exists_eq_conj_of_two_sided_steps P hP' B E
    (fun k ↦ by rw [conjTranspose_eq_transpose_of_trivial]; exact hB k) hE
  set Q := (List.ofFn fun k : Fin N ↦ P k.rev).prod
  rw [hd, hB0, conjTranspose_eq_transpose_of_trivial] at hBN
  rw [hB0] at hΔ
  have hQ : Q ∈ unitaryGroup ι ℝ :=
    list_prod_mem_unitaryGroup (List.forall_mem_ofFn_iff.2 fun _ ↦ hP' _)
  have hQt : Qᵀ = star Q := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  -- Undo the conjugation `X ↦ Q X Qᵀ` of `hBN` by its inverse `X ↦ Qᵀ X Q`.
  have hconj' : A + ΔA = star Q * diagonal d * star (star Q) := by
    rw [star_star, hBN, hQt, ← Unitary.conjStarAlgAut_apply (S := ℝ) ⟨Q, hQ⟩,
      ← Unitary.conjStarAlgAut_symm_apply (S := ℝ) ⟨Q, hQ⟩, StarAlgEquiv.symm_apply_apply]
  have hconj : A + ΔA = Qᵀ * diagonal d * Q := by rw [hQt, hconj', star_star]
  have hS : (A + ΔA).IsHermitian := by
    rw [hconj, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_mul Q (isHermitian_diagonal d)
  have hS' : (star Q * diagonal d * star (star Q)).IsHermitian := hconj' ▸ hS
  have heig : hS.eigenvalues₀ = (isHermitian_diagonal d).eigenvalues₀ :=
    (hS.eigenvalues₀_congr hconj' hS').trans
      ((isHermitian_diagonal d).eigenvalues₀_mul_mul_star (Unitary.star_mem hQ) hS')
  refine ⟨ΔA, hconj, hS, hΔ, fun j ↦ ?_⟩
  have hHW := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (hA.eigenvalues₀ i - hS.eigenvalues₀ i))
    (Finset.mem_univ j)).trans (hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hS)
  rw [sub_add_cancel_left, norm_neg] at hHW
  rw [← heig]
  exact ((sq_le_sq.1 hHW).trans_eq (abs_norm _)).trans hΔ

end TauCeti
