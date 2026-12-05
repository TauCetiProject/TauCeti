/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.HoffmanWielandt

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

* `TauCeti.exists_eq_conj_of_two_sided_steps`: accumulation of two-sided unitary steps.
* `TauCeti.abs_eigenvalues₀_sub_le_of_two_sided_steps`: backward stability of a symmetric
  diagonalization, with the eigenvalue bound from the Hoffman–Wielandt inequality.

## References

* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 3.5, p. 124, and the
  remark on backward stability, p. 198.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 29.1, p. 223.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
  Lemma 18.3, p. 367.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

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
    have hQ : Q ∈ unitaryGroup ι 𝕜 := Submonoid.list_prod_mem _ fun M hM ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hM
      exact mem_unitaryGroup_iff'.2 (hP _)
    have hQQ : Q * Qᴴ = 1 := mem_unitaryGroup_iff.1 hQ
    have hprod : (List.ofFn fun k : Fin (N + 1) ↦ P k.rev).prod = P (Fin.last N) * Q := by
      rw [List.ofFn_succ, List.prod_cons, Fin.rev_zero]
      simp only [Fin.rev_succ, Q]
    -- Unitary conjugation preserves the Frobenius norm.
    have hconj (V : unitaryGroup ι 𝕜) (X : Matrix ι ι 𝕜) :
        ‖(V : Matrix ι ι 𝕜) * X * (V : Matrix ι ι 𝕜)ᴴ‖ = ‖X‖ := by
      rw [← star_eq_conjTranspose, ← Unitary.coe_star, UnitaryGroup.frobenius_norm_mul_right,
        UnitaryGroup.frobenius_norm_mul_left]
    have hEQ : ‖Qᴴ * E (Fin.last N) * Q‖ = ‖E (Fin.last N)‖ := by
      simpa [star_eq_conjTranspose] using hconj (star ⟨Q, hQ⟩) (E (Fin.last N))
    have hBnorm : ‖B (Fin.last N).castSucc‖ = ‖B 0 + ΔA‖ := by
      rw [hBN]
      exact hconj ⟨Q, hQ⟩ _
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
    refine ⟨ΔA + Qᴴ * E (Fin.last N) * Q, ?_, ?_⟩
    · rw [hprod, ← Fin.succ_last, hB, hBN, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      congr 1
      simp only [← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, hQQ, Matrix.one_mul]
      rw [Matrix.mul_assoc _ Q Qᴴ, hQQ, Matrix.mul_one]
      abel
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
  obtain ⟨ΔA, hBN, hΔ⟩ := exists_eq_conj_of_two_sided_steps (𝕜 := ℝ) P
    (fun k ↦ by rw [conjTranspose_eq_transpose_of_trivial]; exact hP k) B E
    (fun k ↦ by rw [conjTranspose_eq_transpose_of_trivial]; exact hB k) hE
  set Q := (List.ofFn fun k : Fin N ↦ P k.rev).prod
  rw [hd, hB0, conjTranspose_eq_transpose_of_trivial] at hBN
  rw [hB0] at hΔ
  have hQ : Q ∈ unitaryGroup ι ℝ := Submonoid.list_prod_mem _ fun M hM ↦ by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hM
    exact mem_unitaryGroup_iff'.2 (by rw [star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]; exact hP _)
  have hQ₁ : Qᵀ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.1 hQ
  have hQ₂ : Q * Qᵀ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.1 hQ
  have hconj : A + ΔA = Qᵀ * diagonal d * Q := by
    rw [hBN]
    simp only [← Matrix.mul_assoc, hQ₁, Matrix.one_mul]
    rw [Matrix.mul_assoc, hQ₁, Matrix.mul_one]
  have hS : (A + ΔA).IsHermitian := by
    rw [hconj, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_mul Q (isHermitian_diagonal d)
  have heig : hS.eigenvalues₀ = (isHermitian_diagonal d).eigenvalues₀ := by
    rw [hS.eigenvalues₀_eq_eigenvalues₀_iff, hconj, charpoly_mul_comm, ← Matrix.mul_assoc, hQ₂,
      Matrix.one_mul]
  refine ⟨ΔA, hconj, hS, hΔ, fun j ↦ ?_⟩
  have hHW := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (hA.eigenvalues₀ i - hS.eigenvalues₀ i))
    (Finset.mem_univ j)).trans (hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hS)
  rw [sub_add_cancel_left, norm_neg] at hHW
  rw [← heig]
  exact ((sq_le_sq.1 hHW).trans_eq (abs_norm _)).trans hΔ

end TauCeti
