/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Backward stability of sequences of one-sided unitary steps

Householder and Givens QR factorizations apply a sequence of one-sided steps
`B_(k+1) = P_k B_k + E_k` with unitary (real orthogonal) `P_k`, where `E_k` is the error made by
the computed step. These errors are naturally bounded column by column: a reflector or a rotation
is applied to each column separately. If every column of `E_k` has Euclidean norm at most `η`
times that of the same column of `B_k`, then the final matrix is an exact unitary transformation
`Q (B_0 + ΔA)`, `Q = P_(r-1) ⋯ P_0`, of a perturbation each of whose columns has norm at most
`(1 + η)^r - 1` times that of the same column of `B_0`. Summing over the columns gives the same
bound in the Frobenius norm (`open scoped Matrix.Norms.Frobenius`).

## Main results

* `TauCeti.exists_eq_prod_mul_of_column_steps`: accumulation of one-sided unitary steps, with
  columnwise and Frobenius bounds on the backward error.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 18.3, p. 367.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 3.5, p. 124.
* Related prior formalizations in [lean-NASC](https://github.com/bjbraams/lean-NASC)
  (Apache 2.0), not ported: the accumulation of one-sided orthogonal steps in the Frobenius norm,
  `NASC.exists_frobenius_norm_mul_sub_le_of_orthogonal_step`, and its case of exact Householder
  steps, `NASC.exists_orthogonal_mul_of_householder_step_bound` (`NASC/DirectMethods`).
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]

omit [Fintype n] in
/-- The columnwise part of `exists_eq_prod_mul_of_column_steps`, proved by induction on the
number of steps. -/
private theorem exists_eq_prod_mul_of_column_steps_col {r : ℕ} {η : ℝ}
    (P : Fin r → Matrix m m 𝕜) (hP : ∀ k, (P k)ᴴ * P k = 1)
    (B : Fin (r + 1) → Matrix m n 𝕜) (E : Fin r → Matrix m n 𝕜)
    (hB : ∀ k : Fin r, B k.succ = P k * B k.castSucc + E k)
    (hE : ∀ k j, ‖WithLp.toLp 2 ((E k).col j)‖ ≤ η * ‖WithLp.toLp 2 ((B k.castSucc).col j)‖) :
    ∃ ΔA : Matrix m n 𝕜,
      B (Fin.last r) = (List.ofFn fun k : Fin r ↦ P k.rev).prod * (B 0 + ΔA) ∧
      ∀ j, ‖WithLp.toLp 2 (ΔA.col j)‖ ≤ ((1 + η) ^ r - 1) * ‖WithLp.toLp 2 ((B 0).col j)‖ := by
  induction r with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨ΔA, hBN, hΔ⟩ := ih (fun k ↦ P k.castSucc) (fun k ↦ hP _) (fun k ↦ B k.castSucc)
      (fun k ↦ E k.castSucc) (fun k ↦ by rw [← Fin.succ_castSucc]; exact hB _) (fun k ↦ hE _)
    simp only [Fin.castSucc_zero] at hBN hΔ
    set Q := (List.ofFn fun k : Fin N ↦ P k.rev.castSucc).prod
    set Q' := P (Fin.last N) * Q
    have hQ : Q ∈ unitaryGroup m 𝕜 :=
      list_prod_mem_unitaryGroup (List.forall_mem_ofFn_iff.2 fun _ ↦ hP _)
    have hQ' : Q' ∈ unitaryGroup m 𝕜 := Submonoid.mul_mem _ (mem_unitaryGroup_iff'.2 (hP _)) hQ
    have hQ'Q' : Q' * Q'ᴴ = 1 := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hQ']
    have hprod : (List.ofFn fun k : Fin (N + 1) ↦ P k.rev).prod = Q' := by
      rw [List.ofFn_succ, List.prod_cons, Fin.rev_zero]
      simp only [Fin.rev_succ, Q', Q]
    refine ⟨ΔA + Q'ᴴ * E (Fin.last N), ?_, fun j ↦ ?_⟩
    · have hE' : E (Fin.last N) = Q' * (Q'ᴴ * E (Fin.last N)) := by
        rw [← Matrix.mul_assoc, hQ'Q', Matrix.one_mul]
      rw [hprod, ← Fin.succ_last, hB, hBN, ← Matrix.mul_assoc]
      conv_lhs => rw [hE']
      rw [← Matrix.mul_add, add_assoc]
    -- The new step error is at most `η (1 + η)^N` times the column of `B_0`, since `Q` preserves
    -- column norms; for `η < 0` the hypothesis at the first step forces that column to vanish.
    have hstep : ‖WithLp.toLp 2 ((E (Fin.last N)).col j)‖ ≤
        η * (1 + η) ^ N * ‖WithLp.toLp 2 ((B 0).col j)‖ := by
      refine (hE (Fin.last N) j).trans ?_
      rw [hBN, norm_toLp_col_mul_of_conjTranspose_mul_self (mem_unitaryGroup_iff'.1 hQ)]
      rcases le_or_gt 0 η with hη | hη
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hη
        rw [col_add, Pi.add_apply, WithLp.toLp_add]
        linarith [norm_add_le (WithLp.toLp 2 ((B 0).col j)) (WithLp.toLp 2 (ΔA.col j)), hΔ j]
      · have h0 := (norm_nonneg _).trans (hE 0 j)
        rw [Fin.castSucc_zero] at h0
        rw [le_antisymm (nonpos_of_mul_nonneg_right h0 hη) (norm_nonneg _), mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hη.le (norm_nonneg _)
    -- `Q'ᴴ` also preserves column norms, so the step error adds to `ΔA` without growing.
    have hadd := norm_add_le (WithLp.toLp 2 (ΔA.col j))
      (WithLp.toLp 2 ((Q'ᴴ * E (Fin.last N)).col j))
    rw [norm_toLp_col_mul_of_conjTranspose_mul_self
      (by rw [conjTranspose_conjTranspose, hQ'Q'])] at hadd
    rw [col_add, Pi.add_apply, WithLp.toLp_add, pow_succ]
    linarith [hΔ j]

/-- **Accumulation of one-sided unitary steps.** Let `B_(k+1) = P_k B_k + E_k` for `k < r`, with
`P_kᴴ P_k = 1` and every column of `E_k` of Euclidean norm at most `η` times that of the same
column of `B_k`. Then `B_r = Q (B_0 + ΔA)` with `Q = P_(r-1) ⋯ P_0`, where every column of `ΔA`
has Euclidean norm at most `((1 + η)^r - 1)` times that of the same column of `B_0`, and
`‖ΔA‖ ≤ ((1 + η)^r - 1) ‖B_0‖` in the Frobenius norm. No sign condition on `η` is needed: for
`η < 0` and `r > 0` the hypotheses force `B_0 = 0`. -/
theorem exists_eq_prod_mul_of_column_steps {r : ℕ} {η : ℝ}
    (P : Fin r → Matrix m m 𝕜) (hP : ∀ k, (P k)ᴴ * P k = 1)
    (B : Fin (r + 1) → Matrix m n 𝕜) (E : Fin r → Matrix m n 𝕜)
    (hB : ∀ k : Fin r, B k.succ = P k * B k.castSucc + E k)
    (hE : ∀ k j, ‖WithLp.toLp 2 ((E k).col j)‖ ≤ η * ‖WithLp.toLp 2 ((B k.castSucc).col j)‖) :
    ∃ ΔA : Matrix m n 𝕜,
      B (Fin.last r) = (List.ofFn fun k : Fin r ↦ P k.rev).prod * (B 0 + ΔA) ∧
      (∀ j, ‖WithLp.toLp 2 (ΔA.col j)‖ ≤ ((1 + η) ^ r - 1) * ‖WithLp.toLp 2 ((B 0).col j)‖) ∧
      ‖ΔA‖ ≤ ((1 + η) ^ r - 1) * ‖B 0‖ := by
  obtain ⟨ΔA, hBr, hcol⟩ := exists_eq_prod_mul_of_column_steps_col P hP B E hB hE
  exact ⟨ΔA, hBr, hcol, frobenius_norm_le_of_forall_norm_col_le hcol⟩

end TauCeti
