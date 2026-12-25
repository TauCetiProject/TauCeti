/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.BrauerOvals
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm

/-!
# Ostrowski's eigenvalue discs

For a square matrix `A` over a normed field, write `R i = ∑ k ∈ univ.erase i, ‖A i k‖` for the
deleted sum of row `i` and `C i = ∑ k ∈ univ.erase i, ‖A k i‖` for the deleted sum of column `i`.
Geršgorin's theorem places every eigenvalue `μ` of `A` in a disc `‖μ - A i i‖ ≤ R i`, and applied
to the transpose, in a disc `‖μ - A i i‖ ≤ C i`. Ostrowski's theorem interpolates between the two:
for every exponent `0 ≤ α ≤ 1`, every eigenvalue lies in a disc
`‖μ - A i i‖ ≤ R i ^ α * C i ^ (1 - α)`, the powers being real powers (`Real.rpow`).

For `α < 1` the theorem follows from the weighted Hölder inequality
`Real.inner_le_weight_mul_Lp_of_nonneg` with exponent `(1 - α)⁻¹`; the endpoint `α = 1` is
Geršgorin's theorem `eigenvalue_mem_ball`, and the endpoint `α = 0` is Geršgorin's theorem for the
transpose of `A`.

## Main results

* `Matrix.exists_norm_sub_diag_le_rpow_mul_rpow`: **Ostrowski's theorem** — for `0 ≤ α ≤ 1` and
  an eigenvalue `μ` of `A`, some index `i` has `‖μ - A i i‖ ≤ R i ^ α * C i ^ (1 - α)`.

## References

* A. Ostrowski, *Über das Nichtverschwinden einer Klasse von Determinanten und die Lokalisierung
  der charakteristischen Wurzeln von Matrizen*, Compositio Math. 9 (1951), 209–226, Satz III.
-/

public section

open Finset

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- Ostrowski's theorem in terms of the Hölder exponent `p = (1 - α)⁻¹`: for `1 ≤ p`, every
eigenvalue `μ` of `A` satisfies `‖μ - A i i‖ ≤ R i ^ (1 - p⁻¹) * C i ^ p⁻¹` for some `i`. -/
private theorem exists_norm_sub_diag_le_rpow_one_sub_inv_mul_rpow_inv {A : Matrix n n K} {μ : K}
    (hμ : μ ∈ spectrum K A) {p : ℝ} (hp : 1 ≤ p) :
    ∃ i, ‖μ - A i i‖ ≤
      (∑ k ∈ univ.erase i, ‖A i k‖) ^ (1 - p⁻¹) * (∑ k ∈ univ.erase i, ‖A k i‖) ^ p⁻¹ := by
  obtain ⟨x, hx0, hx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  by_contra! h
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  -- the weighted column sums `C i * ‖x i‖ ^ p` and the weighted deleted row sums `S i`
  set C : n → ℝ := fun i ↦ ∑ k ∈ univ.erase i, ‖A k i‖
  set S : n → ℝ := fun i ↦ ∑ k ∈ univ.erase i, ‖A i k‖ * ‖x k‖ ^ p
  have hC0 (i : n) : 0 ≤ C i := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS0 (i : n) : 0 ≤ S i := sum_nonneg fun _ _ ↦ by positivity
  -- in a row where `x` does not vanish, the missed disc forces `C i * ‖x i‖ ^ p < S i`
  have hlt (i : n) (hxi : x i ≠ 0) : C i * ‖x i‖ ^ p < S i := by
    by_contra! hle
    have hroot : S i ^ p⁻¹ ≤ C i ^ p⁻¹ * ‖x i‖ := by
      calc S i ^ p⁻¹ ≤ (C i * ‖x i‖ ^ p) ^ p⁻¹ :=
            Real.rpow_le_rpow (hS0 i) hle (inv_nonneg.mpr (zero_le_one.trans hp))
        _ = C i ^ p⁻¹ * ‖x i‖ := by
          rw [Real.mul_rpow (hC0 i) (by positivity), Real.rpow_rpow_inv (norm_nonneg _) hp0]
    have hrow : ‖μ - A i i‖ * ‖x i‖ ≤
        (∑ k ∈ univ.erase i, ‖A i k‖) ^ (1 - p⁻¹) * C i ^ p⁻¹ * ‖x i‖ := by
      calc _ ≤ ∑ k ∈ univ.erase i, ‖A i k‖ * ‖x k‖ := norm_sub_diag_mul_le_of_mulVec_eq_smul hx i
        -- the weighted Hölder inequality with weights `‖A i k‖`
        _ ≤ (∑ k ∈ univ.erase i, ‖A i k‖) ^ (1 - p⁻¹) * S i ^ p⁻¹ :=
          Real.inner_le_weight_mul_Lp_of_nonneg _ hp _ _ (fun _ ↦ norm_nonneg _)
            fun _ ↦ norm_nonneg _
        _ ≤ (∑ k ∈ univ.erase i, ‖A i k‖) ^ (1 - p⁻¹) * (C i ^ p⁻¹ * ‖x i‖) :=
          mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _) _)
        _ = _ := (mul_assoc ..).symm
    exact (h i).not_ge (le_of_mul_le_mul_right hrow (norm_pos_iff.mpr hxi))
  have hle (i : n) : C i * ‖x i‖ ^ p ≤ S i := by
    by_cases hxi : x i = 0
    · simpa [hxi, Real.zero_rpow hp0] using hS0 i
    · exact (hlt i hxi).le
  obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx0
  -- summing over all rows contradicts the exchange of the order of summation
  have hsum : ∑ i, S i = ∑ i, C i * ‖x i‖ ^ p := by
    simp only [S, C, sum_mul]
    exact sum_comm' fun i k ↦ by simp [ne_comm]
  exact (sum_lt_sum (fun i _ ↦ hle i) ⟨i, mem_univ i, hlt i hxi⟩).ne' hsum

/-- **Ostrowski's theorem**: for an exponent `0 ≤ α ≤ 1`, every eigenvalue `μ` of a square matrix
`A` over a normed field lies in some disc `‖μ - A i i‖ ≤ R i ^ α * C i ^ (1 - α)`, where `R i`
and `C i` are the deleted sums of the norms of the entries of row `i` and column `i`. -/
theorem exists_norm_sub_diag_le_rpow_mul_rpow {A : Matrix n n K} {μ : K} (hμ : μ ∈ spectrum K A)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ i, ‖μ - A i i‖ ≤
      (∑ k ∈ univ.erase i, ‖A i k‖) ^ α * (∑ k ∈ univ.erase i, ‖A k i‖) ^ (1 - α) := by
  rcases hα₁.lt_or_eq with hα₁ | rfl
  · have hp : 1 ≤ (1 - α)⁻¹ := one_le_inv₀ (by linarith) |>.mpr (by linarith)
    simpa using exists_norm_sub_diag_le_rpow_one_sub_inv_mul_rpow_inv hμ hp
  · -- the endpoint `α = 1` is Geršgorin's theorem
    have heig : Module.End.HasEigenvalue A.mulVecLin μ := by
      rwa [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_mulVecLin]
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
    refine ⟨i, ?_⟩
    simpa [dist_eq_norm] using hi

end Matrix
