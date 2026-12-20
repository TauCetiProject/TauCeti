/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.MatrixFunction.CircleIntegral
public import TauCeti.Analysis.Normed.Ring.StableSequence
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal

/-!
# Approximation bounds for matrix functions

If a scalar function `f` is replaced by an approximation `g`, such as a polynomial or a rational
function, how far is `g(A)` from `f(A)`? This file bounds `‖f(A) - g(A)‖` in the spectral norm of
matrices by `f - g` in three ways.

* On a circle around the spectrum of `A`, by the integral of `|f - g|` times the norm of the
  resolvent `(z I - A)⁻¹`. This needs `f` and `g` holomorphic inside the circle.
* For a diagonalizable matrix `A = Z diag(d) Z⁻¹`, by the condition number `‖Z‖ ‖Z⁻¹‖` times the
  largest `|f - g|` at the diagonal entries `d i`.
* For a normal matrix `‖f(A) - g(A)‖` is equal to the largest `|f - g|` on the spectrum.

The last two are statements on primary matrix functions (`TauCeti.primaryFunction`), where `f` and
`g` are given by jets on the spectrum; only their values enter. Suprema over an empty index type or
an empty spectrum are `0`, which is right for matrices without entries.

## Main results

* `Matrix.norm_matrixFunction_sub_le`: the resolvent bound on a circle, from the Cauchy integral
  formula `Matrix.matrixFunction_eq_smul_circleIntegral` of
  `TauCeti.Analysis.Matrix.MatrixFunction.CircleIntegral`.
* `TauCeti.norm_primaryFunction_sub_le_of_diagonal`: the bound for diagonalizable matrices.
* `TauCeti.norm_primaryFunction_sub_eq_of_isStarNormal`,
  `TauCeti.norm_primaryFunction_sub_le_of_isStarNormal`: the case of normal matrices.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015, Theorem 14.10,
  p. 359, and Theorem 14.13, p. 361.
-/

public section

open Matrix Complex Metric
open scoped Real Matrix.Norms.L2Operator

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The resolvent bound on a circle -/

/-- **The resolvent bound on a circle.** Let `f` and `g` be holomorphic on a disc and continuous on
its closure, and let the spectrum of `A` lie in the disc. Then `‖f(A) - g(A)‖` is at most `(2π)⁻¹`
times the integral of `|f - g| ‖(z I - A)⁻¹‖` over the boundary circle with respect to arc length,
in the spectral norm. -/
theorem _root_.Matrix.norm_matrixFunction_sub_le (A : Matrix n n ℂ) {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hg : DiffContOnCl ℂ g (ball c R))
    (hA : spectrum ℂ A ⊆ ball c R) :
    ‖matrixFunction f A - matrixFunction g A‖ ≤ (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π), ‖f (circleMap c R θ) - g (circleMap c R θ)‖ *
        ‖(circleMap c R θ • (1 : Matrix n n ℂ) - A)⁻¹‖ * |R| := by
  have hnorm : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by simp [abs_of_pos Real.pi_pos]
  rw [A.matrixFunction_eq_smul_circleIntegral hf hA, A.matrixFunction_eq_smul_circleIntegral hg hA,
    ← smul_sub, ← circleIntegral.integral_sub
      (A.circleIntegrable_smul_inv_smul_one_sub_of_spectrum_subset_ball hf hA)
      (A.circleIntegrable_smul_inv_smul_one_sub_of_spectrum_subset_ball hg hA), norm_smul, hnorm]
  gcongr
  rw [circleIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq
    (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  simp only [← sub_smul, norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one]
  ring

/-! ### Diagonalizable and normal matrices -/

/-- **The bound for diagonalizable matrices.** If `A = Z diag(d) Z⁻¹`, then `‖f(A) - g(A)‖` is at
most the condition number of `Z` times the largest `|f(d i) - g(d i)|`, in the spectral norm. Here
`f` and `g` are given by the jets `jet` and `jet'`, of which only the values enter. -/
theorem norm_primaryFunction_sub_le_of_diagonal {𝕜 : Type*} [RCLike 𝕜] {A Z : Matrix n n 𝕜}
    {d : n → 𝕜} (hZ : IsUnit Z) (hA : A = Z * diagonal d * Z⁻¹) (jet jet' : 𝕜 → ℕ → 𝕜) :
    ‖primaryFunction A jet - primaryFunction A jet'‖ ≤
      conditionNumber Z * ⨆ i, ‖jet (d i) 0 - jet' (d i) 0‖ := by
  have hD : ‖diagonal fun i ↦ jet (d i) 0 - jet' (d i) 0‖ ≤ ⨆ i, ‖jet (d i) 0 - jet' (d i) 0‖ :=
    l2_opNorm_diagonal_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      (le_ciSup (Set.finite_range _).bddAbove)
  calc ‖primaryFunction A jet - primaryFunction A jet'‖
      = ‖Z * diagonal (fun i ↦ jet (d i) 0 - jet' (d i) 0) * Z⁻¹‖ := by
        rw [primaryFunction_sub_eq_conj_diagonal hZ hA]
    _ ≤ ‖Z‖ * (⨆ i, ‖jet (d i) 0 - jet' (d i) 0‖) * ‖Z⁻¹‖ :=
        norm_mul_le_of_le (norm_mul_le_of_le le_rfl hD) le_rfl
    _ = conditionNumber Z * ⨆ i, ‖jet (d i) 0 - jet' (d i) 0‖ := by
        rw [conditionNumber_def, nonsing_inv_eq_ringInverse]
        ring

/-- **Normal matrices.** For a normal matrix `A`, `‖f(A) - g(A)‖` in the spectral norm is the
largest `|f(μ) - g(μ)|` over the eigenvalues `μ` of `A`. Here `f` and `g` are given by the jets
`jet` and `jet'`, of which only the values enter. -/
theorem norm_primaryFunction_sub_eq_of_isStarNormal {A : Matrix n n ℂ} (hA : IsStarNormal A)
    (jet jet' : ℂ → ℕ → ℂ) :
    ‖primaryFunction A jet - primaryFunction A jet'‖ =
      ⨆ μ : spectrum ℂ A, ‖jet μ 0 - jet' μ 0‖ := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hUinv : U⁻¹ = star U := inv_eq_left_inv (mem_unitaryGroup_iff'.1 hU)
  have hUunit : IsUnit U := (Unitary.toUnits ⟨U, hU⟩).isUnit
  have hdet := (isUnit_iff_isUnit_det U).1 hUunit
  have hAd : A = U * diagonal d * U⁻¹ := by
    simp only [← hd, ← hUinv, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one,
      mul_nonsing_inv_cancel_left _ _ hdet]
  have hspec : spectrum ℂ A = Set.range d := by
    rw [← spectrum_diagonal d, ← hd]
    exact (Unitary.spectrum_star_left_conjugate (U := ⟨U, hU⟩)).symm
  rw [primaryFunction_sub_eq_conj_diagonal hUunit hAd, hUinv,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU), CStarRing.norm_mem_unitary_mul _ hU]
  have hfin : Finite (spectrum ℂ A) := A.finite_spectrum.to_subtype
  refine le_antisymm (l2_opNorm_diagonal_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_)
    (Real.iSup_le (fun μ ↦ ?_) (norm_nonneg _))
  · exact le_ciSup (f := fun μ : spectrum ℂ A ↦ ‖jet μ 0 - jet' μ 0‖)
      (Set.finite_range _).bddAbove ⟨d i, hspec ▸ Set.mem_range_self i⟩
  · obtain ⟨i, hi⟩ : (μ : ℂ) ∈ Set.range d := hspec ▸ μ.property
    rw [← hi, l2_opNorm_diagonal]
    exact norm_le_pi_norm (fun i ↦ jet (d i) 0 - jet' (d i) 0) i

/-- For a normal matrix `A`, `‖f(A) - g(A)‖` is at most the largest `|f(μ) - g(μ)|` over the
eigenvalues `μ` of `A`: the bound for diagonalizable matrices without the condition number. -/
theorem norm_primaryFunction_sub_le_of_isStarNormal {A : Matrix n n ℂ} (hA : IsStarNormal A)
    (jet jet' : ℂ → ℕ → ℂ) :
    ‖primaryFunction A jet - primaryFunction A jet'‖ ≤
      ⨆ μ : spectrum ℂ A, ‖jet μ 0 - jet' μ 0‖ :=
  (norm_primaryFunction_sub_eq_of_isStarNormal hA jet jet').le

end TauCeti
