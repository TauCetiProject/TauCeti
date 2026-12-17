/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.ConjugateGradient
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Algebra.Polynomial.Div
import TauCeti.Analysis.Matrix.ApproximateInverse
import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient
import TauCeti.Analysis.Matrix.SpectralMeasure.Moments
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Chebyshev iteration and the convergence of conjugate gradients

For a system `A x = b`, `Matrix.chebyshevIterate` corrects the starting vector by applying
a polynomial in `A` to the initial residual. When the residual polynomial has value one at
zero, applying it to the initial error gives the error of the iterate. For a Hermitian
matrix with eigenvalues in `[α, β]` and `0 < α < β`, the polynomial bounds for its scalar
spectral measures give the same error factor in the energy and Euclidean norms
(`Matrix.energyNorm_chebyshevIterate_sub_le`).

The correction belongs to the Krylov space of the initial residual. Thus the conjugate
gradient iterate, which minimizes the energy norm of the error over the same affine space,
inherits the Chebyshev bound. `Matrix.IsCGIterate.energyNorm_sub_le` gives the resulting
geometric estimate, including the case of a single eigenvalue.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003,
  §12.3.2, pp. 397–399 (Chebyshev iteration), Theorem 6.29 and (6.128), pp. 214–215
  (conjugate gradients).
* J. R. Shewchuk, *An Introduction to the Conjugate Gradient Method Without the Agonizing
  Pain*, Edition 1¼, 1994, §9.2, equation (52).
-/

public section

open Polynomial TauCeti
open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Iteration

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The `k`-th Chebyshev iterate for `A x = b` from `x₀` on the interval `[α, β]`.
For the residual polynomial `p`, the correction polynomial is the quotient of `1 - p`
by `X`. The division is exact when `p(0) = 1`. -/
noncomputable def chebyshevIterate (A : Matrix ι ι R) (b : ι → R) (α β : ℝ) (k : ℕ)
    (x₀ : ι → R) : ι → R :=
  x₀ + aeval A ((1 - chebyshevResidual α β k) /ₘ X) *ᵥ (b - A *ᵥ x₀)

/-- The Chebyshev iterate as a polynomial correction to the starting vector. -/
theorem chebyshevIterate_def (A : Matrix ι ι R) (b : ι → R) (α β : ℝ) (k : ℕ) (x₀ : ι → R) :
    chebyshevIterate A b α β k x₀ =
      x₀ + aeval A ((1 - chebyshevResidual α β k) /ₘ X) *ᵥ (b - A *ᵥ x₀) :=
  (rfl)

/-- The zeroth Chebyshev iterate is the starting vector. -/
@[simp]
theorem chebyshevIterate_zero (A : Matrix ι ι R) (b : ι → R) (α β : ℝ) (x₀ : ι → R) :
    chebyshevIterate A b α β 0 x₀ = x₀ := by
  simp [chebyshevIterate_def, chebyshevResidual_def]

/-- Chebyshev iteration leaves a solution fixed. -/
@[simp]
theorem chebyshevIterate_mulVec (A : Matrix ι ι R) (x₀ : ι → R) (α β : ℝ) (k : ℕ) :
    chebyshevIterate A (A *ᵥ x₀) α β k x₀ = x₀ := by
  simp [chebyshevIterate_def]

/-- The error relative to any solution is the normalized residual polynomial applied
to the initial error. No inverse is needed, even for a singular system. -/
theorem chebyshevIterate_sub_of_mulVec_eq {A : Matrix ι ι R} {b y : ι → R} {α β : ℝ} {k : ℕ}
    (hy : A *ᵥ y = b) (hp : (chebyshevResidual α β k).eval 0 = 1) (x₀ : ι → R) :
    chebyshevIterate A b α β k x₀ - y = aeval A (chebyshevResidual α β k) *ᵥ (x₀ - y) := by
  let p := chebyshevResidual α β k
  let q := (1 - p) /ₘ X
  have hroot : IsRoot (1 - p) 0 := by simp only [IsRoot, eval_sub, eval_one, p, hp, sub_self]
  have hq : q * X = 1 - p := by
    rw [mul_comm]
    simpa only [map_zero, sub_zero] using mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hdefect : 1 - aeval A q * A = aeval A p := by
    have hpq : 1 - q * X = p := by rw [hq, sub_sub_cancel]
    simpa only [map_sub, map_one, map_mul, aeval_X] using congrArg (aeval A) hpq
  have h := mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub A (aeval A q) (x := x₀) hy
  rw [hdefect, ← neg_sub x₀ y, mulVec_neg] at h
  rw [chebyshevIterate_def]
  linear_combination (norm := abel) h

end Iteration

/-- The correction at step `k` lies in the `k`-th Krylov space of the initial residual. -/
theorem chebyshevIterate_sub_mem_krylov {R : Type*} [CommRing R] [Algebra ℝ R]
    (A : Matrix ι ι R) (b : ι → R) (α β : ℝ) (k : ℕ) (x₀ : ι → R) :
    chebyshevIterate A b α β k x₀ - x₀ ∈ krylov A (b - A *ᵥ x₀) k := by
  rw [chebyshevIterate_def, add_sub_cancel_left, ← aeval_map_algebraMap R]
  apply aeval_mulVec_mem_krylov
  refine degree_map_le.trans_lt (degree_divByMonic_lt_of_degree_lt monic_X ?_)
  have hdeg : (1 - chebyshevResidual α β k).natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_chebyshevResidual_le α β k))
  apply (degree_le_of_natDegree_le hdeg).trans_lt
  exact WithBot.coe_lt_coe.mpr (by simp [Nat.add_comm])

variable {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} {α β : ℝ}

/-- For a Hermitian matrix with eigenvalues in `[α, β]`, where `0 < α < β`, the Chebyshev
iterate reduces the initial error by a factor of at most `1/T_k((β + α)/(β - α))` in both
the energy norm and the Euclidean norm. -/
theorem energyNorm_chebyshevIterate_sub_le (hA : A.IsHermitian) (hα : 0 < α) (hαβ : α < β)
    (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc α β) (b x₀ : ι → 𝕜) (k : ℕ) :
    energyNorm A (chebyshevIterate A b α β k x₀ - A⁻¹ *ᵥ b) ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ * energyNorm A (x₀ - A⁻¹ *ᵥ b) ∧
      energyNorm 1 (chebyshevIterate A b α β k x₀ - A⁻¹ *ᵥ b) ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ * energyNorm 1 (x₀ - A⁻¹ *ᵥ b) := by
  have hpos := hA.posDef_iff_eigenvalues_pos.mpr fun i ↦ hα.trans_le (hspec i).1
  have hsol := mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det A).mp hpos.isUnit) b
  obtain ⟨-, hp, hbound⟩ := chebyshevResidual_spec hα.le hαβ k
  rw [chebyshevIterate_sub_of_mulVec_eq hsol hp]
  have hs := (hA.support_vectorSpectralMeasure_subset_range_eigenvalues (x₀ - A⁻¹ *ᵥ b)).trans
    (Set.range_subset_iff.mpr hspec)
  constructor
  · rw [energyNorm_def, energyNorm_def]
    exact hpos.posSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le _ fun t ht ↦
      hbound t (hs ht)
  · rw [energyNorm_one, energyNorm_one]
    exact hA.norm_aeval_mulVec_le _ fun t ht ↦ hbound t (hs ht)

/-- **Conjugate gradient convergence bound.** For a Hermitian matrix with spectrum in
`[α, β]` and `0 < α`, the energy norm of the error after `k` steps is at most
`2 ((√κ - 1)/(√κ + 1))^k` times the initial energy error, where `κ = β/α`. -/
theorem IsCGIterate.energyNorm_sub_le (hA : A.IsHermitian) (hα : 0 < α)
    (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc α β) {b x₀ x : ι → 𝕜} {k : ℕ}
    (hx : IsCGIterate A b x₀ k x) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤
      2 * ((√(β / α) - 1) / (√(β / α) + 1)) ^ k * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · simp [energyNorm_def, dotProduct]
  rcases ((hspec i).1.trans (hspec i).2).lt_or_eq with hαβ | rfl
  · have hmin := hx.energyNorm_le (chebyshevIterate_sub_mem_krylov A b α β k x₀)
    exact (hmin.trans (energyNorm_chebyshevIterate_sub_le hA hα hαβ hspec b x₀ k).1).trans
      (mul_le_mul_of_nonneg_right (inv_eval_T_le_two_mul_pow hα hαβ k) (energyNorm_nonneg _ _))
  -- A singleton interval gives at most one atom, hence termination after one step.
  cases k with
  | zero =>
    rw [isCGIterate_zero_iff.mp hx, pow_zero, mul_one, two_mul]
    exact le_add_of_nonneg_right (energyNorm_nonneg _ _)
  | succ k =>
    have hpos := hA.posDef_iff_eigenvalues_pos.mpr fun j ↦ hα.trans_le (hspec j).1
    have hs := (hA.support_vectorSpectralMeasure_subset_range_eigenvalues (b - A *ᵥ x₀)).trans
      (Set.range_subset_iff.mpr hspec)
    rw [Set.Icc_self] at hs
    have hcard := Set.ncard_le_ncard hs
    rw [Set.ncard_singleton] at hcard
    have heq := (hx.eq_inv_mulVec_iff hpos).mpr (hcard.trans (Nat.succ_pos k))
    simp [heq, div_self hα.ne']

end Matrix
