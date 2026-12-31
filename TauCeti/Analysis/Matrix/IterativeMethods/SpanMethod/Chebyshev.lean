/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.SpanMethod
public import TauCeti.Analysis.Matrix.IterativeMethods.Chebyshev
import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient.LowerBound
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Sharp Chebyshev bound for first-order span methods

Fix a step count `k` and a positive spectral interval `[α, β]`. On each quadratic with
Hessian spectrum in this interval, minimize the relative energy error at step `k` over
all first-order span methods from a given initial point. Even allowing the method to
depend on the entire problem, the largest such minimum is exactly
`1 / T_k((β + α) / (β - α))`.

* `Matrix.exists_posDef_isLeast_energyNorm_sub_isSpanFirstOrder` gives a single quadratic
  in dimension `k + 1` on which the lower bound holds simultaneously for every span method,
  including gradient descent with arbitrary step sizes and heavy ball. Chebyshev iteration
  and conjugate gradients reach the same point at step `k` on this system.
* `TauCeti.isGreatest_isLeast_energyNorm_sub_isSpanFirstOrder` gives the sharp relative
  error over all finite dimensions. It excludes starts at the solution.

The span condition is Nesterov's Assumption 2.1.4 in *Lectures on Convex Optimization*
(2nd ed., 2018). The extremal systems come from
`Matrix.exists_posDef_forall_isCGIterate_energyNorm_eq`.
-/

public section

open Matrix Polynomial TauCeti WithLp
open scoped Gradient RealInnerProductSpace

variable {α β : ℝ}

/-- On one system of size `k + 1` the Chebyshev iterate from zero is the conjugate gradient
iterate at step `k`, and the Chebyshev bound is the minimum energy error over span methods
for every objective with gradient `y ↦ A y - b`. -/
theorem Matrix.exists_posDef_isLeast_energyNorm_sub_isSpanFirstOrder
    (hα : 0 < α) (hαβ : α < β) (k : ℕ) :
    ∃ (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.PosDef) (b : Fin (k + 1) → ℝ),
      (∀ i, hA.isHermitian.eigenvalues i ∈ Set.Icc α β) ∧ b ≠ 0 ∧
      IsCGIterate A b 0 k (chebyshevIterate A b α β k 0) ∧
      ∀ f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ,
        (∀ y, ∇ f y = toEuclideanCLM (𝕜 := ℝ) A y - toLp 2 b) →
        IsLeast {e | ∃ z, IsSpanFirstOrder f z ∧ ofLp (z 0) = 0 ∧
          energyNorm A (ofLp (z k) - A⁻¹ *ᵥ b) = e}
          (((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ * energyNorm A (A⁻¹ *ᵥ b)) := by
  obtain ⟨A, hA, b, hs, hb, hlower, heq, -⟩ :=
    exists_posDef_forall_isCGIterate_energyNorm_eq hα hαβ k
  have hc : IsCGIterate A b 0 k (chebyshevIterate A b α β k 0) := by
    refine isCGIterate_def.mpr ⟨chebyshevIterate_sub_mem_krylov .., fun y hy ↦ ?_⟩
    have hu := (hA.isHermitian.energyNorm_chebyshevIterate_sub_le hα hαβ hs b 0 k).1
    rw [zero_sub, energyNorm_neg] at hu
    exact hu.trans (hlower y (by simpa using hy))
  refine ⟨A, hA, b, hs, hb, hc, fun f hf ↦ ?_⟩
  rw [← heq _ hc]
  exact hc.isLeast_energyNorm_sub_isSpanFirstOrder hA hf

/-- **Sharp Chebyshev factor for span methods.** Maximize over systems of every finite
size with spectrum in `[α, β]` and nonzero initial error, after minimizing the relative energy
error over all span methods on the corresponding quadratic. Both extrema are attained. -/
theorem TauCeti.isGreatest_isLeast_energyNorm_sub_isSpanFirstOrder
    (hα : 0 < α) (hαβ : α < β) (k : ℕ) :
    IsGreatest {r : ℝ | ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
        (b x₀ : Fin n → ℝ), (∀ i, hA.eigenvalues i ∈ Set.Icc α β) ∧ x₀ ≠ A⁻¹ *ᵥ b ∧
        IsLeast {e | ∃ z, IsSpanFirstOrder
          (fun y ↦ ⟪toEuclideanCLM (𝕜 := ℝ) A y, y⟫ / 2 - ⟪toLp 2 b, y⟫) z ∧
          ofLp (z 0) = x₀ ∧
          energyNorm A (ofLp (z k) - A⁻¹ *ᵥ b) = e}
          (r * energyNorm A (x₀ - A⁻¹ *ᵥ b))}
      ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ := by
  have hsymm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
      (toEuclideanCLM (𝕜 := ℝ) B).toLinearMap.IsSymmetric := by
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    exact isSymmetric_toEuclideanLin_iff.mpr hB
  constructor
  · obtain ⟨A, hA, b, hs, hb, -, hleast⟩ :=
      exists_posDef_isLeast_energyNorm_sub_isSpanFirstOrder hα hαβ k
    have hn : A⁻¹ *ᵥ b ≠ 0 := by
      intro h
      have he := mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det A).mp hA.isUnit) b
      exact hb (by rw [← he, h, mulVec_zero])
    refine ⟨k + 1, A, hA.isHermitian, b, 0, hs, Ne.symm hn, ?_⟩
    have hf := (hsymm hA.isHermitian).gradient_inner_apply_self_div_two_sub_inner (toLp 2 b)
    rw [zero_sub, energyNorm_neg]
    exact hleast _ hf
  · rintro r ⟨n, A, hA, b, x₀, hs, hn, hr⟩
    have hp := hA.posDef_of_le_eigenvalues hα fun i ↦ (hs i).1
    obtain ⟨x, hx, -⟩ := existsUnique_isCGIterate hp b x₀ k
    have hm := hx.isLeast_energyNorm_sub_isSpanFirstOrder hp
      ((hsymm hA).gradient_inner_apply_self_div_two_sub_inner (toLp 2 b))
    have hpos := (energyNorm_nonneg A (x₀ - A⁻¹ *ᵥ b)).lt_of_ne'
      (hp.energyNorm_eq_zero_iff.not.mpr (sub_ne_zero.mpr hn))
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = energyNorm A (x - A⁻¹ *ᵥ b) := hr.unique hm
      _ ≤ energyNorm A (chebyshevIterate A b α β k x₀ - A⁻¹ *ᵥ b) :=
        hx.energyNorm_le (chebyshevIterate_sub_mem_krylov ..)
      _ ≤ _ := (hA.energyNorm_chebyshevIterate_sub_le hα hαβ hs b x₀ k).1
