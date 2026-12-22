/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave

/-!
# The comparison bound on a growing plane wave

On the slab `[0, T] × ℝⁿ` let `P u = ∂ₜu - aⁱʲ ∂ᵢ∂ⱼu - bⁱ ∂ᵢu - c u`. For coefficients with
`0 ≤ ξᵀ a ξ`, `tr a ≤ Λ (1 + ‖x‖²)`, `‖b‖ ≤ β (1 + ‖x‖)` and `c ≤ γ` for `0 < t < T`, where
`0 ≤ γ`, a classical solution, bounded above, of `P u ≤ F` with `u(·, 0) ≤ M`, where `0 ≤ M` and
`0 ≤ F`, satisfies `u ≤ exp (γ t) (M + t F)`
(`TauCeti.PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`).
This file tests the bound on the explicit function

`u(t, x) = eᵗ cos ⟪ξ, x⟫`

for the heat operator `P = ∂ₜ - Δ` (`a = 1`, `b = 0`, `c = 0`), for a fixed frequency `ξ`.

* Since `Δ cos ⟪ξ, ·⟫ = -‖ξ‖² cos ⟪ξ, ·⟫`, the function is not a solution of the heat equation:
  `P u = (1 + ‖ξ‖²) u` (`deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner`). On the line,
  with `ξ = 1`, this is `P u = 2 eᵗ cos x`.
* So `P u ≤ F` with `F = (1 + ‖ξ‖²) e^T` on `[0, T] × ℝⁿ`, and `u(·, 0) ≤ 1`, and the comparison
  bound with `γ = 0` gives `u(t, x) ≤ 1 + t (1 + ‖ξ‖²) e^T`
  (`exp_mul_cos_inner_le_one_add_mul`).
* The supremum of `u` over the slab is `e^T`, attained at `(T, 0)`
  (`isGreatest_exp_mul_cos_inner`). The bound is consistent with it:
  `e^T ≤ 1 + T (1 + ‖ξ‖²) e^T` (`exp_le_one_add_mul_mul_exp`).

## Main declarations

All declarations are in the namespace `TauCeti.Examples.ParabolicComparison`.

* `deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner`: `P u = (1 + ‖ξ‖²) u`.
* `exp_mul_cos_inner_le_one_add_mul`: the comparison bound for `u`.
* `isGreatest_exp_mul_cos_inner`: the supremum of `u` on the slab is `e^T`.
* `exp_le_one_add_mul_mul_exp`: the comparison bound at the point where the supremum is attained.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Chapter 2, Section 4.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter 2.
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicComparison

open Set Real InnerProductSpace Laplacian
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι] in
/-- **The heat operator on the growing plane wave.** For `u(t, x) = eᵗ cos ⟪ξ, x⟫` and the heat
operator `P = ∂ₜ - Δ`, written with the coefficient matrix `a = 1`,
`P u = (1 + ‖ξ‖²) u`. -/
theorem deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner (ξ : EuclideanSpace ℝ ι) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    deriv (fun s ↦ exp s * cos ⟪ξ, x⟫) t -
        ∑ i, ∑ j, (1 : Matrix ι ι ℝ) i j *
          fderiv ℝ (fderiv ℝ fun y ↦ exp t * cos ⟪ξ, y⟫) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) =
      (1 + ‖ξ‖ ^ 2) * (exp t * cos ⟪ξ, x⟫) := by
  -- The principal part with `a = 1` is the Laplacian, and `cos ⟪ξ, ·⟫` is a Laplace eigenfunction.
  have hΔ : ∑ i, ∑ j, (1 : Matrix ι ι ℝ) i j *
      fderiv ℝ (fderiv ℝ fun y ↦ exp t * cos ⟪ξ, y⟫) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = -‖ξ‖ ^ 2 * (exp t * cos ⟪ξ, x⟫) := by
    have hfun : (fun y ↦ exp t * cos ⟪ξ, y⟫) = exp t • fun y ↦ cos ⟪ξ, y⟫ := by
      ext
      simp
    have h := laplacian_eq_sum_fderiv_fderiv_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)
      (exp t • fun y ↦ cos ⟪ξ, y⟫) x
    simp only [EuclideanSpace.basisFun_apply] at h
    rw [laplacian_smul (f := fun y ↦ cos ⟪ξ, y⟫) (exp t)
      (contDiff_cos.comp (contDiff_const.inner ℝ contDiff_id)).contDiffAt] at h
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [hfun, ← h, smul_eq_mul, laplacian_cos_inner]
    ring
  rw [hΔ, ((hasDerivAt_exp t).mul_const (cos ⟪ξ, x⟫)).deriv]
  ring

/-- **The comparison bound for the growing plane wave.** For `T ≥ 0`, the comparison bound with
`γ = 0`, `M = 1` and `F = (1 + ‖ξ‖²) e^T` gives `eᵗ cos ⟪ξ, x⟫ ≤ 1 + t (1 + ‖ξ‖²) e^T` on
`[0, T] × ℝⁿ`. -/
theorem exp_mul_cos_inner_le_one_add_mul (ξ : EuclideanSpace ℝ ι) {T : ℝ} :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x : EuclideanSpace ℝ ι,
      exp t * cos ⟪ξ, x⟫ ≤ 1 + t * ((1 + ‖ξ‖ ^ 2) * exp T) := by
  have hu : ∀ t x, exp t * cos ⟪ξ, x⟫ ≤ exp t := fun t x ↦
    mul_le_of_le_one_right (exp_pos t).le (cos_le_one _)
  classical
  intro t ht x
  have h := PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
    (u := fun t x ↦ exp t * cos ⟪ξ, x⟫) (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ 0)
    (Lam := Fintype.card ι) (β := 0) (γ := 0) (T := T) (M := 1) (F := (1 + ‖ξ‖ ^ 2) * exp T)
    (fun _ _ _ v ↦ ?_) (fun _ _ x ↦ ?_) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl) le_rfl
    zero_le_one (by positivity) (by fun_prop : Continuous _).continuousOn
    ⟨exp T, ?_⟩ (fun _ _ _ ↦
      (contDiff_const.mul (contDiff_cos.comp (contDiff_const.inner ℝ contDiff_id))).contDiffAt)
    (fun _ _ _ ↦ by fun_prop) (fun s hs y ↦ ?_) (fun y ↦ by simpa using cos_le_one _) ht x
  · simpa using h
  · simp
  · rw [Matrix.trace_one]
    nlinarith [sq_nonneg ‖x‖, (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  · rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
    exact (hu s y).trans (exp_le_exp.2 hs.2)
  · have hP := deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner ξ s y
    have hle : (1 + ‖ξ‖ ^ 2) * (exp s * cos ⟪ξ, y⟫) ≤ (1 + ‖ξ‖ ^ 2) * exp T :=
      mul_le_mul_of_nonneg_left ((hu s y).trans (exp_le_exp.2 hs.2.le)) (by positivity)
    simp only [ContinuousLinearMap.map_zero, zero_mul, add_zero]
    linarith

/-- **The supremum of the growing plane wave.** For `T ≥ 0`, the largest value of
`eᵗ cos ⟪ξ, x⟫` on `[0, T] × ℝⁿ` is `e^T`, attained at `(T, 0)`. -/
theorem isGreatest_exp_mul_cos_inner (ξ : EuclideanSpace ℝ ι) {T : ℝ} (hT : 0 ≤ T) :
    IsGreatest ((fun p : ℝ × EuclideanSpace ℝ ι ↦ exp p.1 * cos ⟪ξ, p.2⟫) '' Icc 0 T ×ˢ univ)
      (exp T) := by
  refine ⟨⟨(T, 0), ⟨⟨hT, le_rfl⟩, mem_univ _⟩, by simp⟩, ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
  exact (mul_le_of_le_one_right (exp_pos t).le (cos_le_one _)).trans (exp_le_exp.2 ht.2)

/-- **The comparison bound is consistent with the supremum.** For `T ≥ 0`, evaluating the
comparison bound `exp_mul_cos_inner_le_one_add_mul` at `(T, 0)`, where the growing plane wave
attains its supremum `e^T`, gives `e^T ≤ 1 + T (1 + ‖ξ‖²) e^T`. -/
theorem exp_le_one_add_mul_mul_exp (ξ : EuclideanSpace ℝ ι) {T : ℝ} (hT : 0 ≤ T) :
    exp T ≤ 1 + T * ((1 + ‖ξ‖ ^ 2) * exp T) := by
  simpa using exp_mul_cos_inner_le_one_add_mul ξ ⟨hT, le_rfl⟩ 0

end TauCeti.Examples.ParabolicComparison
