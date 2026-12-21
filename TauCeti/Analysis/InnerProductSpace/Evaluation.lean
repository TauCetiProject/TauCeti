/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.InnerProductSpace.Gram.RowSum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.TangentialPart
import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# Complex combinations of evaluations on a real inner product space

Evaluation at a vector of `V` is an element of `(V →L[ℝ] ℂ) →L[ℝ] ℂ`. Testing a complex
combination of two evaluations against a contraction built from orthogonal directions gives
operator-norm lower bounds. In particular, evaluation at `G` plus `i` times evaluation at `H`
has norm at least `‖G‖ + ‖H‖ - |⟪‖G‖⁻¹ • G, H⟫|`. These estimates compare real and complex
linear combinations of evaluation families. On `ℝⁿ`, the complex combination with real
coefficients `a` of the evaluations at the standard basis vectors is the evaluation at `a`
(`TauCeti.sum_ofReal_smul_apply_single`), so by `ContinuousLinearMap.opNorm_apply_apply_le` it has
norm at most `‖a‖₂`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14 (comparison of real and circular Gaussian sums).
-/

public noncomputable section

open scoped InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The real-linear functional `y ↦ ⟪u, y⟫ - i ⟪v, y⟫` into `ℂ`. -/
private def pairFunctional (u v : V) : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ u) - Complex.I • Complex.ofRealCLM.comp (innerSL ℝ v)

private theorem pairFunctional_apply (u v y : V) :
    pairFunctional u v y = (⟪u, y⟫_ℝ : ℂ) - Complex.I * ⟪v, y⟫_ℝ := by
  simp [pairFunctional]

/-- For orthogonal `u` and `v` of norm at most one, `y ↦ ⟪u, y⟫ - i ⟪v, y⟫` is a contraction. -/
private theorem norm_pairFunctional_le {u v : V} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (huv : ⟪u, v⟫_ℝ = 0) : ‖pairFunctional u v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, pairFunctional_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ‖⟪![u, v] i, ![u, v] j⟫_ℝ‖ ≤ 1 := by
    have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
    intro i
    fin_cases i
    · simpa [Fin.sum_univ_two, huv, real_inner_self_eq_norm_sq] using
        pow_le_one₀ (norm_nonneg u) hu (n := 2)
    · simpa [Fin.sum_univ_two, hvu, real_inner_self_eq_norm_sq] using
        pow_le_one₀ (norm_nonneg v) hv (n := 2)
  have h := sum_norm_inner_sq_le_of_row_le (𝕜 := ℝ) ![u, v] y zero_le_one hrow
  have hre : ((⟪u, y⟫_ℝ : ℂ) - Complex.I * ⟪v, y⟫_ℝ).re = ⟪u, y⟫_ℝ := by simp
  have him : ((⟪u, y⟫_ℝ : ℂ) - Complex.I * ⟪v, y⟫_ℝ).im = -⟪v, y⟫_ℝ := by simp
  rw [hre, him]
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm u y,
    real_inner_comm v y] at h
  nlinarith

/-- **Evaluation at a pair of orthogonal directions.** In `(V →L[ℝ] ℂ) →L[ℝ] ℂ`, the element
`ev G + i ev H` has norm at least `⟪u, G⟫ + ⟪v, H⟫` for orthogonal `u` and `v` of norm at most
one. -/
theorem inner_add_inner_le_norm_apply_add_I_smul_apply {u v : V} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (huv : ⟪u, v⟫_ℝ = 0) (G H : V) :
    ⟪u, G⟫_ℝ + ⟪v, H⟫_ℝ ≤ ‖ContinuousLinearMap.apply ℝ ℂ G +
      Complex.I • ContinuousLinearMap.apply ℝ ℂ H‖ := by
  set f := ContinuousLinearMap.apply ℝ ℂ G + Complex.I • ContinuousLinearMap.apply ℝ ℂ H
  have hval : (f (pairFunctional u v)).re = ⟪u, G⟫_ℝ + ⟪v, H⟫_ℝ := by
    simp [f, pairFunctional_apply]
  calc
    ⟪u, G⟫_ℝ + ⟪v, H⟫_ℝ = (f (pairFunctional u v)).re := hval.symm
    _ ≤ ‖f (pairFunctional u v)‖ := Complex.re_le_norm _
    _ ≤ ‖f‖ * ‖pairFunctional u v‖ := f.le_opNorm _
    _ ≤ ‖f‖ := mul_le_of_le_one_right (norm_nonneg f) (norm_pairFunctional_le hu hv huv)

/-- **The pointwise lower bound.** With `u = G / ‖G‖`, the element `ev G + i ev H` of
`(V →L[ℝ] ℂ) →L[ℝ] ℂ` has norm at least `‖G‖ + ‖H‖ - |⟪u, H⟫|`. -/
theorem norm_add_norm_le_norm_apply_add_I_smul_apply_add_abs_inner (G H : V) :
    ‖G‖ + ‖H‖ ≤ ‖ContinuousLinearMap.apply ℝ ℂ G + Complex.I • ContinuousLinearMap.apply ℝ ℂ H‖ +
      |⟪‖G‖⁻¹ • G, H⟫_ℝ| := by
  set u := ‖G‖⁻¹ • G
  set W := H - ⟪u, H⟫_ℝ • u
  set v := ‖W‖⁻¹ • W
  have hnorm_inv_smul (y : V) : ‖‖y‖⁻¹ • y‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall y)
  have huW : ⟪u, W⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm]
    dsimp only [W, u]
    rw [real_inner_comm H (‖G‖⁻¹ • G), inner_sub_inner_smul_eq_zero, mul_zero]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    rw [real_inner_smul_right, huW, mul_zero]
  have hvH : ⟪v, H⟫_ℝ = ‖W‖ := by
    have hWH : ⟪W, H⟫_ℝ = ⟪W, W⟫_ℝ := by
      calc
        ⟪W, H⟫_ℝ = ⟪W, W + ⟪u, H⟫_ℝ • u⟫_ℝ := by simp [W]
        _ = ⟪W, W⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_comm u W, huW, mul_zero,
            add_zero]
    rw [real_inner_smul_left, hWH, ← real_inner_smul_left, real_inner_inv_norm_smul_self]
  have hW : ‖H‖ ≤ ‖W‖ + |⟪u, H⟫_ℝ| := by
    calc
      ‖H‖ = ‖W + ⟪u, H⟫_ℝ • u‖ := by simp [W]
      _ ≤ ‖W‖ + ‖⟪u, H⟫_ℝ • u‖ := norm_add_le _ _
      _ ≤ ‖W‖ + |⟪u, H⟫_ℝ| := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) (hnorm_inv_smul G)
  have key := inner_add_inner_le_norm_apply_add_I_smul_apply (hnorm_inv_smul G)
    (hnorm_inv_smul W) huv G H
  rw [real_inner_inv_norm_smul_self, hvH] at key
  linarith

/-- In `(ℝⁿ →L[ℝ] ℂ) →L[ℝ] ℂ`, the complex combination with real coefficients `a` of the
evaluations at the standard basis vectors `eᵢ` is the evaluation at `a`. -/
theorem sum_ofReal_smul_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    ∑ i, (a i : ℂ) • ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ)) =
      ContinuousLinearMap.apply ℝ ℂ (WithLp.toLp 2 a) := by
  ext L
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    Complex.real_smul] using congrArg L
      ((EuclideanSpace.basisFun ι ℝ).sum_repr (WithLp.toLp 2 a))

end TauCeti
