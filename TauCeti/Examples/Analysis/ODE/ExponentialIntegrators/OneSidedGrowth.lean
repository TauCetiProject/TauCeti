/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.PropagatorFamily
public import TauCeti.Examples.Analysis.ODE.Propagator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Examples of one-sided growth bounds

The nilpotent Jordan block `A = [[0, 1], [0, 0]]` on `ℝ²` has spectrum `{0}`, but
`‖exp (2 • A)‖ = 1 + √2`. Thus the largest real part of an eigenvalue cannot replace the
quadratic form bound in `ContinuousLinearMap.norm_exp_smul_le_of_inner_le`. The quadratic
form gives rate `1/2` and hence the valid upper bound `exp 1` at time `2`.

In contrast, an oscillating skew part of a time-dependent matrix does not affect the
quadratic form. The last example gives a contractive propagator by this cancellation.
-/

public section

open NormedSpace Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Examples.ExponentialIntegrators

open TauCeti.ExponentialIntegrators TauCeti.Examples.Propagator

/-- Negative scalar multiples of the identity satisfy the one-sided bound with rate zero,
independently of the size of the scalar. -/
theorem inner_neg_smul_one_nonpos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ℝ} (hK : 0 ≤ K) (v : H) : ⟪((-K) • (1 : H →L[ℝ] H)) v, v⟫ ≤ 0 := by
  rw [smul_apply, one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hK) (sq_nonneg _)

/-! ### Transient amplification by a nilpotent Jordan block -/

private theorem opA_sq : opA ^ 2 = 0 := by
  rw [opA, ← map_pow, sq, ← map_zero (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The nilpotent Jordan block has only zero in its spectrum. -/
theorem spectrum_opA : spectrum ℝ opA = {0} := by
  refine Set.Subset.antisymm (fun r hr ↦ ?_) (Set.singleton_subset_iff.2 ?_)
  · have h := spectrum.pow_mem_pow opA 2 hr
    simpa [opA_sq, spectrum.zero_eq] using h
  · exact spectrum.zero_mem ℝ (IsNilpotent.not_isUnit ⟨2, opA_sq⟩)

/-- The quadratic form of the Jordan block gives a growth rate of `1/2`. -/
theorem hasGrowthBound_exp_smul_opA :
    HasGrowthBound (fun t s ↦ exp ((t - s) • opA)) 1 (1 / 2) := by
  refine hasGrowthBound_iff.2 fun s t hst ↦ ?_
  rw [one_mul]
  refine opA.norm_exp_smul_le_of_inner_le (fun v ↦ ?_) (sub_nonneg.2 hst)
  rw [real_inner_comm, opA, inner_toEuclideanCLM, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  nlinarith [sq_nonneg (v 0 - v 1)]

/-- The shear `exp (2 • A)` has Euclidean operator norm `1 + √2`. -/
theorem norm_exp_two_smul_opA : ‖exp ((2 : ℝ) • opA)‖ = 1 + Real.sqrt 2 := by
  let c := 1 + Real.sqrt 2
  have hc : 0 < c := by unfold c; positivity
  have hc₂ : c ^ 2 - 2 * c - 1 = 0 := by
    unfold c
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hA : opA * opA = 0 := by rw [← sq, opA_sq]
  have he : exp ((2 : ℝ) • opA) = 1 + (2 : ℝ) • opA := by
    simpa using propagator_const_eq_one_add_of_mul_self_eq_zero hA 2 0
  rw [he]
  -- Completing the square gives an upper bound and identifies a maximizing direction.
  have gap (v : EuclideanSpace ℝ (Fin 2)) :
      c * ((c * ‖v‖) ^ 2 - ‖(1 + (2 : ℝ) • opA) v‖ ^ 2) = 2 * (c * v 0 - v 1) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [opA, smul_apply, vecHead, vecTail, Fin.sum_univ_two]
    linear_combination ((v 0) ^ 2 * c + (v 1) ^ 2 * (c + 2)) * hc₂
  refine ContinuousLinearMap.opNorm_eq_of_bounds hc.le (fun v ↦ ?_) (fun N _ hN ↦ ?_)
  · refine le_of_sq_le_sq (sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hc).mp ?_))
      (mul_nonneg hc.le (norm_nonneg _))
    rw [gap]
    positivity
  · let v : EuclideanSpace ℝ (Fin 2) := !₂[1, c]
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ by
      simpa [v] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    have heq := gap v
    rw [show c * v 0 - v 1 = 0 by simp [v], zero_pow two_ne_zero, mul_zero] at heq
    have he := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hc.ne')
    exact le_of_mul_le_mul_right ((le_of_sq_le_sq he.le (norm_nonneg _)).trans (hN v)) hv

/-- The spectral rate zero would predict contractivity, which fails already at time `2`. -/
theorem not_hasGrowthBound_exp_smul_opA_zero :
    ¬ HasGrowthBound (fun t s ↦ exp ((t - s) • opA)) 1 0 := by
  intro h
  apply (by positivity : 0 < Real.sqrt 2).not_ge
  simpa [norm_exp_two_smul_opA] using h.norm_le (show (0 : ℝ) ≤ 2 by norm_num)

/-! ### A time-dependent dissipative system -/

/-- The skew terms `±5 cos t` cancel in the quadratic form, so the propagator is contractive. -/
theorem hasGrowthBound_propagator_oscillating :
    HasGrowthBound (propagator fun t ↦ toEuclideanCLM (𝕜 := ℝ)
      !![-3, 5 * Real.cos t; -5 * Real.cos t, -1 + Real.sin t]) 1 0 := by
  refine Continuous.hasGrowthBound_propagator_of_inner_le ?_ fun t v ↦ ?_
  · refine continuous_toEuclideanCLM.comp (continuous_matrix fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val_zero, cons_val_one,
        cons_val_fin_one] <;> fun_prop
  · rw [real_inner_comm, inner_toEuclideanCLM]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), mul_le_mul_of_nonneg_right (Real.sin_le_one t) (sq_nonneg (v 1))]

end TauCeti.Examples.ExponentialIntegrators
