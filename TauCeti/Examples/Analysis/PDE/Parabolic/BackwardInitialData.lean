/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward
public import TauCeti.Analysis.PDE.Parabolic.Holder.HeatEquation
import TauCeti.Analysis.Holder.Trigonometric

/-!
# The backward heat equation with initial data is ill-posed in parabolic Hölder spaces

On the slab `E × [0, T]`, `T > 0`, of a nontrivial finite-dimensional real inner product space,
the backward heat operator `P_back u = ∂ₜu + Δu` maps `C_b^{2+α,1+α/2}` to `C_b^{α,α/2}`
(`TauCeti.ParabolicC2HolderSpace.backwardParabolicOperatorL` with the Laplacian as second-order
coefficient). Prescribing its *terminal* value gives a well-posed problem: by time reversal it is
the Cauchy problem of the forward heat equation, and on `ℝⁿ` the terminal-data map
`u ↦ (P_back u, u(·, T))` is an isomorphism
(`TauCeti.ParabolicC2HolderSpace.euclideanTerminalDataCLE`). This file shows that prescribing the
*initial* value instead gives an ill-posed problem.

The plane waves `u_ξ(x, t) = exp (t ‖ξ‖²) cos ⟪ξ, x⟫` solve `∂ₜu + Δu = 0` and lie in
`C_b^{2+α,1+α/2}(E × [0, T])` (`exists_coe_eq_exp_mul_cos_inner`), with
initial datum `cos ⟪ξ, ·⟫`. The `C_b^{2,α}` norm of the datum grows at most like `‖ξ‖³`
(`TauCeti.CkHolderSpace.norm_le_of_coe_eq_cos_inner`), while the supremum of `u_ξ` is
`exp (T ‖ξ‖²)`. On the line with `ξ = k` these are the solutions `exp (k² t) cos (k x)`. Hence:

* no a priori estimate `‖u‖ ≤ C (‖P_back u‖_{α,par} + ‖u(·, 0)‖_{2,α})` holds on
  `C_b^{2+α,1+α/2}(E × [0, T])`
  (`not_exists_forall_norm_le_mul_norm_backwardParabolicOperatorL_add_norm_spatialTrace`), in
  contrast with the Schauder estimate of the forward problem
  (`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL`);
* in particular the initial-data map `u ↦ (P_back u, u(·, 0))` is not an isomorphism of Banach
  spaces (`not_isInvertible_backwardParabolicOperatorL_prod_spatialTraceL`), in contrast with the
  initial-data map of the forward heat equation (`TauCeti.isInvertible_heatInitialDataL`).

Nontriviality of `E` is necessary: on a zero-dimensional space `Δ = 0`, so `P_back u = ∂ₜu`, and
`u` is controlled by its initial value and its time derivative.

## Main declarations

All declarations are in the namespace `TauCeti.Examples.ParabolicBackwardInitialData`.

* `exists_coe_eq_exp_mul_cos_inner`: the plane wave
  `exp (t ‖ξ‖²) cos ⟪ξ, x⟫` as a solution of the backward heat equation in `C_b^{2+α,1+α/2}`.
* `not_exists_forall_norm_le_mul_norm_backwardParabolicOperatorL_add_norm_spatialTrace`: there is
  no a priori estimate in terms of the initial datum.
* `not_isInvertible_backwardParabolicOperatorL_prod_spatialTraceL`: the initial-data map of the
  backward heat operator is not invertible.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 4
  (the heat equation in parabolic Hölder spaces).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §2.3 (the backward heat
  equation).
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicBackwardInitialData

open Real Set ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal RealInnerProductSpace

attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {α T : ℝ≥0} {hT : (0 : ℝ) < T}

/-- **Plane wave solutions of the backward heat equation.** For `α ≤ 1`, `T > 0` and `ξ ∈ E`, the
map `u(x, t) = exp (t ‖ξ‖²) cos ⟪ξ, x⟫` lies in `C_b^{2+α,1+α/2}(E × [0, T])`, solves the
backward heat equation `∂ₜu + Δu = 0` on the closed slab, and has initial datum
`cos ⟪ξ, ·⟫`. -/
theorem exists_coe_eq_exp_mul_cos_inner (hT : (0 : ℝ) < T) (hα : α ≤ 1) (ξ : E) :
    ∃ u : ParabolicC2HolderSpace α E ℝ hT,
      (∀ p, u p = exp ((p : ParabolicSpaceTime E).time * ‖ξ‖ ^ 2) *
        cos ⟪ξ, (p : ParabolicSpaceTime E).space⟫) ∧
      backwardParabolicOperatorL hα (HolderSpace.const traceL) 0 0 u = 0 ∧
      ∀ x, u.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ x = cos ⟪ξ, x⟫ := by
  -- `u` is `exp (T ‖ξ‖²)` times the time reversal about `T` of the forward heat flow `v` of
  -- `cos ⟪ξ, ·⟫`, which is `exp (-t ‖ξ‖²) cos ⟪ξ, x⟫`. The heat flow is an integral, so `E`
  -- carries its Borel σ-algebra.
  borelize E
  obtain ⟨g, hg⟩ := CkHolderSpace.exists_coe_eq_cos_inner (k := 2) hα ξ
  set v := heatCauchyPotentialL (α := α) (F := ℝ) hT le_rfl g
  have ha : (0 : ℝ) = T - T := (sub_self _).symm
  have hb : (T : ℝ) = T - 0 := (sub_zero _).symm
  set u : ParabolicC2HolderSpace α E ℝ hT :=
    exp (T * ‖ξ‖ ^ 2) • timeReverseLIE (T : ℝ) ha hb v
  have hu : ∀ p, u p = exp ((p : ParabolicSpaceTime E).time * ‖ξ‖ ^ 2) *
      cos ⟪ξ, (p : ParabolicSpaceTime E).space⟫ := fun p ↦ by
    have hp := (mem_slab.1 p.property).2
    simp only [u, ParabolicC2HolderSpace.smul_apply, timeReverseLIE_apply, v,
      heatCauchyPotentialL_apply, hg, coe_slabTimeReverse, time_timeReverse, space_timeReverse,
      smul_eq_mul]
    rw [heatCauchyPotential_cos_inner ξ (sub_nonneg.2 hp), ← mul_assoc, ← exp_add]
    ring_nf
  -- `v` solves the forward heat equation `∂ₜv = Δv` at every point of the closed slab.
  have hv : ∀ q, timeDerivL v q = traceL (spatialSecondFDerivL v q) := fun q ↦ by
    have h := congrArg (· q) (show (heatInitialDataL hα hT v).1 = 0 by
      ext p
      rw [heatInitialDataL_fst_apply, timeDerivL_heatCauchyPotentialL_eq_laplacian, sub_self,
        HolderSpace.zero_apply])
    simpa [heatInitialDataL_eq_initialDataL, sub_eq_zero] using h
  refine ⟨u, hu, ?_, fun x ↦ ?_⟩
  · ext p
    simp [u, hv]
  · simp [hu]

variable [Nontrivial E]

/-- **No a priori estimate in terms of the initial datum.** On a nontrivial `E` and for `α ≤ 1`,
`T > 0`, there is no constant `C` with
`‖u‖ ≤ C (‖∂ₜu + Δu‖_{α,par} + ‖u(·, 0)‖_{2,α})` for every `u ∈ C_b^{2+α,1+α/2}(E × [0, T])`: the
plane wave `exp (t ‖ξ‖²) cos ⟪ξ, x⟫` has `∂ₜu + Δu = 0`, an initial datum of norm at most
`5 ‖ξ‖³` for `‖ξ‖ ≥ 1`, and the value `exp (T ‖ξ‖²)` at `(0, T)`. -/
theorem not_exists_forall_norm_le_mul_norm_backwardParabolicOperatorL_add_norm_spatialTrace
    (hα : α ≤ 1) :
    ¬ ∃ C : ℝ, ∀ u : ParabolicC2HolderSpace α E ℝ hT,
      ‖u‖ ≤ C * (‖backwardParabolicOperatorL hα (HolderSpace.const traceL) 0 0 u‖ +
        ‖u.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩‖) := by
  rintro ⟨C, hC⟩
  -- A frequency `s ≥ 1` with `T² s = 10 max C 0 + T²`, so that `T² s / 2 > 5 max C 0`.
  set C' := max C 0
  set s : ℝ := 10 * C' / T ^ 2 + 1
  have hC' : 0 ≤ C' := le_max_right _ _
  have hs : 1 ≤ s := le_add_of_nonneg_left (by positivity)
  have hTs : (T : ℝ) ^ 2 * s = 10 * C' + T ^ 2 := by
    simp only [s]
    field_simp
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨u, hu, hP, h0⟩ := exists_coe_eq_exp_mul_cos_inner hT hα (s • e)
  have hξ : ‖s • e‖ = s := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
  -- The initial datum has norm at most `5 s³`.
  have hg : ‖u.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩‖ ≤ 5 * s ^ 3 := by
    have h := CkHolderSpace.norm_le_of_coe_eq_cos_inner hα (funext h0)
    rw [hξ, max_eq_right hs] at h
    norm_num at h
    exact h
  -- The supremum of `u` is at least its value `exp (T s²)` at `(0, T)`.
  have hu' : exp (T * s ^ 2) ≤ ‖u‖ := by
    have h := (valueL u).norm_coe_le_norm (slabMk 0 ⟨T, right_mem_Icc.2 hT.le⟩)
    rw [hu, space_slabMk, time_slabMk, inner_zero_right, cos_zero, mul_one, hξ,
      Real.norm_of_nonneg (exp_pos _).le] at h
    exact h.trans (norm_valueL_le u)
  have hle := hu'.trans (hC u)
  rw [hP, norm_zero, zero_add] at hle
  have hup : exp (T * s ^ 2) ≤ C' * (5 * s ^ 3) := hle.trans <|
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hg hC')
  -- But `exp (T s²) ≥ (T s²)² / 2 = s³ (T² s) / 2 = s³ (5 max C 0 + T² / 2)`.
  have hexp := Real.quadratic_le_exp_of_nonneg (x := T * s ^ 2) (by positivity)
  have hsq : (T * s ^ 2 : ℝ) ^ 2 / 2 = s ^ 3 * (5 * C' + T ^ 2 / 2) := by
    rw [show (T * s ^ 2 : ℝ) ^ 2 / 2 = s ^ 3 * (T ^ 2 * s) / 2 by ring, hTs]
    ring
  have hpos : 0 < s ^ 3 * (T ^ 2 / 2 : ℝ) := by positivity
  nlinarith [sq_nonneg (T * s ^ 2 : ℝ), mul_nonneg (zero_le_one.trans hs) hT.le]

/-- **The initial-data map of the backward heat operator is not invertible.** On a nontrivial `E`
and for `α ≤ 1`, `T > 0`, the bounded linear map `u ↦ (∂ₜu + Δu, u(·, 0))` from
`C_b^{2+α,1+α/2}(E × [0, T])` to `C_b^{α,α/2} × C_b^{2,α}` is not an isomorphism of Banach spaces:
its inverse would give the estimate that
`not_exists_forall_norm_le_mul_norm_backwardParabolicOperatorL_add_norm_spatialTrace` rules out. -/
theorem not_isInvertible_backwardParabolicOperatorL_prod_spatialTraceL (hα : α ≤ 1) :
    ¬ ((backwardParabolicOperatorL (ht := hT) (E := E) (F := ℝ) hα (HolderSpace.const traceL)
      0 0).prod (spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩)).IsInvertible := by
  rintro ⟨e, he⟩
  refine not_exists_forall_norm_le_mul_norm_backwardParabolicOperatorL_add_norm_spatialTrace
    (E := E) (hT := hT) hα ⟨‖e.symm.toContinuousLinearMap‖, fun u ↦ ?_⟩
  have h := e.symm.toContinuousLinearMap.le_opNorm (e u)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← ContinuousLinearEquiv.coe_coe, he, ContinuousLinearMap.prod_apply, Prod.norm_def,
    spatialTraceL_apply]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

end TauCeti.Examples.ParabolicBackwardInitialData
