/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.DysonBrownianMotion.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Nonautonomous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Globally Lipschitz chamber truncations of Dyson Brownian motion

Shifting by a continuous additive forcing path `w : ℝ≥0 → Fin n → ℝ` reduces the `ε`-truncated
Dyson integral equation to the globally Lipschitz nonautonomous ODE
`Z' s = truncatedDysonDrift ε n (Z s + w s.toNNReal)`, solved globally on `ℝ` by
`ODE.nonautonomousSolution`. Adding `w` back produces the global `ε`-truncated trajectory
`truncatedDysonPath`.

This file constructs `truncatedDysonPath` and develops its finite-horizon integral-equation
uniqueness, Grönwall stability in `(x, w)`, causal congruence in the driving path, global `ℓ²`
energy identity and contraction, consistency across cutoffs before chamber exit, localization of
`IsDysonPath`, and deterministic and almost-sure construction of global Dyson trajectories from
non-colliding chamber truncations.

## Main declarations

* `TauCeti.Probability.truncatedDysonPath`: global `ε`-truncated trajectory driven by continuous
  `w`.
* `TauCeti.Probability.truncatedDysonPath_eq_integral` and
  `TauCeti.Probability.eq_truncatedDysonPath_of_eq_integral`: integral equation and finite-horizon
  uniqueness.
* `TauCeti.Probability.dist_truncatedDysonPath_le` and
  `TauCeti.Probability.truncatedDysonPath_eq_of_eqOn`: Grönwall stability and causal congruence.
* `TauCeti.Probability.sum_truncatedDysonPath_sub_sq_eq` and
  `TauCeti.Probability.sum_truncatedDysonPath_sub_sq_le`: global `ℓ²` energy identity and
  contraction.
* `TauCeti.Probability.truncatedDysonPath_eq_of_le_sub`,
  `TauCeti.Probability.IsDysonPath.eq_truncatedDysonPath_of_le_sub`, and
  `TauCeti.Probability.isDysonPath_of_forall_exists_truncatedDysonPath`: cutoff consistency and
  localization between truncated and genuine Dyson trajectories.
* `TauCeti.Probability.exists_isDysonPath_of_forall_exists_le_truncatedDysonPath_sub` and
  `TauCeti.Probability.exists_isDysonSolution_of_ae_le_truncatedDysonPath_sub`: pasting
  non-exiting truncations into a global Dyson trajectory and an `IsDysonSolution`.

* `TauCeti.Probability.IsDysonPath.sqrt_sum_sub_truncatedDysonPath_sq_le`: the distance between a
  Dyson trajectory and its truncation is bounded by the integrated drift error.
* `TauCeti.Probability.IsDysonPath.intervalIntegrable_sum_abs_dysonDrift_sub` and
  `TauCeti.Probability.IsDysonPath.tendsto_integral_sum_abs_dysonDrift_sub`: the drift error is
  integrable, and its integral tends to zero with the cutoff.
* `TauCeti.Probability.IsDysonPath.tendstoLocallyUniformly_truncatedDysonPath` gives locally
  uniform convergence, even for coincident starts.
* `TauCeti.Probability.IsDysonPath.eq_dysonSolutionMap`: a Dyson trajectory is the value of
  `dysonSolutionMap` at its driving path.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.3.1.
* L. C. G. Rogers, Z. Shi, *Interacting Brownian particles and the Wigner law*, Probab. Theory
  Related Fields 95 (1993), 555–570.
* E. Cépa, D. Lépingle, *Diffusing particles with electrostatic repulsion*, Probab. Theory Related
  Fields 107 (1997), 429–449.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace TauCeti.Probability

private noncomputable def shiftedTruncatedField (ε : ℝ) (n : ℕ) (w : ℝ≥0 → Fin n → ℝ)
    (s : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  truncatedDysonDrift ε n (z + w s.toNNReal)

private theorem continuous_shiftedTruncatedField {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {w : ℝ≥0 → Fin n → ℝ} (hw : Continuous w) (z : Fin n → ℝ) :
    Continuous fun s : ℝ ↦ shiftedTruncatedField ε n w s z :=
  (continuous_truncatedDysonDrift hε n).comp
    (continuous_const.add (hw.comp continuous_real_toNNReal))

private theorem lipschitzWith_shiftedTruncatedField {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (w : ℝ≥0 → Fin n → ℝ) (s : ℝ) :
    LipschitzWith (2 * ε⁻¹ ^ 2).toNNReal (shiftedTruncatedField ε n w s) :=
  LipschitzWith.of_dist_le_mul fun y z ↦ by
    simpa [shiftedTruncatedField, dist_add_right] using
      (lipschitzWith_truncatedDysonDrift hε n).dist_le_mul (y + w s.toNNReal) (z + w s.toNNReal)

private noncomputable def shiftedTruncatedCurve {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : Fin n → ℝ)
    (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w) : ℝ → Fin n → ℝ :=
  ODE.nonautonomousSolution (shiftedTruncatedField ε n w)
    (continuous_shiftedTruncatedField hε n hw) (lipschitzWith_shiftedTruncatedField hε n w) 0 x

@[simp]
private theorem shiftedTruncatedCurve_zero {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : Fin n → ℝ)
    (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w) : shiftedTruncatedCurve hε n x w hw 0 = x :=
  ODE.nonautonomousSolution_self _ _ _ 0 x

private theorem continuous_shiftedTruncatedCurve {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : Fin n → ℝ)
    (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w) :
    Continuous (shiftedTruncatedCurve hε n x w hw) :=
  ODE.continuous_nonautonomousSolution_apply _ _ _ 0 x

private theorem hasDerivAt_shiftedTruncatedCurve {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : Fin n → ℝ)
    (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w) (r : ℝ) :
    HasDerivAt (shiftedTruncatedCurve hε n x w hw)
      (shiftedTruncatedField ε n w r (shiftedTruncatedCurve hε n x w hw r)) r :=
  ODE.hasDerivAt_nonautonomousSolution _ _ _ 0 x r

section Basic

variable {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : Fin n → ℝ) (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w)

/-- **Global `ε`-truncated Dyson trajectory** started at `x` and driven by a continuous path `w`.
Defined on `[0, ∞)` by solving `Z' s = truncatedDysonDrift ε n (Z s + w s.toNNReal)` globally via
`ODE.nonautonomousSolution` and setting `X_ε t = Z t + w t`. -/
noncomputable def truncatedDysonPath (t : ℝ≥0) : Fin n → ℝ :=
  shiftedTruncatedCurve hε n x w hw t + w t

/-- `truncatedDysonPath` is continuous on `[0, ∞)`. -/
theorem continuous_truncatedDysonPath : Continuous (truncatedDysonPath hε n x w hw) :=
  ((continuous_shiftedTruncatedCurve hε n x w hw).comp NNReal.continuous_coe).add hw

/-- Value of `truncatedDysonPath` at time `0`. -/
@[simp]
theorem truncatedDysonPath_eval_zero : truncatedDysonPath hε n x w hw 0 = x + w 0 := by
  simp [truncatedDysonPath]

/-- After subtracting the continuous forcing, the truncated trajectory has the prescribed drift
as its derivative on the nonnegative half-line, including the right derivative at zero. -/
theorem hasDerivWithinAt_truncatedDysonPath_sub (r : ℝ) (hr : 0 ≤ r) :
    HasDerivWithinAt
      (fun s : ℝ ↦ truncatedDysonPath hε n x w hw s.toNNReal - w s.toNNReal)
      (truncatedDysonDrift ε n (truncatedDysonPath hε n x w hw r.toNNReal)) (Ici 0) r := by
  have heq (s : ℝ) (hs : 0 ≤ s) :
      truncatedDysonPath hε n x w hw s.toNNReal - w s.toNNReal =
        shiftedTruncatedCurve hε n x w hw s := by
    simp [truncatedDysonPath, Real.coe_toNNReal s hs]
  have hd := hasDerivAt_shiftedTruncatedCurve hε n x w hw r
  have hfield : shiftedTruncatedField ε n w r (shiftedTruncatedCurve hε n x w hw r) =
      truncatedDysonDrift ε n (truncatedDysonPath hε n x w hw r.toNNReal) := by
    simp [shiftedTruncatedField, truncatedDysonPath, Real.coe_toNNReal r hr]
  rw [hfield] at hd
  exact hd.hasDerivWithinAt.congr (fun s hs ↦ heq s hs) (heq r hr)

/-- **Integral equation of `truncatedDysonPath`.** Every coordinate satisfies the `ε`-truncated
Dyson integral equation driven by `w`. -/
theorem truncatedDysonPath_eq_integral (t : ℝ≥0) (i : Fin n) :
    truncatedDysonPath hε n x w hw t i =
      x i + w t i +
        ∫ s in (0 : ℝ)..t,
          truncatedDysonDrift ε n (truncatedDysonPath hε n x w hw s.toNNReal) i := by
  have hZ : shiftedTruncatedCurve hε n x w hw t =
      x + ∫ s in (0 : ℝ)..t,
        shiftedTruncatedField ε n w s (shiftedTruncatedCurve hε n x w hw s) := by
    rw [shiftedTruncatedCurve]
    exact ODE.nonautonomousSolution_eq_integral _ _ _ 0 x t
  have hcont : Continuous fun s : ℝ ↦
      shiftedTruncatedField ε n w s (shiftedTruncatedCurve hε n x w hw s) :=
    (continuous_truncatedDysonDrift hε n).comp
      ((continuous_shiftedTruncatedCurve hε n x w hw).add (hw.comp continuous_real_toNNReal))
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 t)
  simp only [ContinuousLinearMap.proj_apply] at hproj
  have hZ_i : shiftedTruncatedCurve hε n x w hw t i =
      x i + (∫ s in (0 : ℝ)..t,
        shiftedTruncatedField ε n w s (shiftedTruncatedCurve hε n x w hw s)) i := by
    simpa only [Pi.add_apply] using congrFun hZ i
  have hcongr : ∫ s in (0 : ℝ)..t,
        shiftedTruncatedField ε n w s (shiftedTruncatedCurve hε n x w hw s) i =
      ∫ s in (0 : ℝ)..t, truncatedDysonDrift ε n (truncatedDysonPath hε n x w hw s.toNNReal) i :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      simp only [shiftedTruncatedField, truncatedDysonPath, Real.coe_toNNReal s hs.1]
  rw [truncatedDysonPath, Pi.add_apply, hZ_i, ← hproj, hcongr]; ring

private theorem intervalIntegrable_truncatedDysonDrift_truncatedDysonPath (t : ℝ≥0) (i : Fin n) :
    IntervalIntegrable
      (fun s : ℝ ↦ truncatedDysonDrift ε n (truncatedDysonPath hε n x w hw s.toNNReal) i)
      volume 0 t :=
  ((continuous_apply i).comp ((continuous_truncatedDysonDrift hε n).comp
    ((continuous_truncatedDysonPath hε n x w hw).comp
      continuous_real_toNNReal))).intervalIntegrable 0 t

/-- Center-of-mass conservation for `truncatedDysonPath`. -/
@[simp]
theorem sum_truncatedDysonPath (t : ℝ≥0) :
    ∑ i : Fin n, truncatedDysonPath hε n x w hw t i = (∑ i : Fin n, x i) + ∑ i : Fin n, w t i := by
  simp_rw [truncatedDysonPath_eq_integral hε n x w hw t, Finset.sum_add_distrib]
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦
    intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n x w hw t i]
  simp [sum_truncatedDysonDrift_eq_zero]

end Basic

/-- For at most one particle (`n ≤ 1`), the `ε`-truncated drift vanishes and `truncatedDysonPath`
reduces to `t ↦ x + w t`. -/
theorem truncatedDysonPath_of_le_one {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : n ≤ 1)
    (x : Fin n → ℝ) (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w) (t : ℝ≥0) :
    truncatedDysonPath hε n x w hw t = x + w t := by
  ext i
  rw [truncatedDysonPath_eq_integral hε n x w hw t i]
  simp [truncatedDysonDrift_of_le_one ε hn]

/-- For a single particle (`n = 1`), `truncatedDysonPath` equals `x + w t`. -/
@[simp]
theorem truncatedDysonPath_one {ε : ℝ} (hε : 0 < ε) (x : Fin 1 → ℝ)
    (w : ℝ≥0 → Fin 1 → ℝ) (hw : Continuous w) (t : ℝ≥0) :
    truncatedDysonPath hε 1 x w hw t = x + w t :=
  truncatedDysonPath_of_le_one hε le_rfl x w hw t

/-- **Finite-horizon uniqueness of `truncatedDysonPath`.** Any trajectory `Y` that is continuous on
`[0, T]` and satisfies the `ε`-truncated Dyson integral equation on `[0, T]` coincides with
`truncatedDysonPath hε n x w hw` on `[0, T]`. -/
theorem eq_truncatedDysonPath_of_eq_integral {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    {x : Fin n → ℝ} {w Y : ℝ≥0 → Fin n → ℝ} (hw : Continuous w) {T : ℝ≥0}
    (hY : ContinuousOn Y (Iic T))
    (heq : ∀ u ≤ T, ∀ i : Fin n,
      Y u i = x i + w u i + ∫ s in (0 : ℝ)..u, truncatedDysonDrift ε n (Y s.toNNReal) i)
    {t : ℝ≥0} (ht : t ≤ T) : Y t = truncatedDysonPath hε n x w hw t := by
  let g : ℝ → Fin n → ℝ := fun s ↦ truncatedDysonDrift ε n (Y (min s.toNNReal T))
  have hg_cont : Continuous g :=
    (continuous_truncatedDysonDrift hε n).comp
      (hY.comp_continuous (continuous_real_toNNReal.min continuous_const) fun _ ↦ min_le_right _ _)
  let Z : ℝ → Fin n → ℝ := fun r ↦ x + ∫ s in (0 : ℝ)..r, g s
  have hZ_deriv (r : ℝ) : HasDerivAt Z (g r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (μ := volume) 0 r)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add x
  have hZY (u : ℝ≥0) (hu : u ≤ T) : Z u + w u = Y u := by
    ext i
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := volume) 0 u)
    simp only [ContinuousLinearMap.proj_apply] at hproj
    have hcongr : ∫ s in (0 : ℝ)..u, g s i =
        ∫ s in (0 : ℝ)..u, truncatedDysonDrift ε n (Y s.toNNReal) i :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le u.coe_nonneg] at hs
        simp only [g, min_eq_left ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hu)]
    dsimp only [Z, Pi.add_apply]; rw [← hproj, hcongr, heq u hu i]; ring
  have hZ_ode : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt Z (shiftedTruncatedField ε n w r (Z r)) (Icc (0 : ℝ) T) r := fun r hr ↦ by
    have hr_le : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hZr : Z r + w r.toNNReal = Y r.toNNReal := by
      simpa only [Real.coe_toNNReal r hr.1] using hZY r.toNNReal hr_le
    have hfield : shiftedTruncatedField ε n w r (Z r) = g r := by
      simp only [g, shiftedTruncatedField, min_eq_left hr_le, hZr]
    rw [hfield]
    exact (hZ_deriv r).hasDerivWithinAt
  have hZ0 : Z 0 = x := by simp [Z]
  have hEqOn : EqOn Z (shiftedTruncatedCurve hε n x w hw) (Icc (0 : ℝ) T) := by
    rw [shiftedTruncatedCurve, ← hZ0]
    exact ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt (shiftedTruncatedField ε n w)
      (continuous_shiftedTruncatedField hε n hw) (lipschitzWith_shiftedTruncatedField hε n w)
      ordConnected_Icc ⟨le_rfl, T.coe_nonneg⟩ hZ_ode
  rw [← hZY t ht, truncatedDysonPath, hEqOn ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩]

/-- **Grönwall stability of `truncatedDysonPath` in `(x, w)` on `[0, T]`.** Perturbing the initial
state from `x₁` to `x₂` and the driving path on `[0, T]` by at most `δ` in supremum distance
perturbs `truncatedDysonPath` at time `t ≤ T` by at most `(dist x₁ x₂ + δ) * exp (2 ε⁻² t)`. -/
theorem dist_truncatedDysonPath_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x₁ x₂ : Fin n → ℝ)
    {w₁ w₂ : ℝ≥0 → Fin n → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) {T : ℝ≥0} {δ : ℝ}
    (hw : ∀ s ≤ T, dist (w₁ s) (w₂ s) ≤ δ) {t : ℝ≥0} (ht : t ≤ T) :
    dist (truncatedDysonPath hε n x₁ w₁ hw₁ t) (truncatedDysonPath hε n x₂ w₂ hw₂ t) ≤
      (dist x₁ x₂ + δ) * Real.exp (2 * ε⁻¹ ^ 2 * (t : ℝ)) := by
  let Z₁ := shiftedTruncatedCurve hε n x₁ w₁ hw₁
  let Z₂ := shiftedTruncatedCurve hε n x₂ w₂ hw₂
  set K : ℝ := 2 * ε⁻¹ ^ 2
  have hK : 0 < K := by positivity
  have hZ_le := norm_le_gronwallBound_of_norm_deriv_right_le (a := (0 : ℝ)) (b := T) (K := K)
    (δ := dist x₁ x₂) (ε := K * δ) (f := fun r ↦ Z₁ r - Z₂ r)
    (f' := fun r ↦ shiftedTruncatedField ε n w₁ r (Z₁ r) - shiftedTruncatedField ε n w₂ r (Z₂ r))
    ((continuous_shiftedTruncatedCurve hε n x₁ w₁ hw₁).sub
      (continuous_shiftedTruncatedCurve hε n x₂ w₂ hw₂)).continuousOn
    (fun r _ ↦ ((hasDerivAt_shiftedTruncatedCurve hε n x₁ w₁ hw₁ r).sub
      (hasDerivAt_shiftedTruncatedCurve hε n x₂ w₂ hw₂ r)).hasDerivWithinAt)
    (by simp [Z₁, Z₂, dist_eq_norm])
    fun r hr ↦ by
      have hlip := (lipschitzWith_truncatedDysonDrift hε n).dist_le_mul
        (Z₁ r + w₁ r.toNNReal) (Z₂ r + w₂ r.toNNReal)
      rw [Real.coe_toNNReal (2 * ε⁻¹ ^ 2) hK.le] at hlip
      calc ‖shiftedTruncatedField ε n w₁ r (Z₁ r) - shiftedTruncatedField ε n w₂ r (Z₂ r)‖
          ≤ K * dist (Z₁ r + w₁ r.toNNReal) (Z₂ r + w₂ r.toNNReal) := by
            simpa only [shiftedTruncatedField, dist_eq_norm] using hlip
        _ ≤ K * (‖Z₁ r - Z₂ r‖ + δ) := mul_le_mul_of_nonneg_left ((dist_add_add_le _ _ _ _).trans
            (by rw [dist_eq_norm]
                exact add_le_add_right (hw r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2.le)) _))
            hK.le
        _ = K * ‖Z₁ r - Z₂ r‖ + K * δ := mul_add _ _ _
  have hZt := hZ_le t ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
  rw [gronwallBound_of_K_ne_0 hK.ne', sub_zero, mul_div_cancel_left₀ δ hK.ne'] at hZt
  rw [truncatedDysonPath, truncatedDysonPath]
  calc dist (Z₁ t + w₁ t) (Z₂ t + w₂ t)
      ≤ dist (Z₁ t) (Z₂ t) + dist (w₁ t) (w₂ t) := dist_add_add_le _ _ _ _
    _ ≤ (dist x₁ x₂ * Real.exp (K * (t : ℝ)) + δ * (Real.exp (K * (t : ℝ)) - 1)) + δ := by
        rw [dist_eq_norm]; exact add_le_add hZt (hw t ht)
    _ = (dist x₁ x₂ + δ) * Real.exp (K * (t : ℝ)) := by ring

/-- **Causal congruence of `truncatedDysonPath` in the driving path.** Two continuous driving paths
that agree on `[0, T]` generate identical `ε`-truncated trajectories on `[0, T]`. -/
theorem truncatedDysonPath_eq_of_eqOn {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : Fin n → ℝ)
    {w₁ w₂ : ℝ≥0 → Fin n → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) {T : ℝ≥0}
    (hw : EqOn w₁ w₂ (Iic T)) {t : ℝ≥0} (ht : t ≤ T) :
    truncatedDysonPath hε n x w₁ hw₁ t = truncatedDysonPath hε n x w₂ hw₂ t := by
  have h := dist_truncatedDysonPath_le hε n x x hw₁ hw₂ (δ := 0) (fun s hs ↦ by simp [hw hs]) ht
  rw [dist_self, add_zero, zero_mul] at h
  exact dist_le_zero.1 h

private theorem truncatedDysonPath_eq_integral_of_mem_uIcc {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (x : Fin n → ℝ) (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w) {s t : ℝ≥0} {r : ℝ}
    (hr : r ∈ uIcc (s : ℝ) t) (i : Fin n) :
    truncatedDysonPath hε n x w hw r.toNNReal i =
      x i + w r.toNNReal i +
        ∫ u in (0 : ℝ)..r,
          truncatedDysonDrift ε n (truncatedDysonPath hε n x w hw u.toNNReal) i := by
  simpa only [Real.coe_toNNReal r ((le_min s.coe_nonneg t.coe_nonneg).trans hr.1)] using
    truncatedDysonPath_eq_integral hε n x w hw r.toNNReal i

/-- **Global `ℓ²` energy identity for `truncatedDysonPath`.** For any initial configurations
`x, y : Fin n → ℝ` and times `s, t : ℝ≥0`, the change in squared Euclidean distance between the
`ε`-truncated trajectories from `x` and `y` equals twice the integrated truncated-drift difference
pairing over `s..t`. -/
theorem sum_truncatedDysonPath_sub_sq_eq {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x y : Fin n → ℝ)
    (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w) (s t : ℝ≥0) :
    (∑ i : Fin n,
        (truncatedDysonPath hε n x w hw t i - truncatedDysonPath hε n y w hw t i) ^ 2) -
      ∑ i : Fin n,
        (truncatedDysonPath hε n x w hw s i - truncatedDysonPath hε n y w hw s i) ^ 2 =
      2 * ∫ r in (s : ℝ)..t, ∑ i : Fin n,
        (truncatedDysonDrift ε n (truncatedDysonPath hε n x w hw r.toNNReal) i -
          truncatedDysonDrift ε n (truncatedDysonPath hε n y w hw r.toNNReal) i) *
          (truncatedDysonPath hε n x w hw r.toNNReal i -
            truncatedDysonPath hε n y w hw r.toNNReal i) := by
  simpa only [Real.toNNReal_coe] using
    TauCeti.intervalIntegral.sum_sub_sq_eq_of_eq_add_integral (Finset.univ : Finset (Fin n))
      (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n x w hw s i)
      (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n x w hw t i)
      (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n y w hw s i)
      (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n y w hw t i)
      (fun _ hr i _ ↦ truncatedDysonPath_eq_integral_of_mem_uIcc hε n x w hw hr i)
      (fun _ hr i _ ↦ truncatedDysonPath_eq_integral_of_mem_uIcc hε n y w hw hr i)

/-- **Global `ℓ²` contraction for `truncatedDysonPath`.** Holds for arbitrary initial configurations
`x, y : Fin n → ℝ` without any chamber restriction. -/
theorem sum_truncatedDysonPath_sub_sq_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x y : Fin n → ℝ)
    (w : ℝ≥0 → Fin n → ℝ) (hw : Continuous w) {s t : ℝ≥0} (hst : s ≤ t) :
    ∑ i : Fin n,
        (truncatedDysonPath hε n x w hw t i - truncatedDysonPath hε n y w hw t i) ^ 2 ≤
      ∑ i : Fin n,
        (truncatedDysonPath hε n x w hw s i - truncatedDysonPath hε n y w hw s i) ^ 2 := by
  simpa only [Real.toNNReal_coe] using
    TauCeti.intervalIntegral.sum_sub_sq_le_of_eq_add_integral (Finset.univ : Finset (Fin n))
      (NNReal.coe_le_coe.2 hst)
      (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n x w hw s i)
      (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n x w hw t i)
      (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n y w hw s i)
      (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_truncatedDysonPath hε n y w hw t i)
      (fun _ hr i _ ↦ truncatedDysonPath_eq_integral_of_mem_uIcc hε n x w hw hr i)
      (fun _ hr i _ ↦ truncatedDysonPath_eq_integral_of_mem_uIcc hε n y w hw hr i)
      fun _ _ ↦ sum_truncatedDysonDrift_sub_mul_sub_nonpos hε n _ _

/-- **Consistency of chamber truncations before exit.** If `truncatedDysonPath hε₁ n x w hw` stays
inside `{z | ∀ i < j, max ε₁ ε₂ ≤ z i - z j}` on `(0, T)`, then the `ε₁`- and `ε₂`-truncated paths
coincide on `[0, T]` (including at the hitting endpoint `t = T`). -/
theorem truncatedDysonPath_eq_of_le_sub {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {n : ℕ}
    {x : Fin n → ℝ} {w : ℝ≥0 → Fin n → ℝ} (hw : Continuous w) {T : ℝ≥0}
    (hgap : ∀ s, 0 < s → s < T → ∀ i j : Fin n, i < j →
      max ε₁ ε₂ ≤ truncatedDysonPath hε₁ n x w hw s i - truncatedDysonPath hε₁ n x w hw s j)
    {t : ℝ≥0} (ht : t ≤ T) :
    truncatedDysonPath hε₁ n x w hw t = truncatedDysonPath hε₂ n x w hw t := by
  refine eq_truncatedDysonPath_of_eq_integral hε₂ hw
    (continuous_truncatedDysonPath hε₁ n x w hw).continuousOn (fun u hu i ↦ ?_) ht
  rw [truncatedDysonPath_eq_integral hε₁ n x w hw u i]
  refine congrArg _ (intervalIntegral.integral_congr_Ioo_of_le u.coe_nonneg fun s hs ↦ ?_)
  have hs_lt : s.toNNReal < T :=
    (Real.toNNReal_lt_iff_lt_coe hs.1.le).2 (hs.2.trans_le (NNReal.coe_le_coe.2 hu))
  have hs_pos : 0 < s.toNNReal := Real.toNNReal_pos.2 hs.1
  rw [truncatedDysonDrift_eq_dysonDrift fun j k hjk ↦
      (le_max_left _ _).trans (hgap s.toNNReal hs_pos hs_lt j k hjk),
    truncatedDysonDrift_eq_dysonDrift fun j k hjk ↦
      (le_max_right _ _).trans (hgap s.toNNReal hs_pos hs_lt j k hjk)]

/-- **Localization of `IsDysonPath` to `truncatedDysonPath`.** Any Dyson trajectory `X` whose
ordered gaps remain at least `ε > 0` on `(0, T)` coincides on `[0, T]` with
`truncatedDysonPath hε n x w hX.continuous_driving` (including at the hitting endpoint `t = T`). -/
theorem IsDysonPath.eq_truncatedDysonPath_of_le_sub {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    {x : Fin n → ℝ} {w X : ℝ≥0 → Fin n → ℝ} (hX : IsDysonPath n x w X)
    {T : ℝ≥0} (hgap : ∀ s, 0 < s → s < T → ∀ i j : Fin n, i < j → ε ≤ X s i - X s j)
    {t : ℝ≥0} (ht : t ≤ T) :
    X t = truncatedDysonPath hε n x w hX.continuous_driving t := by
  refine eq_truncatedDysonPath_of_eq_integral hε hX.continuous_driving
    hX.continuous.continuousOn (fun u hu i ↦ ?_) ht
  rw [hX.eq_integral u i]
  refine congrArg _ (intervalIntegral.integral_congr_Ioo_of_le u.coe_nonneg fun s hs ↦ ?_)
  have hs_lt : s.toNNReal < T :=
    (Real.toNNReal_lt_iff_lt_coe hs.1.le).2 (hs.2.trans_le (NNReal.coe_le_coe.2 hu))
  exact (congrFun (truncatedDysonDrift_eq_dysonDrift
    (hgap s.toNNReal (Real.toNNReal_pos.2 hs.1) hs_lt)) i).symm

/-- **Constructing a Dyson trajectory from non-colliding chamber truncations.** If for every
horizon `T : ℝ≥0` there exists `ε > 0` such that `X` agrees on `[0, T]` with
`truncatedDysonPath hε n x w hw` and keeps ordered gaps at least `ε` on `[0, T]`, then `X` is a
global `IsDysonPath`. -/
theorem isDysonPath_of_forall_exists_truncatedDysonPath {n : ℕ} {x : Fin n → ℝ}
    {w X : ℝ≥0 → Fin n → ℝ} (hw : Continuous w)
    (hloc : ∀ T : ℝ≥0, ∃ (ε : ℝ) (hε : 0 < ε),
      (∀ t ≤ T, X t = truncatedDysonPath hε n x w hw t) ∧
      ∀ t ≤ T, ∀ i j : Fin n, i < j → ε ≤ X t i - X t j) :
    IsDysonPath n x w X := by
  have hcont_X : Continuous X := continuous_iff_continuousAt.2 fun t ↦ by
    obtain ⟨ε, hε, hEq, _⟩ := hloc (t + 1)
    refine (continuous_truncatedDysonPath hε n x w hw).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
    exact (hEq s hs.le).symm
  refine
    { continuous := hcont_X
      strictAnti := fun t _ i j hij ↦ by
        obtain ⟨ε, hε, _, hgap⟩ := hloc t; linarith [hgap t le_rfl i j hij]
      intervalIntegrable := fun t i ↦ ?_
      eq_integral := fun t i ↦ ?_ }
  · obtain ⟨ε, hε, _, hgap⟩ := hloc t
    refine ContinuousOn.intervalIntegrable (μ := volume) ?_
    rw [uIcc_of_le t.coe_nonneg]
    refine continuousOn_finsetSum _ fun j hj ↦
      ((((continuous_apply i).comp hcont_X).comp continuous_real_toNNReal).sub
        (((continuous_apply j).comp hcont_X).comp continuous_real_toNNReal)).continuousOn.inv₀
        fun s hs h0 ↦ ?_
    dsimp only [Pi.sub_apply, Function.comp_apply] at h0
    have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj).symm with hij | hji
    · linarith [hgap s.toNNReal hs_le i j hij]
    · linarith [hgap s.toNNReal hs_le j i hji]
  · obtain ⟨ε, hε, hEq, hgap⟩ := hloc t
    rw [hEq t le_rfl, truncatedDysonPath_eq_integral hε n x w hw t i]
    refine congrArg _ (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    rw [← hEq s.toNNReal hs_le, truncatedDysonDrift_eq_dysonDrift (hgap s.toNNReal hs_le)]

/-- **Pasting non-exiting truncations into a global Dyson trajectory.** If for every horizon
`T : ℝ≥0` some `ε > 0` keeps `truncatedDysonPath hε n x w hw` inside the `ε`-chamber on `[0, T]`,
then these truncations paste into a global `IsDysonPath n x w X`, which agrees on `[0, T]` with
every truncation that stays inside its own chamber at positive times before `T`. -/
theorem exists_isDysonPath_of_forall_exists_le_truncatedDysonPath_sub {n : ℕ}
    {x : Fin n → ℝ} {w : ℝ≥0 → Fin n → ℝ} (hw : Continuous w)
    (hch : ∀ T : ℝ≥0, ∃ (ε : ℝ) (hε : 0 < ε), ∀ t ≤ T, ∀ i j : Fin n, i < j →
      ε ≤ truncatedDysonPath hε n x w hw t i - truncatedDysonPath hε n x w hw t j) :
    ∃ X : ℝ≥0 → Fin n → ℝ, IsDysonPath n x w X ∧
      ∀ (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε),
        (∀ s, 0 < s → s < T → ∀ i j : Fin n, i < j →
          ε ≤ truncatedDysonPath hε n x w hw s i - truncatedDysonPath hε n x w hw s j) →
        ∀ t ≤ T, X t = truncatedDysonPath hε n x w hw t := by
  choose εT hεT hchT using hch
  let X : ℝ≥0 → Fin n → ℝ := fun t ↦ truncatedDysonPath (hεT t) n x w hw t
  have hcompat : ∀ (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε),
      (∀ s, 0 < s → s < T → ∀ i j : Fin n, i < j →
        ε ≤ truncatedDysonPath hε n x w hw s i - truncatedDysonPath hε n x w hw s j) →
      ∀ t ≤ T, X t = truncatedDysonPath hε n x w hw t := by
    intro T ε hε hεch t ht
    have hm : 0 < min ε (εT t) := lt_min hε (hεT t)
    have h₁ := truncatedDysonPath_eq_of_le_sub (hεT t) hm hw (T := t)
      (fun s _ hs i j hij ↦ (max_eq_left (min_le_right ε (εT t))).trans_le
        (hchT t s hs.le i j hij)) le_rfl
    have h₂ := truncatedDysonPath_eq_of_le_sub hε hm hw
      (fun s hs₀ hs i j hij ↦ (max_eq_left (min_le_left ε (εT t))).trans_le
        (hεch s hs₀ hs i j hij)) ht
    exact h₁.trans h₂.symm
  refine ⟨X, isDysonPath_of_forall_exists_truncatedDysonPath hw fun T ↦
    ⟨εT T, hεT T, hcompat T (hεT T) (fun s _ hs ↦ hchT T s hs.le), fun t ht i j hij ↦ ?_⟩,
    hcompat⟩
  rw [hcompat T (hεT T) (fun s _ hs ↦ hchT T s hs.le) t ht]
  exact hchT T t ht i j hij

/-- **Almost-sure pasting into an `IsDysonSolution`.** If `B` has almost surely continuous paths
and, almost surely, every horizon `[0, T]` admits a cutoff `ε > 0` whose truncated trajectory stays
in the `ε`-chamber on `[0, T]`, then some process `X` is an `IsDysonSolution β n x P B X`. -/
theorem exists_isDysonSolution_of_ae_le_truncatedDysonPath_sub {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) (n : ℕ) (x : Fin n → ℝ) (P : Measure Ω) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, ∀ᵐ ω ∂P, Continuous (B i · ω))
    (hch : ∀ᵐ ω ∂P, ∀ (hw : Continuous fun t i ↦ Real.sqrt (2 / (β * n)) * B i t ω) (T : ℝ≥0),
      ∃ (ε : ℝ) (hε : 0 < ε), ∀ t ≤ T, ∀ i j : Fin n, i < j →
        ε ≤ truncatedDysonPath hε n x _ hw t i - truncatedDysonPath hε n x _ hw t j) :
    ∃ X : ℝ≥0 → Ω → Fin n → ℝ, IsDysonSolution β n x P B X := by
  classical
  let w : Ω → ℝ≥0 → Fin n → ℝ := fun ω t i ↦ Real.sqrt (2 / (β * n)) * B i t ω
  let good : Ω → Prop := fun ω ↦ ∃ γ : ℝ≥0 → Fin n → ℝ, IsDysonPath n x (w ω) γ
  let X : ℝ≥0 → Ω → Fin n → ℝ := fun t ω ↦ if h : good ω then h.choose t else x
  refine ⟨X, ?_⟩
  rw [isDysonSolution_def]
  rw [← ae_all_iff] at hB
  filter_upwards [hB, hch] with ω hωB hωch
  have hw : Continuous (w ω) := continuous_pi fun i ↦ continuous_const.mul (hωB i)
  obtain ⟨γ, hγ, -⟩ :=
    exists_isDysonPath_of_forall_exists_le_truncatedDysonPath_sub hw (hωch hw)
  have hg : good ω := ⟨γ, hγ⟩
  have hX : (fun t ↦ X t ω) = hg.choose := by
    ext t i
    simp [X, hg]
  rw [hX]
  exact hg.choose_spec

variable {n : ℕ} {x : Fin n → ℝ} {w : ℝ≥0 → Fin n → ℝ} {X : ℝ≥0 → Fin n → ℝ}

/-! ### Comparison with the truncated trajectories -/

/-- The truncated drift is continuous along a continuous trajectory, hence interval integrable. -/
private theorem intervalIntegrable_truncatedDysonDrift_comp {ε : ℝ} (hε : 0 < ε)
    (hX : Continuous X) (i : Fin n) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ truncatedDysonDrift ε n (X s.toNNReal) i) volume a b :=
  ((continuous_apply i).comp ((continuous_truncatedDysonDrift hε n).comp
    (hX.comp continuous_real_toNNReal))).intervalIntegrable a b

namespace IsDysonPath

/-- The total drift error made by truncating at level `ε` along a Dyson trajectory is
interval integrable. -/
theorem intervalIntegrable_sum_abs_dysonDrift_sub (hX : IsDysonPath n x w X) (ε : ℝ)
    (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦ ∑ i,
      |dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i|) volume 0 t := by
  by_cases hε : 0 < ε
  · rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum _ fun i _ ↦ ((hX.intervalIntegrable_dysonDrift t i).sub
      (intervalIntegrable_truncatedDysonDrift_comp hε hX.continuous i 0 t)).abs
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro s hs
    rw [uIoc_of_le t.coe_nonneg] at hs
    have hx := hX.strictAnti _ (Real.toNNReal_pos.2 hs.1)
    have heq := truncatedDysonDrift_eq_dysonDrift (ε := ε) (x := X s.toNNReal)
      fun i j hij ↦ (le_of_not_gt hε).trans (sub_nonneg.mpr (hx hij).le)
    simp [heq]

/-- The squared distance between a Dyson trajectory and its truncation is at most twice the
integral of the drift error paired with the distance. -/
private theorem sum_sub_truncatedDysonPath_sq_le_integral (hX : IsDysonPath n x w X) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) :
    ∑ i, (X t i - truncatedDysonPath hε n x w hX.continuous_driving t i) ^ 2 ≤
      2 * ∫ s in (0 : ℝ)..t, ∑ i,
        |dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i| *
          |X s.toNNReal i - truncatedDysonPath hε n x w hX.continuous_driving s.toNNReal i| := by
  set Z := truncatedDysonPath hε n x w hX.continuous_driving with hZ
  have hZc : Continuous Z := continuous_truncatedDysonPath hε n x w hX.continuous_driving
  have hdiff (i : Fin n) : ContinuousOn (fun s : ℝ ↦ X s.toNNReal i - Z s.toNNReal i)
      (uIcc 0 (t : ℝ)) :=
    (((continuous_apply i).comp (hX.continuous.comp continuous_real_toNNReal)).sub
      ((continuous_apply i).comp (hZc.comp continuous_real_toNNReal))).continuousOn
  have h0 (i : Fin n) : X 0 i - Z 0 i = 0 := by
    rw [hZ, hX.eval_zero, truncatedDysonPath_eval_zero, sub_self]
  have hid := TauCeti.intervalIntegral.sum_sub_sq_eq_of_eq_add_integral
    (Finset.univ : Finset (Fin n)) (x := x) (y := x) (w := fun s i ↦ w s.toNNReal i)
    (X := fun s ↦ X s.toNNReal) (Y := fun s ↦ Z s.toNNReal) (t₀ := 0) (t₁ := 0) (t₂ := t)
    (F := fun s ↦ dysonDrift n (X s.toNNReal))
    (G := fun s ↦ truncatedDysonDrift ε n (Z s.toNNReal))
    (fun i _ ↦ .refl) (fun i _ ↦ hX.intervalIntegrable_dysonDrift t i)
    (fun i _ ↦ .refl) (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_comp hε hZc i 0 t)
    (fun s hs i _ ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      simpa only [Real.coe_toNNReal s hs.1] using hX.eq_integral s.toNNReal i)
    (fun s hs i _ ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      simpa only [Real.coe_toNNReal s hs.1] using
        truncatedDysonPath_eq_integral hε n x w hX.continuous_driving s.toNNReal i)
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, h0, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_zero] at hid
  rw [hid]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on t.coe_nonneg
    (by rw [← Finset.sum_fn]
        exact IntervalIntegrable.sum _ fun i _ ↦ ((hX.intervalIntegrable_dysonDrift t i).sub
          (intervalIntegrable_truncatedDysonDrift_comp hε hZc i 0 t)).mul_continuousOn (hdiff i))
    (by rw [← Finset.sum_fn]
        exact IntervalIntegrable.sum _ fun i _ ↦ ((hX.intervalIntegrable_dysonDrift t i).sub
          (intervalIntegrable_truncatedDysonDrift_comp hε hX.continuous i 0 t)).abs.mul_continuousOn
            (hdiff i).abs) fun s _ ↦ ?_) zero_le_two
  have hmono := sum_truncatedDysonDrift_sub_mul_sub_nonpos hε n (X s.toNNReal) (Z s.toNNReal)
  calc
    _ = ∑ i, (dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i) *
          (X s.toNNReal i - Z s.toNNReal i) +
        ∑ i, (truncatedDysonDrift ε n (X s.toNNReal) i - truncatedDysonDrift ε n (Z s.toNNReal) i) *
          (X s.toNNReal i - Z s.toNNReal i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, (dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i) *
          (X s.toNNReal i - Z s.toNNReal i) := add_le_of_nonpos_right hmono
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)

/-- **Truncation error for Dyson trajectories.** Up to time `t`, the Euclidean distance between a
Dyson trajectory and the truncated trajectory with the same start and driving path is at most twice
the time integral of the drift error along the Dyson trajectory. -/
theorem sqrt_sum_sub_truncatedDysonPath_sq_le (hX : IsDysonPath n x w X) {ε : ℝ} (hε : 0 < ε)
    {s t : ℝ≥0} (hst : s ≤ t) :
    √(∑ i, (X s i - truncatedDysonPath hε n x w hX.continuous_driving s i) ^ 2) ≤
      2 * ∫ r in (0 : ℝ)..t, ∑ i,
        |dysonDrift n (X r.toNNReal) i - truncatedDysonDrift ε n (X r.toNNReal) i| := by
  set Z := truncatedDysonPath hε n x w hX.continuous_driving
  have hZc : Continuous Z := continuous_truncatedDysonPath hε n x w hX.continuous_driving
  set S : ℝ≥0 → ℝ := fun r ↦ √(∑ i, (X r i - Z r i) ^ 2)
  have hSc : Continuous S := Real.continuous_sqrt.comp <| continuous_finsetSum _ fun i _ ↦
    (((continuous_apply i).comp hX.continuous).sub ((continuous_apply i).comp hZc)).pow 2
  have hS0 (r : ℝ≥0) : 0 ≤ S r := Real.sqrt_nonneg _
  set e : ℝ → ℝ := fun r ↦ ∑ i,
    |dysonDrift n (X r.toNNReal) i - truncatedDysonDrift ε n (X r.toNNReal) i| with he
  have herr (r : ℝ≥0) : IntervalIntegrable e volume 0 r :=
    hX.intervalIntegrable_sum_abs_dysonDrift_sub ε r
  have herr0 (r : ℝ) : 0 ≤ e r := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  -- Let `u` be a time in `[0, t]` at which the distance `S` is largest.
  obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : 0 ≤ t))
    hSc.continuousOn
  refine (humax ⟨zero_le, hst⟩).trans ?_
  have hIu : ∫ r in (0 : ℝ)..u, e r ≤ ∫ r in (0 : ℝ)..t, e r :=
    intervalIntegral.integral_mono_interval le_rfl u.coe_nonneg (NNReal.coe_le_coe.2 hu.2)
      (.of_forall herr0) (herr t)
  have hsq : S u ^ 2 ≤ 2 * (∫ r in (0 : ℝ)..t, e r) * S u := by
    calc
      S u ^ 2 = ∑ i, (X u i - Z u i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ 2 * ∫ r in (0 : ℝ)..u, ∑ i,
          |dysonDrift n (X r.toNNReal) i - truncatedDysonDrift ε n (X r.toNNReal) i| *
            |X r.toNNReal i - Z r.toNNReal i| :=
        hX.sum_sub_truncatedDysonPath_sq_le_integral hε u
      _ ≤ 2 * ∫ r in (0 : ℝ)..u, e r * S u := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on u.coe_nonneg ?_
          ((herr u).mul_const _) fun r hr ↦ ?_) zero_le_two
        · rw [← Finset.sum_fn]
          exact IntervalIntegrable.sum _ fun i _ ↦ ((hX.intervalIntegrable_dysonDrift u i).sub
            (intervalIntegrable_truncatedDysonDrift_comp hε hX.continuous i 0 u)).abs
              |>.mul_continuousOn (((continuous_apply i).comp
                (hX.continuous.comp continuous_real_toNNReal)).sub ((continuous_apply i).comp
                  (hZc.comp continuous_real_toNNReal))).abs.continuousOn
        · rw [he, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine le_trans ?_ (humax ⟨zero_le, (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hu.2⟩)
          simpa only [S, l2Norm_def, tsum_fintype, Pi.sub_apply] using
            abs_le_l2Norm (f := X r.toNNReal - Z r.toNNReal) (hasSum_fintype _).summable i
      _ ≤ 2 * (∫ r in (0 : ℝ)..t, e r) * S u := by
        rw [intervalIntegral.integral_mul_const, ← mul_assoc]
        gcongr
  rcases (hS0 u).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg zero_le_two
      (intervalIntegral.integral_nonneg t.coe_nonneg fun r _ ↦ herr0 r)
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq h

/-- The total drift error made by truncating along a Dyson trajectory tends to zero with the
cutoff. -/
theorem tendsto_integral_sum_abs_dysonDrift_sub (hX : IsDysonPath n x w X) (t : ℝ≥0) :
    Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..t, ∑ i,
      |dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i|)
      (𝓝 0) (𝓝 0) := by
  have hchamber {s : ℝ} (hs : s ∈ uIoc 0 (t : ℝ)) : StrictAnti (X s.toNNReal) := by
    rw [uIoc_of_le t.coe_nonneg] at hs
    exact hX.strictAnti _ (Real.toNNReal_pos.2 hs.1)
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ ∑ i, (|dysonDrift n (X s.toNNReal) i| +
      (n : ℝ)⁻¹ * ∑ j, |(X s.toNNReal i - X s.toNNReal j)⁻¹|))
    (μ := volume) (a := 0) (b := t) (l := 𝓝 (0 : ℝ)) (f := fun _ ↦ 0)
    (F := fun ε s ↦ ∑ i,
      |dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i|)
    ?_ ?_ ?_ ?_).mono_right (by rw [intervalIntegral.integral_zero])
  · refine .of_forall fun ε ↦ ?_
    simpa only [uIoc_of_le t.coe_nonneg] using
      (hX.intervalIntegrable_sum_abs_dysonDrift_sub ε t).aestronglyMeasurable
  · refine .of_forall fun ε ↦ .of_forall fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans
      (add_le_add_right (abs_truncatedDysonDrift_le (hchamber hs) i) _)
  · rw [← Finset.sum_fn]
    refine IntervalIntegrable.sum _ fun i _ ↦ (hX.intervalIntegrable_dysonDrift t i).abs.add ?_
    apply IntervalIntegrable.const_mul
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum _ fun j _ ↦ (hX.intervalIntegrable_sub_inv t i j).abs
  · refine .of_forall fun s hs ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_truncatedDysonDrift_eq_dysonDrift (hchamber hs)] with ε hε
    simp [hε]

/-- **Dyson trajectories are limits of truncated trajectories.** If the cutoffs tend to zero, then
the truncated trajectories with the start and driving path of a Dyson trajectory converge to it,
locally uniformly in time. Coincident starting coordinates are allowed. -/
theorem tendstoLocallyUniformly_truncatedDysonPath (hX : IsDysonPath n x w X) {ι : Type*}
    {l : Filter ι} {ε : ι → ℝ} (hε : ∀ k, 0 < ε k) (hl : Tendsto ε l (𝓝 0)) :
    TendstoLocallyUniformly
      (fun k ↦ truncatedDysonPath (hε k) n x w hX.continuous_driving) X l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro δ hδ t
  refine ⟨Iic (t + 1), Iic_mem_nhds (lt_add_one t), ?_⟩
  have hlim := ((hX.tendsto_integral_sum_abs_dysonDrift_sub (t + 1)).comp hl).const_mul 2
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hδ] with k hk s hs
  refine (dist_pi_lt_iff hδ).2 fun i ↦ lt_of_le_of_lt ?_ hk
  rw [Real.dist_eq]
  refine le_trans ?_ (hX.sqrt_sum_sub_truncatedDysonPath_sq_le (hε k) hs)
  simpa only [l2Norm_def, tsum_fintype, Pi.sub_apply] using abs_le_l2Norm
    (f := X s - truncatedDysonPath (hε k) n x w hX.continuous_driving s)
    (hasSum_fintype _).summable i

end IsDysonPath

/-! ### The solution map -/

/-- The candidate solution of the `n`-particle Dyson system with start `x` and continuous driving
path `w`: at each time, the limit of the truncated trajectories with cutoffs `1 / (k + 1)`. It is
the Dyson trajectory whenever there is one (`IsDysonPath.eq_dysonSolutionMap`); where the limit does
not exist, the value is arbitrary. -/
noncomputable def dysonSolutionMap (n : ℕ) (x : Fin n → ℝ) (w : C(ℝ≥0, Fin n → ℝ)) (t : ℝ≥0) :
    Fin n → ℝ :=
  limUnder atTop fun k : ℕ ↦
    truncatedDysonPath (Nat.one_div_pos_of_nat (α := ℝ) (n := k)) n x w w.continuous t

/-- The solution map uses the cutoffs `1 / (k + 1)` at each time. -/
theorem dysonSolutionMap_def (n : ℕ) (x : Fin n → ℝ) (w : C(ℝ≥0, Fin n → ℝ)) (t : ℝ≥0) :
    dysonSolutionMap n x w t = limUnder atTop fun k : ℕ ↦
      truncatedDysonPath (Nat.one_div_pos_of_nat (α := ℝ) (n := k)) n x w w.continuous t := (rfl)

/-- At time zero every truncation has the same value, including the initial forcing. -/
@[simp] theorem dysonSolutionMap_eval_zero (n : ℕ) (x : Fin n → ℝ) (w : C(ℝ≥0, Fin n → ℝ)) :
    dysonSolutionMap n x w 0 = x + w 0 := by
  simp only [dysonSolutionMap_def, truncatedDysonPath_eval_zero]
  exact tendsto_const_nhds.limUnder_eq

/-- Driving paths agreeing through time `T` give the same solution map values through `T`. -/
theorem dysonSolutionMap_eq_of_eqOn (n : ℕ) (x : Fin n → ℝ) {w₁ w₂ : C(ℝ≥0, Fin n → ℝ)}
    {T : ℝ≥0} (hw : EqOn w₁ w₂ (Iic T)) {t : ℝ≥0} (ht : t ≤ T) :
    dysonSolutionMap n x w₁ t = dysonSolutionMap n x w₂ t := by
  rw [dysonSolutionMap_def, dysonSolutionMap_def]
  congr 1
  exact funext fun _ ↦ truncatedDysonPath_eq_of_eqOn _ n x w₁.continuous w₂.continuous hw ht

/-- A Dyson trajectory is the value of `dysonSolutionMap` at its start and driving path. -/
theorem IsDysonPath.eq_dysonSolutionMap {w : C(ℝ≥0, Fin n → ℝ)} (hX : IsDysonPath n x w X) :
    X = dysonSolutionMap n x w :=
  funext fun t ↦ ((hX.tendstoLocallyUniformly_truncatedDysonPath (fun _ ↦ Nat.one_div_pos_of_nat)
    tendsto_one_div_add_atTop_nhds_zero_nat).tendsto_at t).limUnder_eq.symm

end TauCeti.Probability
