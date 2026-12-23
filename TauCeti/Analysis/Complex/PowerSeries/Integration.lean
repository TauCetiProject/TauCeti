/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.MeasureTheory.Integral.Torus.Basic

/-!
# Integrating native power series against torus weights

A native formal multilinear series representing a function on a ball can be integrated term
by term against any continuous weight on a smaller polytorus. The variables of the power
series are the contour variables themselves. For a complete codomain, the series converges
in the uniform norm on the entire boundary. For an incomplete codomain, Bochner integrals
vanish by convention.

This justifies passing a native series through the weighted integrals that extract multivariate
Cauchy coefficients. The radii may have either sign, with their absolute values bounded strictly
inside the ball of representation. If any radius is zero, all integrals vanish, including those
with Cauchy weights. The formulas also cover dimension zero.

The construction uses `HasFPowerSeriesOnBall.hasSum_compact` and
`TauCeti.torusIntegralCLM`.

## References

L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2.
-/

public section

open Complex Metric Set
open scoped ENNReal NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {n : ℕ} {f : (Fin n → ℂ) → F} {p : FormalMultilinearSeries ℂ (Fin n → ℂ) F}
  {c : Fin n → ℂ} {R : Fin n → ℝ} {r : ℝ≥0∞}

/-- Integrate a native power series term by term against any continuous boundary weight.
Only the values of the weight on the polytorus matter. The expansion variables, rather than
an external parameter, are integrated. -/
theorem HasFPowerSeriesOnBall.hasSum_torusIntegral_smul
    (hf : HasFPowerSeriesOnBall f p c r) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < r) (hR : ∀ i, |R i| ≤ s)
    (w : (Fin n → ℂ) → ℂ)
    (hw : Continuous (fun z : (i : Fin n) → sphere (c i) |R i| ↦ w (fun i ↦ z i))) :
    HasSum (fun k ↦ ∯ z in T(c, R), w z • p k (fun _ ↦ z - c))
      (∯ z in T(c, R), w z • f z) := by
  by_cases hF : CompleteSpace F
  case neg => simp [torusIntegral, MeasureTheory.integral_of_not_completeSpace hF]
  let K := (i : Fin n) → sphere (c i) |R i|
  let g : C(K, Fin n → ℂ) := ⟨fun z i ↦ z i, by fun_prop⟩
  have hg (z : K) : ‖g z - c‖ ≤ s := by
    apply (pi_norm_le_iff_of_nonneg s.val_nonneg).2
    intro i
    exact (mem_sphere_iff_norm.1 (z i).property).le.trans (hR i)
  let W : C(K, ℂ) := ⟨fun z ↦ w (fun i ↦ z i), hw⟩
  have hW : Continuous (fun v : C(K, F) ↦ W • v) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (W.continuous.comp continuous_snd).smul continuous_eval
  have hsum := (hf.hasSum_compact g hs hg).map
    (DistribSMul.toAddMonoidHom C(K, F) W) hW
  have hint := hsum.mapL (TauCeti.torusIntegralCLM c R)
  convert hint using 1
  · funext k
    exact (TauCeti.torusIntegralCLM_eq_torusIntegral c R _
      (fun z ↦ w z • p k (fun _ ↦ z - c)) (fun _ ↦ rfl)).symm
  · exact (TauCeti.torusIntegralCLM_eq_torusIntegral c R _
      (fun z ↦ w z • f z) (fun _ ↦ rfl)).symm

/-- The weighted torus integral extracting a multivariate Cauchy coefficient commutes with
summation of a native multilinear series. No symmetry of the multilinear terms is required.
For nonzero radii and complete codomain, divide by `(2 * π * I) ^ n` to obtain the usual
coefficient. -/
theorem HasFPowerSeriesOnBall.hasSum_torusIntegral_cauchyCoeff
    (hf : HasFPowerSeriesOnBall f p c r) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < r) (hRs : ∀ i, |R i| ≤ s)
    (m : Fin n → ℕ) :
    HasSum (fun k ↦ ∯ z in T(c, R), (∏ i, (z i - c i) ^ (m i + 1))⁻¹ •
      p k (fun _ ↦ z - c))
      (∯ z in T(c, R), (∏ i, (z i - c i) ^ (m i + 1))⁻¹ • f z) := by
  by_cases hR : ∀ i, R i ≠ 0
  · refine hf.hasSum_torusIntegral_smul hs hRs _ ?_
    exact Continuous.inv₀ (by fun_prop) fun z ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_sphere (z i).property (abs_ne_zero.mpr (hR i))))
  · push Not at hR
    obtain ⟨i, hi⟩ := hR
    simp [TauCeti.torusIntegral_eq_zero_of_radius_eq_zero hi]
