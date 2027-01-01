/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Rescaling smooth bumps

A smooth bump `φ : ContDiffBump (0 : E)` is the fixed profile `someContDiffBumpBase E` for the
ratio `φ.rOut / φ.rIn` of its radii, read at scale `φ.rIn`. So two bumps with the same ratio of
radii are rescalings of each other (`ContDiffBump.apply_eq_apply_smul_of_rOut_div_rIn_eq`), and so
are their normalizations with respect to an additive Haar measure
(`ContDiffBump.normed_eq_mul_normed_smul_of_rOut_div_rIn_eq`). The usual mollifiers
`ε⁻ⁿ ρ (x / ε)`, such as the bumps `ContDiffBump.shrinking` of radii `R / (2 (n + 1))` and
`R / (n + 1)`, are families of this kind.

Quantities invariant under rescaling therefore agree along such a family. The one recorded here is
the first moment `∫ ‖t‖ ‖∂ᵥ (φ.normed μ) t‖ dt` of a directional derivative of the normalized
bump (`ContDiffBump.lintegral_eNorm_mul_eNorm_fderiv_normed_apply_eq`): it bounds the commutator of
mollification with a first-order operator with Lipschitz coefficients, and its invariance makes
these commutators uniformly bounded along a family of mollifiers. The first moment of a directional
derivative of any `C¹` compactly supported function is finite
(`HasCompactSupport.lintegral_eNorm_mul_eNorm_fderiv_apply_ne_top`).

## Main results

* `ContDiffBump.apply_eq_apply_smul_of_rOut_div_rIn_eq`,
  `ContDiffBump.normed_eq_mul_normed_smul_of_rOut_div_rIn_eq`: bumps with the same ratio of radii
  are rescalings of each other.
* `ContDiffBump.integral_normed_smul_eq_of_rOut_div_rIn_eq`: integrating against a normalized bump
  reduces to integrating against any other with the same ratio of radii after rescaling the
  variable.
* `ContDiffBump.fderiv_normed_apply_eq_of_rOut_div_rIn_eq`: the corresponding rescaling of the
  directional derivatives.
* `ContDiffBump.fderiv_normed_eq_zero_of_norm_lt`,
  `ContDiffBump.continuous_fderiv_normed_apply`: the derivative of a normalized bump vanishes on
  the ball of its inner radius, and its directional derivatives are continuous.
* `ContDiffBump.norm_fderiv_normed_le_of_rOut_div_rIn_eq`: the sup bound of the derivative of a
  normalized bump scales like `c ^ (n + 1)` under rescaling by `c`.
* `ContDiffBump.integral_norm_fderiv_normed_apply_eq`: the `L¹` norm of a directional derivative of
  a normalized bump is multiplied by `c` under rescaling by `c`.
* `ContDiffBump.lintegral_eNorm_mul_eNorm_fderiv_normed_apply_eq`: the first moment of a
  directional derivative of a normalized bump only depends on the ratio of its radii.
* `HasCompactSupport.lintegral_eNorm_mul_eNorm_fderiv_apply_ne_top`: this first moment is finite.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first moment `∫ ‖t‖ ‖∂ᵥ ρ t‖ dt` of a directional derivative of a `C¹` compactly supported
function is finite. -/
theorem HasCompactSupport.lintegral_eNorm_mul_eNorm_fderiv_apply_ne_top [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {ρ : E → ℝ}
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (v : E) :
    ∫⁻ t, ‖t‖ₑ * ‖fderiv ℝ ρ t v‖ₑ ∂μ ≠ ∞ := by
  have hc : Continuous fun t : E ↦ ‖t‖ * fderiv ℝ ρ t v :=
    continuous_norm.mul (hρ.continuous_fderiv_apply_const one_ne_zero v)
  have hs : HasCompactSupport fun t : E ↦ ‖t‖ * fderiv ℝ ρ t v :=
    (hρc.fderiv_apply (𝕜 := ℝ) v).mul_left
  simpa [HasFiniteIntegral, eNorm_mul] using
    (hc.integrable_of_hasCompactSupport hs (μ := μ)).hasFiniteIntegral.ne

namespace ContDiffBump

/-- Two bumps centred at the origin with the same ratio of radii are rescalings of each other:
`φ x = ψ ((ψ.rIn / φ.rIn) • x)`. -/
theorem apply_eq_apply_smul_of_rOut_div_rIn_eq [HasContDiffBump E] (φ ψ : ContDiffBump (0 : E))
    (h : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn) (x : E) :
    φ x = ψ ((ψ.rIn / φ.rIn) • x) := by
  rw [φ.apply, ψ.apply, h, sub_zero, sub_zero, smul_smul,
    show ψ.rIn⁻¹ * (ψ.rIn / φ.rIn) = φ.rIn⁻¹ by field_simp [ψ.rIn_pos.ne']]

/-- A normalized bump is constant on the ball of its inner radius, so its derivative vanishes
there. -/
theorem fderiv_normed_eq_zero_of_norm_lt [HasContDiffBump E] [MeasurableSpace E] {μ : Measure E}
    (η : ContDiffBump (0 : E)) {y : E} (hy : ‖y‖ < η.rIn) : fderiv ℝ (η.normed μ) y = 0 := by
  have h : η.normed μ =ᶠ[𝓝 y] fun _ ↦ 1 / ∫ z, η z ∂μ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    rw [normed_def, η.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  rw [h.fderiv_eq, fderiv_const_apply]

/-- The directional derivative `y ↦ ∂ᵥ η y` of a normalized bump is continuous. -/
theorem continuous_fderiv_normed_apply [HasContDiffBump E] [MeasurableSpace E] {μ : Measure E}
    (η : ContDiffBump (0 : E)) (v : E) : Continuous fun y ↦ fderiv ℝ (η.normed μ) y v :=
  (η.contDiff_normed (n := 1)).continuous_fderiv_apply_const one_ne_zero v

variable [FiniteDimensional ℝ E]

/-- A normalized bump is a rescaling of any other normalized bump with the same ratio of radii:
with `c = ψ.rIn / φ.rIn`, `φ.normed μ x = c ^ n * ψ.normed μ (c • x)`, where `n = dim E`. -/
theorem normed_eq_mul_normed_smul_of_rOut_div_rIn_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ ψ : ContDiffBump (0 : E))
    (h : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn) (x : E) :
    φ.normed μ x = (ψ.rIn / φ.rIn) ^ Module.finrank ℝ E * ψ.normed μ ((ψ.rIn / φ.rIn) • x) := by
  have hc : 0 < ψ.rIn / φ.rIn := div_pos ψ.rIn_pos φ.rIn_pos
  have hint : ∫ y, φ y ∂μ = ((ψ.rIn / φ.rIn) ^ Module.finrank ℝ E)⁻¹ * ∫ y, ψ y ∂μ := by
    simp_rw [apply_eq_apply_smul_of_rOut_div_rIn_eq φ ψ h]
    rw [Measure.integral_comp_smul_of_nonneg μ (fun y ↦ ψ y) _ (hR := hc.le), smul_eq_mul]
  rw [normed_def, normed_def, hint, apply_eq_apply_smul_of_rOut_div_rIn_eq φ ψ h]
  have := ψ.integral_pos (μ := μ)
  field_simp

/-- Integrating against a normalized bump `φ.normed μ` is integrating against any other
normalized bump `ψ.normed μ` with the same ratio of radii after rescaling the variable by
`(ψ.rIn / φ.rIn)⁻¹`. -/
theorem integral_normed_smul_eq_of_rOut_div_rIn_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (φ ψ : ContDiffBump (0 : E)) (h : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn) (f : E → F) :
    ∫ t, φ.normed μ t • f t ∂μ =
      ∫ s, ψ.normed μ s • f ((ψ.rIn / φ.rIn)⁻¹ • s) ∂μ := by
  set c : ℝ := ψ.rIn / φ.rIn
  have hc : 0 < c := div_pos ψ.rIn_pos φ.rIn_pos
  set d := Module.finrank ℝ E
  set g : E → F := fun s ↦ c ^ d • (ψ.normed μ s • f (c⁻¹ • s))
  have hg (t : E) : φ.normed μ t • f t = g (c • t) := by
    rw [normed_eq_mul_normed_smul_of_rOut_div_rIn_eq φ ψ h]
    simp only [g, mul_smul, inv_smul_smul₀ hc.ne', c, d]
  calc ∫ t, φ.normed μ t • f t ∂μ = ∫ t, g (c • t) ∂μ :=
        integral_congr_ae (.of_forall hg)
    _ = (c ^ d)⁻¹ • ∫ s, g s ∂μ := Measure.integral_comp_smul_of_nonneg μ g c (hR := hc.le)
    _ = ∫ s, ψ.normed μ s • f (c⁻¹ • s) ∂μ := by
        simp only [g, integral_smul, inv_smul_smul₀ (pow_pos hc d).ne']

/-- The derivative of a normalized bump in a direction `v`, rescaled: with `c = ψ.rIn / φ.rIn`
and `n = dim E`, `∂ᵥ (φ.normed μ) x = c ^ (n + 1) * ∂ᵥ (ψ.normed μ) (c • x)` whenever `φ` and `ψ`
have the same ratio of radii. -/
theorem fderiv_normed_apply_eq_of_rOut_div_rIn_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ ψ : ContDiffBump (0 : E))
    (h : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn) (x v : E) :
    fderiv ℝ (φ.normed μ) x v = (ψ.rIn / φ.rIn) ^ (Module.finrank ℝ E + 1) *
      fderiv ℝ (ψ.normed μ) ((ψ.rIn / φ.rIn) • x) v := by
  set c := ψ.rIn / φ.rIn
  have heq : φ.normed μ = fun y ↦ c ^ Module.finrank ℝ E * ψ.normed μ (c • y) :=
    funext (normed_eq_mul_normed_smul_of_rOut_div_rIn_eq φ ψ h)
  have hd : HasFDerivAt (fun y : E ↦ ψ.normed μ (c • y))
      ((fderiv ℝ (ψ.normed μ) (c • x)).comp (c • ContinuousLinearMap.id ℝ E)) x :=
    ((ψ.contDiff_normed (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul c)
  rw [heq, ((hd.const_mul (c ^ Module.finrank ℝ E))).fderiv]
  simp only [smul_apply, comp_apply, id_apply, map_smul, smul_eq_mul, pow_succ]
  ring

/-- **The first moment of the derivative of a normalized bump only depends on the ratio of its
radii.** If `φ` and `ψ` have the same ratio `rOut / rIn`, then
`∫ ‖t‖ ‖∂ᵥ (φ.normed μ) t‖ dt = ∫ ‖t‖ ‖∂ᵥ (ψ.normed μ) t‖ dt`. -/
theorem lintegral_eNorm_mul_eNorm_fderiv_normed_apply_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ ψ : ContDiffBump (0 : E))
    (h : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn) (v : E) :
    ∫⁻ t, ‖t‖ₑ * ‖fderiv ℝ (φ.normed μ) t v‖ₑ ∂μ =
      ∫⁻ t, ‖t‖ₑ * ‖fderiv ℝ (ψ.normed μ) t v‖ₑ ∂μ := by
  set c := ψ.rIn / φ.rIn
  have hc : 0 < c := div_pos ψ.rIn_pos φ.rIn_pos
  set n := Module.finrank ℝ E
  set w : E → ℝ≥0∞ := fun s ↦ ‖s‖ₑ * ‖fderiv ℝ (ψ.normed μ) s v‖ₑ
  -- Pointwise, the integrand for `φ` is `c ^ n` times the integrand for `ψ` at `c • t`.
  have hpt (t : E) : ‖t‖ₑ * ‖fderiv ℝ (φ.normed μ) t v‖ₑ = ‖c ^ n‖ₑ * w (c • t) := by
    rw [fderiv_normed_apply_eq_of_rOut_div_rIn_eq φ ψ h, pow_succ, eNorm_mul, eNorm_mul]
    simp only [w, eNorm_smul]
    ring
  simp_rw [hpt]
  have hone : ‖c ^ n‖ₑ * ENNReal.ofReal |(c ^ n)⁻¹| = 1 := by
    simp [Real.eNorm_eq_ofReal_abs, ENNReal.mul_inv_cancel, hc.ne']
  -- Change variables `s = c • t`.
  rw [lintegral_const_mul' _ _ eNorm_ne_top, Measure.lintegral_comp_smul μ w hc.ne', ← mul_assoc,
    hone, one_mul]

/-- **The `L¹` norm of the derivative of a normalized bump scales like the inverse radius.** If `φ`
and `ψ` have the same ratio of radii, then `∫ ‖∂ᵥ (φ.normed μ)‖ = c ∫ ‖∂ᵥ (ψ.normed μ)‖`, where
`c = ψ.rIn / φ.rIn`. -/
theorem integral_norm_fderiv_normed_apply_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ ψ : ContDiffBump (0 : E))
    (h : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn) (v : E) :
    ∫ t, ‖fderiv ℝ (φ.normed μ) t v‖ ∂μ =
      ψ.rIn / φ.rIn * ∫ t, ‖fderiv ℝ (ψ.normed μ) t v‖ ∂μ := by
  have hc : 0 < ψ.rIn / φ.rIn := div_pos ψ.rIn_pos φ.rIn_pos
  simp_rw [fderiv_normed_apply_eq_of_rOut_div_rIn_eq φ ψ h, norm_mul, norm_pow,
    Real.norm_of_nonneg hc.le]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg μ
    (fun t ↦ ‖fderiv ℝ (ψ.normed μ) t v‖) _ (hR := hc.le), smul_eq_mul]
  have := (pow_pos hc (Module.finrank ℝ E)).ne'
  rw [pow_succ]
  field_simp

/-- **Rescaled bound for the derivative of a normalized bump.** If `φ` and `ψ` have the same ratio
of radii and `‖D(ψ.normed μ)‖ ≤ M`, then `‖D(φ.normed μ)‖ ≤ c ^ (n + 1) M`, where
`c = ψ.rIn / φ.rIn` and `n = dim E`. -/
theorem norm_fderiv_normed_le_of_rOut_div_rIn_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ ψ : ContDiffBump (0 : E))
    (h : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (ψ.normed μ) y‖ ≤ M) (x : E) :
    ‖fderiv ℝ (φ.normed μ) x‖ ≤ (ψ.rIn / φ.rIn) ^ (Module.finrank ℝ E + 1) * M := by
  have hc : 0 ≤ ψ.rIn / φ.rIn := (div_pos ψ.rIn_pos φ.rIn_pos).le
  refine opNorm_le_bound _ (mul_nonneg (pow_nonneg hc _) ((norm_nonneg _).trans (hM 0)))
    fun v ↦ ?_
  rw [fderiv_normed_apply_eq_of_rOut_div_rIn_eq φ ψ h, norm_mul, norm_pow, Real.norm_of_nonneg hc,
    mul_assoc]
  gcongr
  exact (le_opNorm _ _).trans (by gcongr; exact hM _)

end ContDiffBump
