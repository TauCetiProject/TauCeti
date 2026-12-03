/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Analysis.PDE.Incompressible.LambOseen
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Complex.Pompeiu.Radial
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Planar
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.MeasureTheory.Integral.Radial.Plane

/-!
# Radial vortices in the plane

In an oriented Euclidean plane with quarter turn `J`, a radial vorticity `ω(x) = W(‖x‖²)` induces
a circular flow: its Biot–Savart velocity `ω ⋆ K` is

`(ω ⋆ K)(x) = (1 / (2π ‖x‖²)) (∫_{‖y‖ ≤ ‖x‖} ω) J x`,

so each circle about the origin turns rigidly, at the angular velocity given by the total vorticity
it encloses, counterclockwise where that vorticity is positive. In the notation of
`TauCeti/Analysis/PDE/Incompressible/CircularFlow.lean`, `ω ⋆ K` is the circular flow with the
angular velocity profile `ρ_W(s) = ½ ∫₀¹ W(s t) dt`, whose circulation function is
`s ρ_W(s) = ½ ∫₀ˢ W`.

## Main results

* `TauCeti.radialVortexProfile`: the profile `ρ_W`, with `TauCeti.mul_radialVortexProfile`.
* `Orientation.scalarVorticity_circularFlow_radialVortexProfile`: the circular flow with profile
  `ρ_W` has scalar vorticity `W(‖x‖²)`.
* `Orientation.convolution_biotSavartKernel_eq_circularFlow`: for a `C¹` profile `W` with
  `ω = W(‖·‖²)` bounded and integrable, `ω ⋆ K` is this circular flow, at every point.
* `Orientation.convolution_biotSavartKernel_apply_eq_setIntegral_closedBall_smul`: the formula
  above.
* `Orientation.lambOseenVelocity_eq_convolution_biotSavartKernel`: for `ω = Γ K_τ` the velocity is
  the Lamb–Oseen velocity.
* `Orientation.trace_fderiv_convolution_biotSavartKernel`,
  `Orientation.fderiv_convolution_biotSavartKernel_apply_self_add_gradient_circularPressure`:
  `ω ⋆ K` with the circular pressure is a stationary solution of the Euler equations.
* `Orientation.isSolenoidalOn_smul_convolution_biotSavartKernel`: the vorticity flux `ω u` is
  divergence free, so the vorticity is transported trivially: `∫ ω ⟪u, ∇φ⟫ = 0` for every test
  function `φ`.
* `Orientation.isFlowOn_convolution_biotSavartKernel_rotation` and
  `Orientation.eq_rotation_of_isFlowOn_convolution_biotSavartKernel`: the flow of `ω ⋆ K` turns
  the circle of radius `r` at the angular velocity `(1 / (2π r²)) ∫_{‖y‖ ≤ r} ω`.

## Radial vorticities without regularity

The formula holds for every radial vorticity `ω` (`Function.IsRadial`) at every point where the
Biot–Savart integral converges, with no regularity or sign condition:

* `Orientation.convolution_biotSavartKernel_apply_eq_setIntegral_ball_smul`:
  `(ω ⋆ K)(x) = (∫_{‖y‖ < ‖x‖} ω) K x`. The vorticity outside the circle through `x` does not
  contribute, and the vorticity inside acts as a point vortex at the origin of the same total
  circulation.
* `Orientation.convolution_biotSavartKernel_eq_circularFlow_of_isRadial`: `ω ⋆ K` is the circular
  flow with profile `ρ(s) = (2π s)⁻¹ ∫_{‖y‖ < √s} ω`.
* `Orientation.isFlowOn_convolution_biotSavartKernel_of_isRadial`: its flow turns each circle
  `‖x‖ = r` rigidly, at angular velocity `(2π r²)⁻¹ ∫_{‖y‖ < r} ω`.

These results do not use the Biot–Savart law. They come from Newton's theorem for the planar
Cauchy kernel (`TauCeti.integral_sub_inv_smul_eq_inv_smul_setIntegral_ball`): in a complex
coordinate in which `J` is multiplication by `I`, the kernel is `K v = (I / 2π) conj (v⁻¹)`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), §2.2.1 (radial vorticity and circular flows).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Metric Module Real Set
open scoped Convolution ENNReal Gradient RealInnerProductSpace

namespace TauCeti

/-! ### The angular velocity profile of a radial vorticity -/

/-- The angular velocity profile of the radial vorticity `x ↦ W (‖x‖²)` in the plane:
`ρ_W(s) = ½ ∫₀¹ W(s t) dt`. Its circulation function is `s ρ_W(s) = ½ ∫₀ˢ W`
(`TauCeti.mul_radialVortexProfile`), and the circular flow with this profile is the Biot–Savart
velocity of the vorticity (`Orientation.convolution_biotSavartKernel_eq_circularFlow`). -/
def radialVortexProfile (W : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, W (s * t)) / 2

theorem radialVortexProfile_apply (W : ℝ → ℝ) (s : ℝ) :
    radialVortexProfile W s = (∫ t in (0 : ℝ)..1, W (s * t)) / 2 :=
  (rfl)

/-- The circulation function of the profile of a radial vorticity: `s ρ_W(s) = ½ ∫₀ˢ W`. -/
theorem mul_radialVortexProfile (W : ℝ → ℝ) (s : ℝ) :
    s * radialVortexProfile W s = (∫ τ in (0 : ℝ)..s, W τ) / 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rw [radialVortexProfile_apply, intervalIntegral.integral_comp_mul_left (fun τ ↦ W τ) hs,
    mul_zero, mul_one, smul_eq_mul]
  field_simp

theorem contDiff_radialVortexProfile {n : ℕ∞} {W : ℝ → ℝ} (hW : ContDiff ℝ n W) :
    ContDiff ℝ n (radialVortexProfile W) := by
  have h : ContDiff ℝ n fun p : ℝ × ℝ ↦ W (p.1 * p.2) := hW.comp (contDiff_fst.mul contDiff_snd)
  exact (h.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)).div_const 2

/-- The derivative of the circulation function `s ρ_W(s)` is `W(s) / 2`. -/
theorem hasDerivAt_mul_radialVortexProfile {W : ℝ → ℝ} (hW : Continuous W) (s : ℝ) :
    HasDerivAt (fun r ↦ r * radialVortexProfile W r) (W s / 2) s := by
  rw [funext (mul_radialVortexProfile W)]
  exact (intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable _ _)
    hW.aestronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt).div_const 2

theorem deriv_mul_radialVortexProfile {W : ℝ → ℝ} (hW : Continuous W) (s : ℝ) :
    deriv (fun r ↦ r * radialVortexProfile W r) s = W s / 2 :=
  (hasDerivAt_mul_radialVortexProfile hW s).deriv

/-- If `|W| ≤ M` on `[0, ∞)`, then `|ρ_W(s)| ≤ M / 2` for `s ≥ 0`. -/
theorem abs_radialVortexProfile_le {W : ℝ → ℝ} {M : ℝ} (hM : ∀ s, 0 ≤ s → |W s| ≤ M) {s : ℝ}
    (hs : 0 ≤ s) : |radialVortexProfile W s| ≤ M / 2 := by
  have h : ‖∫ t in (0 : ℝ)..1, W (s * t)‖ ≤ M * |1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      exact hM _ (mul_nonneg hs ht.1.le)
  rw [radialVortexProfile_apply, abs_div, abs_two]
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
  linarith

section Plane

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] {W : ℝ → ℝ}

/-- The profile `ρ_W` at `‖x‖²` is the vorticity enclosed by the circle through `x`, divided by
`2π ‖x‖²`. -/
theorem radialVortexProfile_norm_sq_eq (hW : Continuous W)
    {x : E} (hx : x ≠ 0) :
    radialVortexProfile W (‖x‖ ^ 2) =
      (2 * π * ‖x‖ ^ 2)⁻¹ * ∫ y in closedBall (0 : E) ‖x‖, W (‖y‖ ^ 2) := by
  have h := mul_radialVortexProfile W (‖x‖ ^ 2)
  rw [setIntegral_closedBall_comp_norm_sq_of_finrank_eq_two Fact.out hW (norm_nonneg x),
    eq_inv_mul_iff_mul_eq₀ (by positivity)]
  linear_combination (2 * π) * h

/-- The circulation of the circular flow of a radial vorticity is bounded by the total
vorticity: `|s ρ_W(s)| ≤ (1 / 2π) ∫ |ω|` for `s ≥ 0`. -/
private theorem abs_mul_radialVortexProfile_le (hW : Continuous W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) {s : ℝ} (hs : 0 ≤ s) :
    |s * radialVortexProfile W s| ≤ (∫ y : E, |W (‖y‖ ^ 2)|) / (2 * π) := by
  have hball := setIntegral_closedBall_comp_norm_sq_of_finrank_eq_two (E := E) Fact.out
    hW.abs (Real.sqrt_nonneg s)
  rw [Real.sq_sqrt hs] at hball
  have hle : ∫ y in closedBall (0 : E) (√s), |W (‖y‖ ^ 2)| ≤ ∫ y : E, |W (‖y‖ ^ 2)| :=
    setIntegral_le_integral hω.abs (.of_forall fun _ ↦ abs_nonneg _)
  have habs : |∫ τ in (0 : ℝ)..s, W τ| ≤ ∫ τ in (0 : ℝ)..s, |W τ| :=
    intervalIntegral.abs_integral_le_integral_abs hs
  rw [mul_radialVortexProfile, abs_div, abs_two, le_div_iff₀ (by positivity)]
  rw [hball] at hle
  nlinarith [pi_pos]

end Plane

end TauCeti

namespace Orientation

open TauCeti

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {W : ℝ → ℝ} {M : ℝ}

local notation "J" => o.rightAngleRotation

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The vorticity of the circular flow of a radial vorticity.** The circular flow with the
profile `ρ_W` of a `C¹` function `W` has scalar vorticity `W(‖x‖²)`. -/
theorem scalarVorticity_circularFlow_radialVortexProfile (hW : ContDiff ℝ 1 W) (x : E) :
    o.scalarVorticity (o.circularFlow (radialVortexProfile W)) x = W (‖x‖ ^ 2) := by
  rw [o.scalarVorticity_circularFlow ((contDiff_radialVortexProfile hW).differentiable
    one_ne_zero _), deriv_mul_radialVortexProfile hW.continuous]
  ring

/-- The circular flow of a bounded integrable radial vorticity decays like `1 / ‖x‖`. -/
private theorem norm_circularFlow_radialVortexProfile_le (hW : Continuous W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) (x : E) :
    ‖o.circularFlow (radialVortexProfile W) x‖ ≤
      (M + (∫ y : E, |W (‖y‖ ^ 2)|) / π) * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) := by
  set A := ∫ y : E, |W (‖y‖ ^ 2)|
  have hM' : ∀ s, 0 ≤ s → |W s| ≤ M := fun s hs ↦ by
    obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
      ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
    simpa [norm_smul, he, Real.sq_sqrt hs, abs_of_nonneg (Real.sqrt_nonneg s)] using hM (√s • e)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  -- `(1 + ‖x‖²) ^ (-1/2) ≥ 1 / (1 + ‖x‖)`
  have hw : (1 + ‖x‖)⁻¹ ≤ (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
    gcongr
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [norm_circularFlow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total ‖x‖ 1 with hx | hx
  · have hρ := abs_radialVortexProfile_le hM' (sq_nonneg ‖x‖)
    have : |radialVortexProfile W (‖x‖ ^ 2)| * ‖x‖ ≤ M / 2 :=
      (mul_le_of_le_one_right (abs_nonneg _) hx).trans hρ
    nlinarith [norm_nonneg x, div_nonneg hA0 pi_pos.le]
  · have hB := abs_mul_radialVortexProfile_le (E := E) hW hω (sq_nonneg ‖x‖)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at hB
    have hP : |radialVortexProfile W (‖x‖ ^ 2)| * ‖x‖ ≤
        |radialVortexProfile W (‖x‖ ^ 2)| * ‖x‖ * ‖x‖ :=
      le_mul_of_one_le_right (by positivity) hx
    have hpi : A / (2 * π) + A / (2 * π) = A / π := by
      field_simp
      ring
    linarith

/-- The circular flow of a bounded integrable radial vorticity is in `L⁴`. -/
private theorem memLp_circularFlow_radialVortexProfile (hW : ContDiff ℝ 1 W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) :
    MemLp (o.circularFlow (radialVortexProfile W)) 4 := by
  have : Nontrivial E := nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = 2)
  have hg : MemLp (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) 4 := by
    have h := (memLp_rpow_neg_one_add_norm_sq_iff (volume : Measure E) 1 (p := 4) (by norm_num)
      (by norm_num)).2 (by rw [(Fact.out : finrank ℝ E = 2)]; norm_num)
    simpa using h
  refine (hg.const_mul (M + (∫ y : E, |W (‖y‖ ^ 2)|) / π)).of_le
    (contDiff_circularFlow (contDiff_radialVortexProfile hW)).continuous.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (o.norm_circularFlow_radialVortexProfile_le hW.continuous hω hM x).trans (le_abs_self _)

/-- **The Biot–Savart velocity of a radial vorticity is a circular flow.** Let `W` be `C¹`, and
let the radial vorticity `ω(x) = W(‖x‖²)` be bounded and integrable. Then, at every point,
`ω ⋆ K` is the circular flow `x ↦ ρ_W(‖x‖²) J x` with the profile
`ρ_W(s) = ½ ∫₀¹ W(s t) dt` of `TauCeti.radialVortexProfile`. -/
theorem convolution_biotSavartKernel_eq_circularFlow (hW : ContDiff ℝ 1 W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) :
    (fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel =
      o.circularFlow (radialVortexProfile W) := by
  have hρ := contDiff_radialVortexProfile hW
  have hu := contDiff_circularFlow (o := o) hρ
  -- the circular flow is solenoidal, with scalar vorticity `ω`
  have hcurl : HasWeakDivergenceOn volume ⊤
      (fun x ↦ -J (o.circularFlow (radialVortexProfile W) x)) fun y ↦ W (‖y‖ ^ 2) := by
    refine (o.hasWeakDivergenceOn_neg_rightAngleRotation
      (hu.contDiffOn (s := (⊤ : TopologicalSpace.Opens E))).hasWeakFDerivOn_fderiv).congr_ae
        .rfl (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← scalarVorticity_def, o.scalarVorticity_circularFlow_radialVortexProfile hW]
  have hae := (o.ae_eq_convolution_biotSavartKernel_iff (p := 4) (by norm_num) (by norm_num)
    (o.memLp_circularFlow_radialVortexProfile hW hω hM) hω).2
    ⟨o.isSolenoidalOn_circularFlow hρ, hcurl⟩
  have hM' : ∀ᵐ y : E, ‖W (‖y‖ ^ 2)‖ ≤ M := .of_forall fun y ↦ hM y
  exact ((Continuous.ae_eq_iff_eq volume
    (o.logLipschitzWith_convolution_biotSavartKernel hω hM').continuous hu.continuous).1
    hae.symm)

/-- **The velocity of a radial vortex.** For a `C¹` function `W` with `ω(x) = W(‖x‖²)` bounded and
integrable, the Biot–Savart velocity is

`(ω ⋆ K)(x) = (1 / (2π ‖x‖²)) (∫_{‖y‖ ≤ ‖x‖} ω) J x`,

a counterclockwise rotation of each circle about the origin when `ω ≥ 0`. -/
theorem convolution_biotSavartKernel_apply_eq_setIntegral_closedBall_smul (hW : ContDiff ℝ 1 W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) (x : E) :
    ((fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x =
      ((2 * π * ‖x‖ ^ 2)⁻¹ * ∫ y in closedBall (0 : E) ‖x‖, W (‖y‖ ^ 2)) • J x := by
  rw [o.convolution_biotSavartKernel_eq_circularFlow hW hω hM, circularFlow_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [radialVortexProfile_norm_sq_eq hW.continuous hx]

/-- **The Lamb–Oseen vortex is the Biot–Savart velocity of a heat kernel.** For `τ > 0`, the
vorticity `Γ K_τ` has the Lamb–Oseen velocity of circulation `Γ` at heat time `τ`. -/
theorem lambOseenVelocity_eq_convolution_biotSavartKernel (Γ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    o.lambOseenVelocity Γ τ =
      (fun y : E ↦ Γ * heatKernel τ y) ⋆[lsmul ℝ ℝ] o.biotSavartKernel := by
  set W : ℝ → ℝ := fun s ↦ Γ * (exp (-s / (4 * τ)) / (4 * π * τ))
  have hW : ContDiff ℝ 1 W := by fun_prop
  have hω : (fun y : E ↦ Γ * heatKernel τ y) = fun y ↦ W (‖y‖ ^ 2) := by
    ext y
    rw [heatKernel_apply_of_finrank_eq_two Fact.out]
  -- both circulation functions vanish at `0` and have derivative `W / 2`
  have hd (r : ℝ) : HasDerivAt (fun r ↦ r * lambOseenProfile Γ τ r) (W r / 2) r := by
    have hdiff : DifferentiableAt ℝ (fun r ↦ r * lambOseenProfile Γ τ r) r :=
      differentiableAt_id.mul ((contDiff_lambOseenProfile Γ τ (n := 1)).differentiable
        one_ne_zero r)
    convert hdiff.hasDerivAt using 1
    rw [deriv_mul_lambOseenProfile Γ hτ.ne']
    simp only [W]
    field_simp
    ring
  have hprofile : radialVortexProfile W = lambOseenProfile Γ τ := by
    refine (contDiff_radialVortexProfile hW).continuous.ext_on (dense_compl_singleton 0)
      (contDiff_lambOseenProfile Γ τ (n := 0)).continuous fun s hs ↦ ?_
    refine mul_left_cancel₀ (show s ≠ 0 from hs) ?_
    rw [mul_radialVortexProfile, ← intervalIntegral.integral_div,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
        ((hW.continuous.div_const 2).intervalIntegrable _ _)]
    simp
  have hM (y : E) : |W (‖y‖ ^ 2)| ≤ |Γ| * (4 * π * τ)⁻¹ := by
    have h1 : exp (-‖y‖ ^ 2 / (4 * τ)) ≤ 1 :=
      exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖y‖])
        (by positivity))
    rw [abs_mul]
    gcongr
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) h1
  rw [hω, o.convolution_biotSavartKernel_eq_circularFlow hW (hω ▸
    (integrable_heatKernel hτ).const_mul Γ) hM, hprofile, lambOseenVelocity_eq_circularFlow]

/-- **A radial vortex is divergence free.** For a `C¹` function `W` with `ω(x) = W(‖x‖²)` bounded
and integrable, the velocity `u = ω ⋆ K` satisfies `div u = tr (Du(x)) = 0` at every point. -/
theorem trace_fderiv_convolution_biotSavartKernel (hW : ContDiff ℝ 1 W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) (x : E) :
    LinearMap.trace ℝ E
      (fderiv ℝ ((fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) = 0 := by
  rw [o.convolution_biotSavartKernel_eq_circularFlow hW hω hM]
  exact o.trace_fderiv_circularFlow ((contDiff_radialVortexProfile hW).differentiable
    one_ne_zero _)

/-- **A radial vortex is a stationary Euler flow.** For a `C¹` function `W` with `ω(x) = W(‖x‖²)`
bounded and integrable, the velocity `u = ω ⋆ K`, which is `C¹` and divergence free
(`Orientation.trace_fderiv_convolution_biotSavartKernel`), and the circular pressure
`p(x) = ½ ∫₀^{‖x‖²} ρ_W²` of `TauCeti.circularPressure` satisfy the stationary Euler momentum
equation `(u · ∇) u + ∇p = 0` at every point. -/
theorem fderiv_convolution_biotSavartKernel_apply_self_add_gradient_circularPressure
    (hW : ContDiff ℝ 1 W) (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2))
    (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) (x : E) :
    fderiv ℝ ((fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x
        (((fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) +
      ∇ (circularPressure (radialVortexProfile W)) x = 0 := by
  have hρ := contDiff_radialVortexProfile hW
  rw [o.convolution_biotSavartKernel_eq_circularFlow hW hω hM]
  exact o.fderiv_circularFlow_apply_self_add_gradient_circularPressure hρ.continuous
    (hρ.differentiable one_ne_zero _)

/-- **A radial vorticity is stationary.** For a `C¹` function `W` with `ω(x) = W(‖x‖²)` bounded and
integrable, the vorticity flux `ω u` of the velocity `u = ω ⋆ K` is solenoidal: the vorticity is
constant along the circular streamlines. So the transport term `∫ ω ⟪u, ∇φ⟫` of the weak vorticity
equation `∂ₜω + u · ∇ω = 0` vanishes for every test function `φ`. -/
theorem isSolenoidalOn_smul_convolution_biotSavartKernel (hW : ContDiff ℝ 1 W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) :
    IsSolenoidalOn volume ⊤ fun x : E ↦
      W (‖x‖ ^ 2) • ((fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x := by
  have h : (fun x : E ↦
      W (‖x‖ ^ 2) • ((fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) =
        o.circularFlow fun s ↦ W s * radialVortexProfile W s := by
    ext x
    rw [o.convolution_biotSavartKernel_eq_circularFlow hW hω hM, circularFlow_apply,
      circularFlow_apply, smul_smul]
  rw [h]
  exact o.isSolenoidalOn_circularFlow (hW.mul (contDiff_radialVortexProfile hW))

/-- The rotations by the angle `(t - a) ρ_W(‖x‖²)` are the rotations by `(t - a)` times the
vorticity enclosed by the circle through `x`, divided by `2π ‖x‖²`. -/
private theorem rotation_radialVortexProfile_eq (hW : Continuous W) (a t : ℝ) (x : E) :
    o.rotation (((t - a) * radialVortexProfile W (‖x‖ ^ 2) : ℝ) : Real.Angle) x =
      o.rotation (((t - a) * ((2 * π * ‖x‖ ^ 2)⁻¹ *
        ∫ y in closedBall (0 : E) ‖x‖, W (‖y‖ ^ 2)) : ℝ) : Real.Angle) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [radialVortexProfile_norm_sq_eq hW hx]

/-- **The flow of a radial vortex turns each circle rigidly.** For a `C¹` function `W` with
`ω(x) = W(‖x‖²)` bounded and integrable, the flow of the velocity `ω ⋆ K` from time `a` turns the
circle of radius `r` about the origin at the angular velocity `(1 / (2π r²)) ∫_{‖y‖ ≤ r} ω`. This
flow is unique: `Orientation.eq_rotation_of_isFlowOn_convolution_biotSavartKernel`. -/
theorem isFlowOn_convolution_biotSavartKernel_rotation (hW : ContDiff ℝ 1 W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) (a b : ℝ) :
    IsFlowOn (fun _ : ℝ ↦ (fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel)
      (fun t x ↦ o.rotation (((t - a) * ((2 * π * ‖x‖ ^ 2)⁻¹ *
        ∫ y in closedBall (0 : E) ‖x‖, W (‖y‖ ^ 2)) : ℝ) : Real.Angle) x) a b := by
  rw [o.convolution_biotSavartKernel_eq_circularFlow hW hω hM]
  simpa only [o.rotation_radialVortexProfile_eq hW.continuous] using
    o.isFlowOn_circularFlow (radialVortexProfile W) a b

/-- **Uniqueness of the flow of a radial vortex.** Every flow `ψ` of the velocity `ω ⋆ K` of a
radial vorticity `ω(x) = W(‖x‖²)`, with `W` of class `C¹` and `ω` bounded and integrable, turns
the circle of radius `r` about the origin at the angular velocity
`(1 / (2π r²)) ∫_{‖y‖ ≤ r} ω`. -/
theorem eq_rotation_of_isFlowOn_convolution_biotSavartKernel (hW : ContDiff ℝ 1 W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) {a b : ℝ}
    {ψ : ℝ → E → E}
    (hψ : IsFlowOn (fun _ : ℝ ↦ (fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ a b)
    {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    ψ t x = o.rotation (((t - a) * ((2 * π * ‖x‖ ^ 2)⁻¹ *
      ∫ y in closedBall (0 : E) ‖x‖, W (‖y‖ ^ 2)) : ℝ) : Real.Angle) x := by
  have hM' : ∀ᵐ y : E, ‖W (‖y‖ ^ 2)‖ ≤ M := .of_forall fun y ↦ hM y
  have hLL := o.logLipschitzWith_convolution_biotSavartKernel hω hM'
  exact congrFun ((o.isFlowOn_convolution_biotSavartKernel_rotation hW hω hM a b)
    |>.eqOn_of_logLipschitzWith (fun _ _ ↦ hLL) hψ ht).symm x

/-! ### Radial vorticities without regularity -/

section IsRadial

open ComplexConjugate

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a complex coordinate `f` in which the quarter turn is multiplication by `I`, the
Biot–Savart kernel is `K v = f⁻¹ ((I / 2π) conj ((f v)⁻¹))`. -/
private theorem biotSavartKernel_eq_symm_conj_inv {f : E ≃ₗᵢ[ℝ] ℂ}
    (hf : ∀ v, f (J v) = Complex.I * f v) (v : E) :
    o.biotSavartKernel v = f.symm ((Complex.I / (2 * π)) * conj (f v)⁻¹) := by
  apply f.injective
  rw [LinearIsometryEquiv.apply_symm_apply, biotSavartKernel_apply, map_smul, hf,
    ← f.norm_map v, Complex.real_smul]
  rcases eq_or_ne (f v) 0 with h | h
  · simp [h]
  rw [map_inv₀, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

/-- In a complex coordinate `f` in which the quarter turn is multiplication by `I`, the
Biot–Savart integrand at `x` is the image of the Cauchy integrand `ω y • (f x - f y)⁻¹` under a
real-linear isomorphism, so one is integrable when the other is. -/
private theorem integrable_smul_inv_sub {f : E ≃ₗᵢ[ℝ] ℂ} (hf : ∀ v, f (J v) = Complex.I * f v)
    {ω : E → ℝ} {x : E} (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) :
    Integrable fun y ↦ ω y • (f x - f y)⁻¹ := by
  -- `Ψ` inverts `c ↦ f⁻¹ ((I / 2π) conj c)`, which carries the Cauchy kernel to `K`.
  let Ψ : E →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    ((-(2 * π) * Complex.I) • (f.toContinuousLinearEquiv : E →L[ℝ] ℂ))
  have hΨ (v : E) : Ψ (o.biotSavartKernel v) = (f v)⁻¹ := by
    simp only [Ψ, o.biotSavartKernel_eq_symm_conj_inv hf, coe_comp, FunLike.coe_smul,
      Function.comp_apply, Pi.smul_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
      Complex.conjCLE_apply, smul_eq_mul, map_mul, Complex.conj_conj, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_div₀, map_ofNat]
    field_simp
    simp [neg_div]
  refine (Ψ.integrable_comp hx.integrable).congr (ae_of_all _ fun y ↦ ?_)
  simp only [lsmul_apply, map_smul, hΨ, map_sub]

/-- In a complex coordinate `f` in which the quarter turn is multiplication by `I`, the
Biot–Savart velocity is `(ω ⋆ K) x = f⁻¹ ((I / 2π) conj (∫ ω y • (f x - f y)⁻¹ dy))`. -/
private theorem convolution_biotSavartKernel_apply_eq_symm_conj {f : E ≃ₗᵢ[ℝ] ℂ}
    (hf : ∀ v, f (J v) = Complex.I * f v) {ω : E → ℝ} {x : E}
    (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x =
      f.symm ((Complex.I / (2 * π)) * conj (∫ y, ω y • (f x - f y)⁻¹)) := by
  let Φ : ℂ →L[ℝ] E := (f.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E).comp
    ((Complex.I / (2 * π)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  have hΦ (v : E) : o.biotSavartKernel v = Φ (f v)⁻¹ := by
    simp [Φ, o.biotSavartKernel_eq_symm_conj_inv hf]
  calc (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x
      = ∫ y, Φ (ω y • (f x - f y)⁻¹) := by
        simp only [convolution_lsmul, hΦ, map_sub, map_smul]
    _ = Φ (∫ y, ω y • (f x - f y)⁻¹) := Φ.integral_comp_comm (o.integrable_smul_inv_sub hf hx)
    _ = _ := by simp [Φ]

/-- **The velocity of a radial vorticity.** If `ω` is radial and the Biot–Savart
integral converges at `x`, then the velocity at `x` is the Biot–Savart kernel at `x` times the
total vorticity in the disc `‖y‖ < ‖x‖`:

`(ω ⋆ K) x = (∫_{‖y‖ < ‖x‖} ω y dy) K x`. -/
theorem convolution_biotSavartKernel_apply_eq_setIntegral_ball_smul {ω : E → ℝ}
    (hω : ω.IsRadial) {x : E}
    (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x = (∫ y in ball 0 ‖x‖, ω y) • o.biotSavartKernel x := by
  -- A complex coordinate `f` in which `J` is multiplication by `I`.
  let b := o.finOrthonormalBasis two_pos (Fact.out : finrank ℝ E = 2)
  let f : E ≃ₗᵢ[ℝ] ℂ := (Complex.isometryOfOrthonormal b).symm
  have hf : ∀ v, f (J v) = Complex.I * f v := o.rightAngleRotation_map_complex f (by
    rw [← o.finOrthonormalBasis_orientation two_pos Fact.out]
    exact Complex.map_isometryOfOrthonormal_symm_orientation b)
  -- The vorticity in the complex coordinate is radial, so Newton's theorem applies.
  let g : ℂ → ℂ := fun z ↦ (ω (f.symm z) : ℂ)
  have hg : g.IsRadial := (Function.isRadial_def g).2 fun {z w} h ↦ by
    have h' : ‖f.symm z‖ = ‖f.symm w‖ := by simpa using h
    simp only [g, (Function.isRadial_def ω).1 hω h']
  have hgf : (fun y ↦ ω y • (f x - f y)⁻¹) = (fun z ↦ (f x - z)⁻¹ • g z) ∘ f := by
    funext y
    simp [g, Complex.real_smul, mul_comm]
  have hmp := f.measurePreserving
  have hemb := f.toHomeomorph.measurableEmbedding
  have hint : Integrable fun z ↦ (f x - z)⁻¹ • g z := by
    rw [← hmp.integrable_comp_emb hemb, ← hgf]
    exact o.integrable_smul_inv_sub hf hx
  have hcx : ∫ y, ω y • (f x - f y)⁻¹ = ∫ z, (f x - z)⁻¹ • g z := by
    rw [hgf]
    exact hmp.integral_comp hemb fun z ↦ (f x - z)⁻¹ • g z
  have hball : ∫ z in ball 0 ‖f x‖, g z = ((∫ y in ball 0 ‖x‖, ω y : ℝ) : ℂ) := by
    rw [f.norm_map, integral_complex_ofReal, ← f.symm.measurePreserving.setIntegral_preimage_emb
      f.symm.toHomeomorph.measurableEmbedding, LinearIsometryEquiv.preimage_ball,
      LinearIsometryEquiv.symm_symm, map_zero]
  rw [o.convolution_biotSavartKernel_apply_eq_symm_conj hf hx, hcx,
    integral_sub_inv_smul_eq_inv_smul_setIntegral_ball hg hint, hball,
    o.biotSavartKernel_eq_symm_conj_inv hf, ← map_smul]
  congr 1
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.real_smul]
  ring

/-- **A radial vorticity drives a circular flow.** If `ω` is radial and the Biot–Savart integral
converges everywhere, then the velocity `ω ⋆ K` is the circular flow
`x ↦ ρ(‖x‖²) J x` with angular velocity profile `ρ(s) = (2π s)⁻¹ ∫_{‖y‖ < √s} ω y dy`. -/
theorem convolution_biotSavartKernel_eq_circularFlow_of_isRadial {ω : E → ℝ}
    (hω : ω.IsRadial)
    (hx : ∀ x, ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) :
    ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel =
      o.circularFlow fun s ↦ (2 * π * s)⁻¹ * ∫ y in ball 0 √s, ω y := by
  funext x
  rw [o.convolution_biotSavartKernel_apply_eq_setIntegral_ball_smul hω (hx x), circularFlow_apply,
    biotSavartKernel_apply, smul_smul, Real.sqrt_sq (norm_nonneg x), mul_comm]

/-- **The flow of a radial vorticity is a differential rotation.** If `ω` is radial and the
Biot–Savart integral converges everywhere, then the flow of the velocity `ω ⋆ K` turns each
circle `‖x‖ = r` rigidly at the angular velocity `(2π r²)⁻¹ ∫_{‖y‖ < r} ω y dy`. -/
theorem isFlowOn_convolution_biotSavartKernel_of_isRadial {ω : E → ℝ}
    (hω : ω.IsRadial)
    (hx : ∀ x, ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) (a b : ℝ) :
    IsFlowOn (fun _ ↦ ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel)
      (fun t x ↦ o.rotation
        (((t - a) * ((2 * π * ‖x‖ ^ 2)⁻¹ * ∫ y in ball 0 ‖x‖, ω y) : ℝ) : Real.Angle) x) a b := by
  rw [o.convolution_biotSavartKernel_eq_circularFlow_of_isRadial hω hx]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    o.isFlowOn_circularFlow (fun s ↦ (2 * π * s)⁻¹ * ∫ y in ball 0 √s, ω y) a b

end IsRadial

end Orientation
