/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Analysis.PDE.Incompressible.LambOseen
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Complex.Pompeiu.Radial
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.Circle.Reciprocal
import TauCeti.MeasureTheory.Integral.Radial.Plane
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial vortices in the plane

In an oriented Euclidean plane with quarter turn `J`, a radial vorticity `ω` induces a circular
flow: at every point `x` where its Biot–Savart integral converges, the velocity `ω ⋆ K` is

`(ω ⋆ K)(x) = (1 / (2π ‖x‖²)) (∫_{‖y‖ ≤ ‖x‖} ω) J x`,

so each circle about the origin turns rigidly, at the angular velocity given by the total vorticity
it encloses, counterclockwise where that vorticity is positive. The velocity at `x` is that of the
circulation inside the circle through `x`, placed at the origin; the vorticity outside that circle
does not contribute. For a radial vorticity `ω(x) = W(‖x‖²)` with `W` continuous and `ω`
bounded and integrable, in the notation of
`TauCeti/Analysis/PDE/Incompressible/CircularFlow.lean`, `ω ⋆ K` is the circular flow with the
angular velocity profile `ρ_W(s) = ½ ∫₀¹ W(s t) dt`, whose circulation function is
`s ρ_W(s) = ½ ∫₀ˢ W`.

## Main results

* `TauCeti.radialVortexProfile`: the profile `ρ_W`, with `TauCeti.mul_radialVortexProfile`.
* `Orientation.scalarVorticity_circularFlow_radialVortexProfile`: the circular flow with profile
  `ρ_W` has scalar vorticity `W(‖x‖²)`.
* `Orientation.convolution_biotSavartKernel_eq_circularFlow`: for a continuous profile `W` with
  `ω = W(‖·‖²)` bounded and integrable, `ω ⋆ K` is this circular flow, at every point.
* `Orientation.convolution_biotSavartKernel_apply_eq_setIntegral_closedBall_smul`: the formula
  above, for any radial `ω` whose Biot–Savart integral converges at `x`.
* `Orientation.areaForm_convolution_biotSavartKernel`,
  `Orientation.areaForm_convolution_biotSavartKernel_nonneg`: for a radial `ω` whose Biot–Savart
  integral converges at `x`, the angular velocity of the circle through `x` is
  `(1 / (2π ‖x‖²)) ∫_{‖y‖ ≤ ‖x‖} ω`, so the flow of a nonnegative radial vorticity is
  counterclockwise at every such point.
* `Complex.intervalIntegral_biotSavartKernel_sub_circleMap_of_abs_lt_norm`,
  `Complex.intervalIntegral_biotSavartKernel_sub_circleMap_of_norm_lt_abs`: the planar shell
  theorem. A uniform vortex ring induces the velocity of its circulation placed at its centre
  outside it, and no velocity inside it.
* `Orientation.isFlowOn_convolution_biotSavartKernel_rotation` and
  `Orientation.eq_rotation_of_isFlowOn_convolution_biotSavartKernel`: for a radial `ω` whose
  Biot–Savart integral converges everywhere, the flow of `ω ⋆ K` turns the circle of radius `r` at
  the angular velocity `(1 / (2π r²)) ∫_{‖y‖ ≤ r} ω`; for bounded integrable `ω` it is the only
  flow.
* `Orientation.lambOseenVelocity_eq_convolution_biotSavartKernel`: for `ω = Γ K_τ` the velocity is
  the Lamb–Oseen velocity.

The remaining results assume a `C¹` profile `W` with `ω = W(‖·‖²)` bounded and integrable:

* `Orientation.trace_fderiv_convolution_biotSavartKernel`,
  `Orientation.fderiv_convolution_biotSavartKernel_apply_self_add_gradient_circularPressure`:
  `ω ⋆ K` with the circular pressure is a stationary solution of the Euler equations.
* `Orientation.isSolenoidalOn_smul_convolution_biotSavartKernel`: the vorticity flux `ω u` is
  divergence free, so the vorticity is transported trivially: `∫ ω ⟪u, ∇φ⟫ = 0` for every test
  function `φ`.

## The argument for a general radial vorticity

Identify the plane with `ℂ` by an orientation-preserving isometry, under which
`K w = (i / 2π) conj (w⁻¹)`. In polar coordinates the velocity is an integral over circles
`|y| = r`. The average of the Cauchy kernel `y ↦ (y - x)⁻¹` over such a circle is `-x⁻¹` if
`r < |x|` and `0` if `r > |x|` (`Complex.circleAverage_sub_inv_of_notMem_closedBall`,
`Complex.circleAverage_sub_inv_of_mem_ball`), which gives the shell theorem. This is the planar
analogue of Newton's theorem on the attraction of spherical shells, and integrating it over the
radii gives the formula
(`Function.IsRadial.integral_sub_inv_smul_eq_inv_smul_setIntegral_ball`). The results for
`ω = W(‖·‖²)` follow from the formula; the Biot–Savart law is not used.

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

end Plane

end TauCeti

namespace Complex

open scoped ComplexConjugate

attribute [local instance] Complex.finrank_real_complex_fact

/-- The angular integral of the Biot–Savart kernel `y ↦ K (x - y)` of `ℂ` over the circle
`circleMap 0 r` is `i / (2π)` times the conjugate of minus the angular integral of the Cauchy kernel
`y ↦ (y - x)⁻¹`. -/
private theorem intervalIntegral_biotSavartKernel_sub_circleMap (x : ℂ) (r : ℝ) :
    ∫ θ in -π..π, Complex.orientation.biotSavartKernel (x - circleMap 0 r θ) =
      I / (2 * π) * conj (-∫ θ in -π..π, (circleMap 0 r θ - x)⁻¹) := by
  simp_rw [biotSavartKernel_eq_mul_conj_inv, intervalIntegral.integral_const_mul,
    intervalIntegral.intervalIntegral_conj, ← neg_sub _ x, inv_neg, intervalIntegral.integral_neg]

/-- The angular integral of the Biot–Savart kernel `y ↦ K (x - y)` of `ℂ` over a circle
`|y| = |r|` with `|r| < |x|` is `2π K x`: the velocity at `x` of a uniform vortex ring that `x`
lies outside is that of its total circulation placed at the centre. -/
theorem intervalIntegral_biotSavartKernel_sub_circleMap_of_abs_lt_norm {x : ℂ} {r : ℝ}
    (h : |r| < ‖x‖) :
    ∫ θ in -π..π, Complex.orientation.biotSavartKernel (x - circleMap 0 r θ) =
      (2 * π) • Complex.orientation.biotSavartKernel x := by
  have hx : x ∉ closedBall 0 |r| := by simpa using h
  have havg := circleAverage_sub_inv_of_notMem_closedBall hx
  rw [TauCeti.circleAverage_eq_integral_neg_pi_pi, inv_smul_eq_iff₀ (by positivity)] at havg
  rw [intervalIntegral_biotSavartKernel_sub_circleMap, havg, biotSavartKernel_eq_mul_conj_inv x]
  simp only [zero_sub, inv_neg, real_smul, map_mul, map_neg, conj_ofReal]
  ring

/-- The angular integral of the Biot–Savart kernel `y ↦ K (x - y)` of `ℂ` over a circle
`|y| = |r|` that encloses `x` vanishes: a uniform vortex ring induces no velocity inside it. -/
theorem intervalIntegral_biotSavartKernel_sub_circleMap_of_norm_lt_abs {x : ℂ} {r : ℝ}
    (h : ‖x‖ < |r|) :
    ∫ θ in -π..π, Complex.orientation.biotSavartKernel (x - circleMap 0 r θ) = 0 := by
  have hx : x ∈ ball 0 |r| := by simpa using h
  have havg := circleAverage_sub_inv_of_mem_ball hx
  rw [TauCeti.circleAverage_eq_integral_neg_pi_pi, smul_eq_zero_iff_right (by positivity)] at havg
  rw [intervalIntegral_biotSavartKernel_sub_circleMap, havg, neg_zero, map_zero, mul_zero]

/-- The radial formula on `ℂ`. Since `K w = (i / 2π) conj (w⁻¹)`, this is Newton's theorem
`Function.IsRadial.integral_sub_inv_smul_eq_inv_smul_setIntegral_ball` for the Cauchy kernel. -/
private theorem integral_smul_biotSavartKernel_sub_of_radial {ω : ℂ → ℝ}
    (hω : ∀ z w : ℂ, ‖z‖ = ‖w‖ → ω z = ω w) {x : ℂ}
    (hint : Integrable fun z ↦ ω z • Complex.orientation.biotSavartKernel (x - z)) :
    ∫ z, ω z • Complex.orientation.biotSavartKernel (x - z) =
      (∫ z in closedBall 0 ‖x‖, ω z) • Complex.orientation.biotSavartKernel x := by
  -- The Biot–Savart integrand is `i / 2π` times the conjugate of the Cauchy integrand.
  have hK (z : ℂ) : ω z • Complex.orientation.biotSavartKernel (x - z) =
      I / (2 * π) * conj ((x - z)⁻¹ • (ω z : ℂ)) := by
    rw [biotSavartKernel_eq_mul_conj_inv, smul_eq_mul, map_mul, conj_ofReal, real_smul]
    ring
  have hrad : (fun z ↦ (ω z : ℂ)).IsRadial :=
    (Function.isRadial_def _).2 fun h ↦ by rw [hω _ _ h]
  have hcauchy : Integrable fun z ↦ (x - z)⁻¹ • (ω z : ℂ) := by
    refine (conjCLE.toContinuousLinearMap.integrable_comp (hint.const_mul (2 * π / I))).congr
      (ae_of_all _ fun z ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, hK, ← mul_assoc, map_mul, conj_conj]
    rw [← map_mul, div_mul_div_comm, mul_comm (2 * π : ℂ) I, div_self (by simp [pi_ne_zero]),
      map_one, one_mul]
  simp_rw [hK]
  -- The circle through `x` is null, so the open and the closed disc carry the same vorticity.
  rw [integral_const_mul, integral_conj,
    hrad.integral_sub_inv_smul_eq_inv_smul_setIntegral_ball hcauchy,
    integral_complex_ofReal, setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 ‖x‖),
    biotSavartKernel_eq_mul_conj_inv x, real_smul, smul_eq_mul, map_mul, conj_ofReal]
  ring

end Complex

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

section RadialVorticity

attribute [local instance] Complex.finrank_real_complex_fact

variable {ω : E → ℝ} {x : E}

/-- **The velocity of a radial vortex.** If `ω y` depends only on `‖y‖` and the Biot–Savart
integral of `ω` converges at `x`, then the velocity at `x` is that of the circulation inside the
circle through `x`, placed at the origin:

`(ω ⋆ K)(x) = (∫_{‖y‖ ≤ ‖x‖} ω) K x = (1 / (2π ‖x‖²)) (∫_{‖y‖ ≤ ‖x‖} ω) J x`,

a counterclockwise rotation of each circle about the origin when `ω ≥ 0`
(`Orientation.areaForm_convolution_biotSavartKernel_nonneg`). No regularity of `ω` is assumed. -/
theorem convolution_biotSavartKernel_apply_eq_setIntegral_closedBall_smul
    (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω y = ω z)
    (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x =
      ((2 * π * ‖x‖ ^ 2)⁻¹ * ∫ y in closedBall (0 : E) ‖x‖, ω y) • J x := by
  rw [mul_comm _ (∫ y in closedBall (0 : E) ‖x‖, ω y), ← smul_smul, ← biotSavartKernel_apply]
  -- Transport to `ℂ` by an orientation-preserving isometry `f`.
  obtain ⟨f, hf⟩ : ∃ f : E ≃ₗᵢ[ℝ] ℂ,
      Orientation.map (Fin 2) f.toLinearEquiv o = Complex.orientation := by
    set b := o.finOrthonormalBasis (by norm_num) Fact.out
    refine ⟨(Complex.isometryOfOrthonormal b).symm, ?_⟩
    rw [← Complex.map_isometryOfOrthonormal_symm_orientation b, o.finOrthonormalBasis_orientation]
  have hK (w : E) : f (o.biotSavartKernel w) = Complex.orientation.biotSavartKernel (f w) := by
    rw [← hf, o.biotSavartKernel_map]
  have hmp : MeasurePreserving f.symm := f.symm.measurePreserving
  have hemb : MeasurableEmbedding f.symm := f.symm.toHomeomorph.measurableEmbedding
  have hxint : Integrable fun y ↦ ω y • o.biotSavartKernel (x - y) := by
    simpa only [lsmul_apply] using hx.integrable
  have hint : Integrable fun z ↦ ω (f.symm z) • Complex.orientation.biotSavartKernel (f x - z) := by
    refine ((f.integrable_comp_iff (φ := (fun y ↦ ω y • o.biotSavartKernel (x - y)) ∘ f.symm)).2
      ((hmp.integrable_comp_emb hemb).2 hxint)).congr (ae_of_all _ fun z ↦ ?_)
    simp [hK]
  have hpre : f.symm ⁻¹' closedBall 0 ‖x‖ = closedBall 0 ‖f x‖ := by
    rw [f.symm.preimage_closedBall, LinearIsometryEquiv.symm_symm, map_zero, f.norm_map]
  have hcomm : f (∫ y, ω y • o.biotSavartKernel (x - y)) =
      ∫ y, f (ω y • o.biotSavartKernel (x - y)) :=
    (f.toLinearIsometry.integral_comp_comm _).symm
  apply f.injective
  rw [convolution_lsmul, hcomm, ← hmp.integral_comp hemb, map_smul, hK,
    ← hmp.setIntegral_preimage_emb hemb, hpre]
  simp_rw [map_smul, hK, map_sub, LinearIsometryEquiv.apply_symm_apply]
  exact Complex.integral_smul_biotSavartKernel_sub_of_radial
    (fun z w h ↦ hω _ _ (by simpa using h)) hint

/-- At every point `x` where the Biot–Savart integral of a radial vorticity `ω` converges, its
velocity turns the circle through `x` at the angular velocity `(1 / (2π ‖x‖²)) ∫_{‖y‖ ≤ ‖x‖} ω`
about the origin: its area form with the position `x` is the circulation inside the circle through
`x`, divided by `2π`. -/
theorem areaForm_convolution_biotSavartKernel (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω y = ω z)
    (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) :
    o.areaForm x ((ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) =
      (2 * π)⁻¹ * ∫ y in closedBall 0 ‖x‖, ω y := by
  rw [o.convolution_biotSavartKernel_apply_eq_setIntegral_closedBall_smul hω hx, map_smul,
    smul_eq_mul, areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne x 0 with rfl | hx0
  · have := nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = 2)
    simp [closedBall_zero, measure_singleton]
  · field_simp

/-- **The Biot–Savart flow of a nonnegative radial vorticity is counterclockwise**: if `ω` is
almost everywhere nonnegative, its velocity has a nonnegative component along `J x` at every point
where the Biot–Savart integral converges. -/
theorem areaForm_convolution_biotSavartKernel_nonneg (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω y = ω z)
    (hω₀ : 0 ≤ᵐ[volume] ω) (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) :
    0 ≤ o.areaForm x ((ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) := by
  rw [o.areaForm_convolution_biotSavartKernel hω hx]
  exact mul_nonneg (by positivity) (setIntegral_nonneg_of_ae hω₀)

/-- **The flow of a radial vortex turns each circle rigidly.** If `ω y` depends only on `‖y‖`
and the Biot–Savart integral of `ω` converges everywhere, then the flow of the velocity `ω ⋆ K`
from time `a` turns the circle of radius `r` about the origin at the angular velocity
`(1 / (2π r²)) ∫_{‖y‖ ≤ r} ω`. For bounded integrable `ω` this flow is unique:
`Orientation.eq_rotation_of_isFlowOn_convolution_biotSavartKernel`. -/
theorem isFlowOn_convolution_biotSavartKernel_rotation (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω y = ω z)
    (hx : ∀ x, ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) (a b : ℝ) :
    IsFlowOn (fun _ : ℝ ↦ ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel)
      (fun t x ↦ o.rotation (((t - a) * ((2 * π * ‖x‖ ^ 2)⁻¹ *
        ∫ y in closedBall (0 : E) ‖x‖, ω y) : ℝ) : Real.Angle) x) a b := by
  -- `ω ⋆ K` is the circular flow with profile `ρ(s) = (2π s)⁻¹ ∫_{‖y‖ ≤ √s} ω`.
  have h : ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel =
      o.circularFlow fun s ↦ (2 * π * s)⁻¹ * ∫ y in closedBall (0 : E) √s, ω y := by
    funext x
    rw [o.convolution_biotSavartKernel_apply_eq_setIntegral_closedBall_smul hω (hx x),
      circularFlow_apply, Real.sqrt_sq (norm_nonneg x)]
  rw [h]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    o.isFlowOn_circularFlow (fun s ↦ (2 * π * s)⁻¹ * ∫ y in closedBall (0 : E) √s, ω y) a b

/-- **Uniqueness of the flow of a radial vortex.** Every flow `ψ` of the velocity `ω ⋆ K` of a
bounded integrable vorticity `ω` such that `ω y` depends only on `‖y‖` turns the circle of
radius `r` about the origin at the angular velocity `(1 / (2π r²)) ∫_{‖y‖ ≤ r} ω`. -/
theorem eq_rotation_of_isFlowOn_convolution_biotSavartKernel
    (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω y = ω z) (hint : Integrable ω) (hM : ∀ᵐ y, ‖ω y‖ ≤ M)
    {a b : ℝ} {ψ : ℝ → E → E}
    (hψ : IsFlowOn (fun _ : ℝ ↦ ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ a b)
    {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    ψ t x = o.rotation (((t - a) * ((2 * π * ‖x‖ ^ 2)⁻¹ *
      ∫ y in closedBall (0 : E) ‖x‖, ω y) : ℝ) : Real.Angle) x := by
  have hLL := o.logLipschitzWith_convolution_biotSavartKernel hint hM
  exact congrFun ((o.isFlowOn_convolution_biotSavartKernel_rotation hω
    (o.convolutionExistsAt_biotSavartKernel hint hM) a b)
    |>.eqOn_of_logLipschitzWith (fun _ _ ↦ hLL) hψ ht).symm x

end RadialVorticity

/-- **The Biot–Savart velocity of a radial vorticity is a circular flow.** Let `W` be continuous,
and let the radial vorticity `ω(x) = W(‖x‖²)` be bounded and integrable. Then, at every point,
`ω ⋆ K` is the circular flow `x ↦ ρ_W(‖x‖²) J x` with the profile
`ρ_W(s) = ½ ∫₀¹ W(s t) dt` of `TauCeti.radialVortexProfile`. -/
theorem convolution_biotSavartKernel_eq_circularFlow (hW : Continuous W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) :
    (fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel =
      o.circularFlow (radialVortexProfile W) := by
  funext x
  rw [o.convolution_biotSavartKernel_apply_eq_setIntegral_closedBall_smul
      (fun y z h ↦ by rw [h]) (o.convolutionExistsAt_biotSavartKernel hω
        (.of_forall fun y ↦ hM y) x), circularFlow_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [radialVortexProfile_norm_sq_eq hW hx]

/-- **The Lamb–Oseen vortex is the Biot–Savart velocity of a heat kernel.** For `τ ≥ 0`, the
vorticity `Γ K_τ` has the Lamb–Oseen velocity of circulation `Γ` at heat time `τ`; at `τ = 0` both
are `0`. -/
theorem lambOseenVelocity_eq_convolution_biotSavartKernel (Γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    o.lambOseenVelocity Γ τ =
      (fun y : E ↦ Γ * heatKernel τ y) ⋆[lsmul ℝ ℝ] o.biotSavartKernel := by
  rcases hτ.eq_or_lt with rfl | hτ
  · ext x
    simp [lambOseenVelocity_apply, heatKernel_apply_of_finrank_eq_two (E := E) Fact.out,
      convolution_def]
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
    rw [deriv_mul_lambOseenProfile]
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
  rw [hω, o.convolution_biotSavartKernel_eq_circularFlow hW.continuous (hω ▸
    (integrable_heatKernel hτ).const_mul Γ) hM, hprofile, lambOseenVelocity_eq_circularFlow]

/-- **A radial vortex is divergence free.** For a `C¹` function `W` with `ω(x) = W(‖x‖²)` bounded
and integrable, the velocity `u = ω ⋆ K` satisfies `div u = tr (Du(x)) = 0` at every point. -/
theorem trace_fderiv_convolution_biotSavartKernel (hW : ContDiff ℝ 1 W)
    (hω : Integrable fun y : E ↦ W (‖y‖ ^ 2)) (hM : ∀ y : E, |W (‖y‖ ^ 2)| ≤ M) (x : E) :
    LinearMap.trace ℝ E
      (fderiv ℝ ((fun y : E ↦ W (‖y‖ ^ 2)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) = 0 := by
  rw [o.convolution_biotSavartKernel_eq_circularFlow hW.continuous hω hM]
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
  rw [o.convolution_biotSavartKernel_eq_circularFlow hW.continuous hω hM]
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
    rw [o.convolution_biotSavartKernel_eq_circularFlow hW.continuous hω hM, circularFlow_apply,
      circularFlow_apply, smul_smul]
  rw [h]
  exact o.isSolenoidalOn_circularFlow (hW.mul (contDiff_radialVortexProfile hW))

end Orientation
