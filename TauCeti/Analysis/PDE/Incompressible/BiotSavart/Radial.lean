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
import TauCeti.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Biot–Savart velocity of a radial vorticity

In an oriented Euclidean plane with quarter turn `J`, let `K x = J x / (2π ‖x‖²)` be the
Biot–Savart kernel (`Orientation.biotSavartKernel`). If the vorticity `ω` is radial, so that
`ω y` depends only on `‖y‖`, then its velocity `u = ω ⋆ K` is a circular flow: at every point
`x` where the Biot–Savart integral converges,

`u x = (∫_{‖y‖ ≤ ‖x‖} ω) K x = (1 / (2π ‖x‖²)) (∫_{‖y‖ ≤ ‖x‖} ω) J x`

(`Orientation.convolution_biotSavartKernel_eq_setIntegral_smul`). The velocity at `x` is
determined by the circulation inside the circle through `x`, as if it were concentrated at the
origin; the vorticity outside that circle does not contribute. Each circle `‖x‖ = ρ` rotates
rigidly at the angular velocity `(1 / (2π ρ²)) ∫_{‖y‖ ≤ ρ} ω`. In particular the flow of a
nonnegative radial vorticity is counterclockwise, that is, in the direction of `J x`
(`Orientation.areaForm_convolution_biotSavartKernel_nonneg`).

For the heat kernel `K_τ`, the circulation of `Γ K_τ` inside the circle of radius `ρ` is
`Γ (1 - exp (-ρ² / (4τ)))`, so the velocity of the vorticity `Γ K_τ` is the Lamb–Oseen vortex
(`Orientation.convolution_mul_heatKernel_biotSavartKernel_eq_lambOseenVelocity`).

## The argument

Identify the plane with `ℂ` by an orientation-preserving isometry, under which
`K w = (i / 2π) conj (w⁻¹)`. In polar coordinates the velocity is an integral over circles
`|y| = r`. The average of the Cauchy kernel `y ↦ (y - x)⁻¹` over such a circle is `-x⁻¹` if
`r < |x|` and `0` if `r > |x|` (`Complex.circleAverage_sub_inv_of_notMem_closedBall`,
`Complex.circleAverage_sub_inv_of_mem_ball`). So the circle of radius `r` contributes the
velocity of its total vorticity placed at the origin when it lies inside the circle through `x`,
and nothing when it lies outside
(`Complex.intervalIntegral_biotSavartKernel_sub_circleMap_of_abs_lt_norm`,
`Complex.intervalIntegral_biotSavartKernel_sub_circleMap_of_norm_lt_abs`). This is the planar
analogue of Newton's theorem on the attraction of spherical shells.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), §2.2.1 (radial vorticity and circular flows).
* C. W. Oseen, *Über Wirbelbewegung in einer reibenden Flüssigkeit*, Ark. Mat. Astro. Fys. 7
  (1912).
-/

public section

open Complex Metric Real MeasureTheory Set ContinuousLinearMap
open scoped ComplexConjugate Convolution

attribute [local instance] Complex.finrank_real_complex_fact

namespace Complex

/-- On `ℂ`, the Biot–Savart kernel is `i / (2π)` times the conjugate of the Cauchy kernel. -/
private theorem biotSavartKernel_eq_mul_conj_inv (w : ℂ) :
    Complex.orientation.biotSavartKernel w = I / (2 * π) * conj w⁻¹ := by
  rw [Orientation.biotSavartKernel_apply, Complex.rightAngleRotation, map_inv₀, inv_def, conj_conj,
    normSq_eq_norm_sq, norm_conj, real_smul]
  push_cast
  field_simp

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
  simp_rw [biotSavartKernel_eq_mul_conj_inv, intervalIntegral.integral_const_mul,
    intervalIntegral.intervalIntegral_conj, ← neg_sub _ x, inv_neg, intervalIntegral.integral_neg]
  rw [havg]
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
  simp_rw [biotSavartKernel_eq_mul_conj_inv, intervalIntegral.integral_const_mul,
    intervalIntegral.intervalIntegral_conj, ← neg_sub _ x, inv_neg, intervalIntegral.integral_neg,
    havg, neg_zero, map_zero, mul_zero]

/-- The radial formula on `ℂ`, assuming integrability on the disc. -/
private theorem integral_smul_biotSavartKernel_sub_of_radial {ω : ℂ → ℝ}
    (hω : ∀ z w : ℂ, ‖z‖ = ‖w‖ → ω z = ω w) {x : ℂ}
    (hint : Integrable fun z ↦ ω z • Complex.orientation.biotSavartKernel (x - z))
    (hball : IntegrableOn ω (closedBall 0 ‖x‖)) :
    ∫ z, ω z • Complex.orientation.biotSavartKernel (x - z) =
      (∫ z in closedBall 0 ‖x‖, ω z) • Complex.orientation.biotSavartKernel x := by
  -- On the circle of radius `r ≥ 0`, the vorticity takes its value at `r`.
  have hrad {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ω (circleMap 0 r θ) = ω r :=
    hω _ _ (by simp [norm_circleMap_zero, abs_of_nonneg hr])
  -- Each circle of radius `r ≠ ‖x‖` contributes `2π r ω(r) K x` if `r < ‖x‖`, and `0` otherwise.
  have hslice : ∀ᵐ r : ℝ, r ∈ Ioi 0 →
      r • ∫ θ in -π..π,
          ω (circleMap 0 r θ) • Complex.orientation.biotSavartKernel (x - circleMap 0 r θ) =
        (Iio ‖x‖).indicator
          (fun r ↦ (2 * π * (r * ω r)) • Complex.orientation.biotSavartKernel x) r := by
    filter_upwards [Measure.ae_ne volume ‖x‖] with r hrx hr
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [intervalIntegral.integral_congr (g := fun θ ↦
        ω r • Complex.orientation.biotSavartKernel (x - circleMap 0 r θ))
      fun θ _ ↦ by rw [hrad hr0], intervalIntegral.integral_smul]
    rcases hrx.lt_or_gt with h | h
    · rw [indicator_of_mem (mem_Iio.2 h),
        intervalIntegral_biotSavartKernel_sub_circleMap_of_abs_lt_norm (by rwa [abs_of_nonneg hr0]),
        smul_smul, smul_smul]
      congr 1
      ring
    · rw [indicator_of_notMem (by simpa using h.le),
        intervalIntegral_biotSavartKernel_sub_circleMap_of_norm_lt_abs (by rwa [abs_of_nonneg hr0]),
        smul_zero, smul_zero]
  have hdisk : closedBall (0 : ℂ) ‖x‖ = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ‖x‖} := by
    ext z
    simp
  rw [hint.integral_eq_integral_circleMap 0, setIntegral_congr_ae measurableSet_Ioi hslice,
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_smul_const, hdisk,
    TauCeti.integral_annulus_eq_integral_circleMap le_rfl (norm_nonneg x) (hdisk ▸ hball),
    intervalIntegral.integral_of_le (norm_nonneg x), ← integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  rw [intervalIntegral.integral_congr (g := fun _ ↦ ω r) fun θ _ ↦ by rw [hrad hr.1.le],
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

end Complex

namespace Orientation

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω : E → ℝ} {x : E}

/-- If the Biot–Savart integral of `ω` converges at `x`, then `ω` is integrable on the closed disc
of radius `‖x‖`, on which `‖K (x - y)‖ ≥ 1 / (4π ‖x‖)`. -/
private theorem integrableOn_closedBall_of_convolutionExistsAt
    (h : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) :
    IntegrableOn ω (closedBall 0 ‖x‖) := by
  have := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  -- Off `y = x`, `ω y = (2π ‖x - y‖)² ⟪K (x - y), ω y • K (x - y)⟫`, and on the disc the factor
  -- `(2π ‖x - y‖)² ‖K (x - y)‖ = 2π ‖x - y‖` is at most `4π ‖x‖`.
  set g : E → E := fun y ↦ ω y • o.biotSavartKernel (x - y)
  have hg : Integrable g := h
  set h₀ : E → ℝ := fun y ↦ (2 * π * ‖x - y‖) ^ 2 * inner ℝ (o.biotSavartKernel (x - y)) (g y)
  have hω : h₀ =ᵐ[volume] ω := by
    filter_upwards [Measure.ae_ne volume x] with y hy
    have hxy : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy.symm)
    simp only [h₀, g, inner_smul_right, real_inner_self_eq_norm_sq, norm_biotSavartKernel]
    field_simp
  refine (Integrable.mono' ((hg.norm.const_mul (4 * π * ‖x‖)).integrableOn) ?_ ?_).congr
    hω.restrict
  · have hc : Continuous fun y : E ↦ (2 * π * ‖x - y‖) ^ 2 := by fun_prop
    have hK : Measurable fun y : E ↦ o.biotSavartKernel (x - y) := by fun_prop
    exact (hc.aestronglyMeasurable.mul
      (AEStronglyMeasurable.inner hK.aestronglyMeasurable hg.aestronglyMeasurable)).restrict
  · refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun y hy ↦ ?_)
    have hy' : ‖x - y‖ ≤ 2 * ‖x‖ := by
      rw [mem_closedBall, dist_zero_right] at hy
      linarith [norm_sub_le x y]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * π * ‖x - y‖) ^ 2 * |inner ℝ (o.biotSavartKernel (x - y)) (g y)|
        ≤ (2 * π * ‖x - y‖) ^ 2 * ((2 * π * ‖x - y‖)⁻¹ * ‖g y‖) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_biotSavartKernel])
      _ = 2 * π * ‖g y‖ * ‖x - y‖ := by
          rcases eq_or_ne ‖x - y‖ 0 with h0 | h0
          · simp [h0]
          · field_simp
      _ ≤ 2 * π * ‖g y‖ * (2 * ‖x‖) := by gcongr
      _ = 4 * π * ‖x‖ * ‖g y‖ := by ring

/-- **The Biot–Savart velocity of a radial vorticity.** If `ω y` depends only on `‖y‖` and the
Biot–Savart integral of `ω` converges at `x`, then the velocity at `x` is that of the circulation
inside the circle through `x`, placed at the origin:
`(ω ⋆ K) x = (∫_{‖y‖ ≤ ‖x‖} ω) K x = (1 / (2π ‖x‖²)) (∫_{‖y‖ ≤ ‖x‖} ω) J x`. -/
theorem convolution_biotSavartKernel_eq_setIntegral_smul
    (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω y = ω z)
    (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x =
      (∫ y in closedBall 0 ‖x‖, ω y) • o.biotSavartKernel x := by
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
  have hint : Integrable fun z ↦ ω (f.symm z) • Complex.orientation.biotSavartKernel (f x - z) := by
    refine ((f.integrable_comp_iff (φ := (fun y ↦ ω y • o.biotSavartKernel (x - y)) ∘ f.symm)).2
      ((hmp.integrable_comp_emb hemb).2 hx)).congr (ae_of_all _ fun z ↦ ?_)
    simp [hK]
  have hpre : f.symm ⁻¹' closedBall 0 ‖x‖ = closedBall 0 ‖f x‖ := by
    rw [f.symm.preimage_closedBall, LinearIsometryEquiv.symm_symm, map_zero, f.norm_map]
  have hball : IntegrableOn (ω ∘ f.symm) (closedBall 0 ‖f x‖) := by
    rw [← hpre, hmp.integrableOn_comp_preimage hemb]
    exact o.integrableOn_closedBall_of_convolutionExistsAt hx
  have hcomm : f (∫ y, ω y • o.biotSavartKernel (x - y)) =
      ∫ y, f (ω y • o.biotSavartKernel (x - y)) :=
    (f.toLinearIsometry.integral_comp_comm _).symm
  apply f.injective
  rw [convolution_lsmul, hcomm, ← hmp.integral_comp hemb, map_smul, hK,
    ← hmp.setIntegral_preimage_emb hemb, hpre]
  simp_rw [map_smul, hK, map_sub, LinearIsometryEquiv.apply_symm_apply]
  exact Complex.integral_smul_biotSavartKernel_sub_of_radial
    (fun z w h ↦ hω _ _ (by simpa using h)) hint hball

/-- The Biot–Savart velocity of a radial vorticity is a circular flow, of angular velocity
`(1 / (2π ‖x‖²)) ∫_{‖y‖ ≤ ‖x‖} ω` about the origin: its area form with the position `x` is the
circulation inside the circle through `x`, divided by `2π`. -/
theorem areaForm_convolution_biotSavartKernel (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω y = ω z)
    (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) :
    o.areaForm x ((ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) =
      (2 * π)⁻¹ * ∫ y in closedBall 0 ‖x‖, ω y := by
  rw [o.convolution_biotSavartKernel_eq_setIntegral_smul hω hx, map_smul, smul_eq_mul,
    biotSavartKernel_apply, map_smul, areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq,
    smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx0
  · have := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
    simp [closedBall_zero, measure_singleton]
  · field_simp

/-- **The Biot–Savart flow of a nonnegative radial vorticity is counterclockwise**: its velocity
has a nonnegative component along `J x` at every point where the Biot–Savart integral
converges. -/
theorem areaForm_convolution_biotSavartKernel_nonneg (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω y = ω z)
    (hω₀ : ∀ y, 0 ≤ ω y) (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) :
    0 ≤ o.areaForm x ((ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) := by
  rw [o.areaForm_convolution_biotSavartKernel hω hx]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_closedBall fun y _ ↦ hω₀ y)

/-- In the plane, the heat kernel `K_τ` has mass `1 - exp (-ρ² / (4τ))` in the closed disc of
radius `ρ ≥ 0`. -/
private theorem setIntegral_closedBall_heatKernel {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) :
    ∫ y in closedBall (0 : E) ρ, TauCeti.heatKernel τ y = 1 - Real.exp (-ρ ^ 2 / (4 * τ)) := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have := Module.nontrivial_of_finrank_eq_succ hfin
  set g : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (4 * τ)) / (4 * π * τ)
  have hind : (closedBall (0 : E) ρ).indicator (TauCeti.heatKernel τ) =
      fun y ↦ (Iic ρ).indicator g ‖y‖ := by
    funext y
    by_cases hy : ‖y‖ ≤ ρ
    · rw [indicator_of_mem (by simpa using hy), indicator_of_mem (mem_Iic.2 hy),
        TauCeti.heatKernel_apply_of_finrank_eq_two hfin]
    · rw [indicator_of_notMem (by simpa using hy), indicator_of_notMem (by simpa using hy)]
  -- `r g(r)` is the derivative of `-exp (-r² / (4τ)) / (2π)`.
  have hderiv (r : ℝ) :
      HasDerivAt (fun r ↦ -Real.exp (-r ^ 2 / (4 * τ)) / (2 * π)) (r * g r) r := by
    convert (((hasDerivAt_pow 2 r).fun_neg.div_const (4 * τ)).exp.fun_neg.div_const (2 * π))
      using 1
    simp only [g]
    field_simp
    ring
  have hradial : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • (Iic ρ).indicator g r =
      ∫ r in (0 : ℝ)..ρ, r * g r := by
    simp only [Nat.reduceSub, pow_one, smul_eq_mul]
    rw [show (fun r ↦ r * (Iic ρ).indicator g r) = (Iic ρ).indicator (fun r ↦ r * g r) from
        funext fun r ↦ (indicator_mul_right (Iic ρ) (fun r ↦ r) g).symm,
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le hρ]
  rw [← integral_indicator measurableSet_closedBall, hind, integral_fun_norm_addHaar, hfin,
    hradial, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      ((by fun_prop : Continuous fun r ↦ r * g r).intervalIntegrable _ _),
    TauCeti.volume_real_ball_of_finrank_eq_two hfin 0 zero_le_one]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, nsmul_eq_mul, Nat.cast_ofNat, one_pow, mul_one, smul_eq_mul]
  field_simp
  ring

/-- **The velocity of a Gaussian vorticity is the Lamb–Oseen vortex.** For `τ > 0`, the
Biot–Savart velocity of the vorticity `Γ K_τ`, a multiple of the heat kernel, is the Lamb–Oseen
vortex of circulation `Γ` at heat time `τ` (`Orientation.lambOseenVelocity`). -/
theorem convolution_mul_heatKernel_biotSavartKernel_eq_lambOseenVelocity (Γ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    ((fun y ↦ Γ * TauCeti.heatKernel τ y) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) =
      o.lambOseenVelocity Γ τ := by
  funext x
  have hω (y z : E) (h : ‖y‖ = ‖z‖) : Γ * TauCeti.heatKernel τ y = Γ * TauCeti.heatKernel τ z := by
    rw [TauCeti.heatKernel_eq_of_norm_eq τ h]
  have hM : ∀ᵐ y : E, ‖Γ * TauCeti.heatKernel τ y‖ ≤
      |Γ| * (4 * π * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    refine ae_of_all _ fun y ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ y).le]
    exact mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le hτ y) (abs_nonneg Γ)
  have hconv := o.convolutionExistsAt_biotSavartKernel
    ((TauCeti.integrable_heatKernel hτ).const_mul Γ) hM x
  rw [o.convolution_biotSavartKernel_eq_setIntegral_smul hω hconv, integral_const_mul,
    setIntegral_closedBall_heatKernel hτ (norm_nonneg x)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [lambOseenVelocity_zero]
  · rw [o.lambOseenVelocity_apply_of_ne Γ hτ.ne' hx, biotSavartKernel_apply, smul_smul]
    congr 1
    field_simp

end Orientation
