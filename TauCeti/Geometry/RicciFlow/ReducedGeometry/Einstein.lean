/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Geometry.RicciFlow.Einstein
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Homothetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Integrals.InvQuadratic

/-!
# Reduced distance for shrinking Einstein metrics

For a reference Einstein metric with Einstein constant `c > 0`, the shrinking flow is
`(1 - 2 c t) g₀`. At terminal time `T` the square-time metric factor is
`A + 2 c s²`, with `A = 1 - 2 c T`. Integrating its reciprocal gives an arctangent.
The scalar potential integral is the dimension times the difference between the square-time
interval length and `A` times the reciprocal-scale integral.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

/-- The arctangent expression `(2c√(A/(2c)))⁻¹ * arctan(b/√(A/(2c)))`,
where `A = 1 - 2*c*T`. When `0 < c` and `2*c*T < 1`, it equals
`∫ s in 0..b, (A + 2*c*s²)⁻¹`, the reciprocal metric scale of the shrinking
Einstein flow integrated to the square-time endpoint `b`. -/
def einsteinFlowReciprocalScaleIntegral (c T b : ℝ) : ℝ :=
  (2 * c * Real.sqrt ((1 - 2 * c * T) / (2 * c)))⁻¹ *
    Real.arctan (b / Real.sqrt ((1 - 2 * c * T) / (2 * c)))

/-- The defining equation for the arctangent expression `einsteinFlowReciprocalScaleIntegral`. -/
theorem einsteinFlowReciprocalScaleIntegral_def (c T b : ℝ) :
    einsteinFlowReciprocalScaleIntegral c T b =
      (2 * c * Real.sqrt ((1 - 2 * c * T) / (2 * c)))⁻¹ *
        Real.arctan (b / Real.sqrt ((1 - 2 * c * T) / (2 * c))) := by
  unfold einsteinFlowReciprocalScaleIntegral
  rfl

/-- The reciprocal metric scale of the shrinking Einstein flow integrates to its arctangent
expression on the oriented square-time interval from `0` to `b`. -/
theorem integral_inv_eq_einsteinFlowReciprocalScaleIntegral {c T : ℝ} (b : ℝ)
    (hc : 0 < c) (hT : 2 * c * T < 1) :
    (∫ s in 0..b, (1 - 2 * c * T + 2 * c * s ^ 2)⁻¹) =
      einsteinFlowReciprocalScaleIntegral c T b := by
  have hB : 0 < 2 * c := by positivity
  rw [einsteinFlowReciprocalScaleIntegral_def]
  simpa only [zero_div, Real.arctan_zero, sub_zero] using
    integral_inv_const_add_mul_sq (a := 0) (b := b) (sub_pos.2 hT) hB

/-- The reciprocal-scale integral is positive on a positive square-time interval. -/
theorem einsteinFlowReciprocalScaleIntegral_pos {c T b : ℝ}
    (hc : 0 < c) (hT : 2 * c * T < 1) (hb : 0 < b) :
    0 < einsteinFlowReciprocalScaleIntegral c T b := by
  have hd : 0 < Real.sqrt ((1 - 2 * c * T) / (2 * c)) :=
    Real.sqrt_pos.2 (div_pos (sub_pos.2 hT) (by positivity))
  rw [einsteinFlowReciprocalScaleIntegral_def]
  exact mul_pos (by positivity) (Real.arctan_pos.mpr (div_pos hb hd))

/-- Multiplying the reciprocal-scale integral by the terminal scale bounds it by the
square-time interval length. -/
theorem mul_einsteinFlowReciprocalScaleIntegral_le {c T b : ℝ}
    (hc : 0 < c) (hT : 2 * c * T < 1) (hb : 0 ≤ b) :
    (1 - 2 * c * T) * einsteinFlowReciprocalScaleIntegral c T b ≤ b := by
  set d := Real.sqrt ((1 - 2 * c * T) / (2 * c)) with hd_def
  have hc' : 0 < 2 * c := by positivity
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos (sub_pos.2 hT) hc')
  have hsq : d ^ 2 * (2 * c) = 1 - 2 * c * T := by
    rw [hd_def, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hT.le) hc'.le),
      div_mul_cancel₀ _ hc'.ne']
  have hscale : (1 - 2 * c * T) * (2 * c * d)⁻¹ = d := by
    rw [← hsq, ← div_eq_mul_inv, div_eq_iff (mul_ne_zero hc'.ne' hd.ne')]
    ring
  rw [einsteinFlowReciprocalScaleIntegral_def, ← hd_def, ← mul_assoc, hscale]
  calc
    d * Real.arctan (b / d) ≤ d * (b / d) :=
      mul_le_mul_of_nonneg_left (Real.arctan_le_self (div_nonneg hb hd.le)) hd.le
    _ = b := by field_simp [hd.ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- For endpoints at finite reference distance on a shrinking Einstein flow, the reduced distance
is obtained by integrating the reciprocal metric scale and the scalar potential.
Here `A = 1 - 2 c T`, `b = √τ`, and
`W = arctan (b / √(A / (2 c))) / (2 c √(A / (2 c)))`. -/
theorem reducedDistance_einsteinFlow_of_pos {c T τ : ℝ} {p q : M}
    (hc : 0 < c) (hT : 2 * c * T < 1) (hτ : 0 < τ) (hpq : edist p q < ⊤)
    (hreference : ∀ (x : M) (v : TangentSpace I x), g₀.inner x v v = ‖v‖ ^ 2)
    (hRic : ∀ x : M, letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g₀.toRiemannianMetric⟩
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :
    reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p q τ =
      ((((edist p q).toReal ^ 2 / (2 * einsteinFlowReciprocalScaleIntegral c T (Real.sqrt τ)) +
        (Module.finrank ℝ E : ℝ) *
          (Real.sqrt τ - (1 - 2 * c * T) * einsteinFlowReciprocalScaleIntegral c T (Real.sqrt τ))) /
        (2 * Real.sqrt τ) : ℝ) : EReal) := by
  let A := 1 - 2 * c * T
  let b := Real.sqrt τ
  let w (s : ℝ) := A + (2 * c) * s ^ 2
  have hA : 0 < A := sub_pos.2 hT
  have hB : 0 < 2 * c := by positivity
  have hscale (s : ℝ) : 2 * c * (T - s ^ 2) < 1 := by nlinarith [mul_nonneg hc.le (sq_nonneg s)]
  have hw (s : ℝ) : w s = 1 - 2 * c * (T - s ^ 2) := by dsimp [w, A]; ring
  have hpos (s : ℝ) : 0 < w s := (hw s).symm ▸ sub_pos.2 (hscale s)
  have hwcont : Continuous w := by dsimp [w]; fun_prop
  let R (s : ℝ) := (Module.finrank ℝ E : ℝ) * c / w s
  have hRcont : Continuous R := continuous_const.div hwcont (fun s ↦ (hpos s).ne')
  have hRint : IntervalIntegrable (fun s ↦ 2 * s ^ 2 * R s) volume 0 b := by
    apply Continuous.intervalIntegrable
    exact ((continuous_const.mul (continuous_id.pow 2)).mul hRcont)
  have hslab : Icc (T - τ) T ⊆ {t | 2 * c * t < 1} :=
    fun _ ht ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 hB.le) hT
  have hmetric (s : ℝ) (_ : s ∈ Ioo 0 b) (x : M) (v : TangentSpace I x) :
      ((g₀.einsteinFlow c) (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2 := by
    rw [g₀.einsteinFlow_inner (hscale s), hw]
    simp [hreference]
  have hscalar (s : ℝ) (_ : s ∈ Ioo 0 b) (x : M) :
      ((g₀.einsteinFlow c) (T - s ^ 2)).scalarCurvature x = R s := by
    rw [g₀.scalarCurvature_einsteinFlow_of_ricciTensor_eq_smul_inner (hscale s) (hRic x), ← hw]
  have hpot : (∫ s in 0..b, 2 * s ^ 2 * R s) =
      (Module.finrank ℝ E : ℝ) * (b - A * ∫ s in 0..b, (w s)⁻¹) := by
    have hpoint (s : ℝ) : 2 * s ^ 2 * R s =
        (Module.finrank ℝ E : ℝ) * ((2 * c) * s ^ 2 / (A + (2 * c) * s ^ 2)) := by
      dsimp [R, w]
      ring
    simp only [hpoint, intervalIntegral.integral_const_mul,
      integral_mul_sq_div_const_add_mul_sq hA hB.le, sub_zero, w]
  have hweight : (∫ s in 0..b, (w s)⁻¹) = einsteinFlowReciprocalScaleIntegral c T b :=
    integral_inv_eq_einsteinFlowReciprocalScaleIntegral b hc hT
  have hRecip : IntervalIntegrable (fun s ↦ (w s)⁻¹) volume 0 b :=
    (hwcont.inv₀ fun s ↦ (hpos s).ne').intervalIntegrable _ _
  rw [reducedDistance_eq_of_homothetic hτ hslab hpq hwcont.continuousOn (fun s _ ↦ hpos s)
    hRecip hRint hmetric hscalar, hpot, hweight]

/-- At fixed regular terminal time on a shrinking Einstein flow the reduced distance
between finite-distance reference endpoints tends to half the dimension as backward time
tends to infinity. -/
theorem tendsto_reducedDistance_einsteinFlow_atTop {c T : ℝ} {p q : M}
    (hc : 0 < c) (hT : 2 * c * T < 1) (hpq : edist p q < ⊤)
    (hreference : ∀ (x : M) (v : TangentSpace I x), g₀.inner x v v = ‖v‖ ^ 2)
    (hRic : ∀ x : M, letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g₀.toRiemannianMetric⟩
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :
    Tendsto (fun τ ↦ reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p q τ)
      atTop (𝓝 (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : EReal)) := by
  let A := 1 - 2 * c * T
  let d := Real.sqrt (A / (2 * c))
  let W (τ : ℝ) := einsteinFlowReciprocalScaleIntegral c T (Real.sqrt τ)
  let Wlim := (2 * c * d)⁻¹ * (Real.pi / 2)
  let n : ℝ := Module.finrank ℝ E
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos (sub_pos.2 hT) (by positivity))
  have hWlim : 0 < Wlim := by dsimp [Wlim]; positivity
  have hsqrt : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hW : Tendsto W atTop (𝓝 Wlim) := by
    simpa only [W, Wlim, d, A, einsteinFlowReciprocalScaleIntegral_def, Function.comp_def] using
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (hsqrt.atTop_div_const hd)).const_mul _
  have hquot : Tendsto (fun τ ↦ (edist p q).toReal ^ 2 / (2 * W τ) - n * A * W τ) atTop
      (𝓝 ((edist p q).toReal ^ 2 / (2 * Wlim) - n * A * Wlim)) :=
    (tendsto_const_nhds.div (hW.const_mul 2) (mul_ne_zero two_ne_zero hWlim.ne')).sub
      (hW.const_mul _)
  have hlim : Tendsto
      (fun τ ↦ n / 2 + ((edist p q).toReal ^ 2 / (2 * W τ) - n * A * W τ) / (2 * Real.sqrt τ))
      atTop (𝓝 (n / 2)) := by
    simpa only [add_zero] using (hquot.div_atTop
      (hsqrt.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_add (n / 2)
  apply (EReal.tendsto_coe.2 hlim).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [reducedDistance_einsteinFlow_of_pos hc hT hτ hpq hreference hRic]
  congr 1
  simp only [W, A, n]
  have hcancel : n / 2 = n * Real.sqrt τ / (2 * Real.sqrt τ) := by
    field_simp [(Real.sqrt_pos.2 hτ).ne']
  rw [hcancel, ← add_div]
  congr 1
  ring

end TauCeti.Manifold
