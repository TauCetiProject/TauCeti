/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Geometry.RicciFlow.Einstein
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Homothetic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Real.Sqrt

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

private theorem integral_inv_quadratic {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ s in 0..b, (A + B * s ^ 2)⁻¹) =
      (B * Real.sqrt (A / B))⁻¹ * Real.arctan (b / Real.sqrt (A / B)) := by
  let d := Real.sqrt (A / B)
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos hA hB)
  have hsq : B * d ^ 2 = A := by
    rw [Real.sq_sqrt (div_nonneg hA.le hB.le)]
    field_simp
  have hfactor (s : ℝ) : (A + B * s ^ 2)⁻¹ = B⁻¹ * (d ^ 2 + s ^ 2)⁻¹ := by
    rw [← mul_inv, mul_add, hsq]
  calc
    (∫ s in 0..b, (A + B * s ^ 2)⁻¹) =
        B⁻¹ * (∫ s in 0..b, (d ^ 2 + s ^ 2)⁻¹) := by
      simp only [hfactor, intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [integral_inv_sq_add_sq hd.ne']
      simp only [zero_div, Real.arctan_zero, sub_zero, mul_inv, mul_assoc]
      rfl

private theorem integral_quadratic_div {A B b n : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ s in 0..b, B * s ^ 2 * (n / (A + B * s ^ 2))) =
      n * (b - A * ∫ s in 0..b, (A + B * s ^ 2)⁻¹) := by
  have hpos (s : ℝ) : 0 < A + B * s ^ 2 :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg hB.le (sq_nonneg _))
  have hcont : Continuous (fun s : ℝ ↦ (A + B * s ^ 2)⁻¹) :=
    (by fun_prop : Continuous fun s : ℝ ↦ A + B * s ^ 2).inv₀ (fun s ↦ (hpos s).ne')
  have hinv : IntervalIntegrable (fun s : ℝ ↦ A * (A + B * s ^ 2)⁻¹) volume 0 b :=
    (hcont.const_mul A).intervalIntegrable 0 b
  have hsplit (s : ℝ) : B * s ^ 2 * (n / (A + B * s ^ 2)) =
      n * (1 - A * (A + B * s ^ 2)⁻¹) := by
    field_simp [(hpos s).ne']
    ring
  simp only [hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hinv, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- For a shrinking Einstein flow, the reduced distance is obtained by integrating the
reciprocal metric scale and the scalar potential. Here `A = 1 - 2 c T`, `b = √τ`, and
`W = arctan (b / √(A / (2 c))) / (2 c √(A / (2 c)))`. -/
theorem reducedDistance_einsteinFlow_of_pos {c T τ : ℝ} {p q : M}
    (hc : 0 < c) (hT : 2 * c * T < 1) (hτ : 0 < τ) (hpq : edist p q < ⊤)
    (hreference : ∀ (x : M) (v : TangentSpace I x), g₀.inner x v v = ‖v‖ ^ 2)
    (hRic : ∀ x : M, letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g₀.toRiemannianMetric⟩
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :
    let A := 1 - 2 * c * T
    let b := Real.sqrt τ
    let W := (2 * c * Real.sqrt (A / (2 * c)))⁻¹ * Real.arctan (b / Real.sqrt (A / (2 * c)))
    reducedDistance I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p q τ =
      ((((edist p q).toReal ^ 2 / (2 * W) +
        (Module.finrank ℝ E : ℝ) * (b - A * W)) / (2 * b) : ℝ) : EReal) := by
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
  have hslab : Icc (T - τ) T ⊆ {t | 2 * c * t < 1} :=
    fun _ ht ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 hB.le) hT
  have hmetric (s : ℝ) (_ : s ∈ Icc 0 b) (x : M) (v : TangentSpace I x) :
      ((g₀.einsteinFlow c) (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2 := by
    rw [g₀.einsteinFlow_inner (hscale s), hw]
    simp [hreference]
  have hscalar (s : ℝ) (_ : s ∈ Icc 0 b) (x : M) :
      ((g₀.einsteinFlow c) (T - s ^ 2)).scalarCurvature x = R s := by
    rw [g₀.scalarCurvature_einsteinFlow_of_ricciTensor_eq_smul_inner (hscale s) (hRic x), ← hw]
  have hpot : (∫ s in 0..b, 2 * s ^ 2 * R s) =
      (Module.finrank ℝ E : ℝ) * (b - A * ∫ s in 0..b, (w s)⁻¹) := by
    have hpoint (s : ℝ) : 2 * s ^ 2 * R s =
        (2 * c) * s ^ 2 * ((Module.finrank ℝ E : ℝ) / (A + (2 * c) * s ^ 2)) := by
      dsimp [R, w]
      ring
    simpa only [hpoint] using integral_quadratic_div (b := b)
      (n := (Module.finrank ℝ E : ℝ)) hA hB
  dsimp only
  rw [reducedDistance_eq_of_homothetic hτ hslab hpq hwcont.continuousOn (fun s _ ↦ hpos s)
    hRcont.continuousOn hmetric hscalar, hpot, integral_inv_quadratic hA hB]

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
  let W (τ : ℝ) := (2 * c * d)⁻¹ * Real.arctan (Real.sqrt τ / d)
  let Wlim := (2 * c * d)⁻¹ * (Real.pi / 2)
  let n : ℝ := Module.finrank ℝ E
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos (sub_pos.2 hT) (by positivity))
  have hWlim : 0 < Wlim := by dsimp [Wlim]; positivity
  have hsqrt : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hW : Tendsto W atTop (𝓝 Wlim) :=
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
  -- Express both real quotients with the same reciprocal-scale integral before cancellation.
  change n / 2 + ((edist p q).toReal ^ 2 / (2 * W τ) - n * A * W τ) / (2 * Real.sqrt τ) =
    ((edist p q).toReal ^ 2 / (2 * W τ) + n * (Real.sqrt τ - A * W τ)) / (2 * Real.sqrt τ)
  have hcancel : n / 2 = n * Real.sqrt τ / (2 * Real.sqrt τ) := by
    field_simp [(Real.sqrt_pos.2 hτ).ne']
  rw [hcancel, ← add_div]
  congr 1
  ring

end TauCeti.Manifold
