/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Girsanov
public import TauCeti.Probability.BrownianMotion.HariyaYor.Weight
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.BrownianMotion.ExponentialMartingale

/-!
# The Hariya–Yor law

Let `L > 0`. Reweighting two independent standard Brownian motions `(B₁, B₂)` by the normalised
Hariya–Yor weight `TauCeti.hariyaYorWeight L u v` gives a probability measure on pairs of paths. The
**Hariya–Yor law** with parameters `u` and `v` is the law of `B₁` on `[0, L]` under this measure. It
is the candidate for the stationary law, up to a height shift, of the open KPZ equation on `[0, L]`
with boundary parameters `u` and `v`; stationarity itself is not treated here.

The endpoint factor of the weight can be traded for a drift: the same measure is obtained by
reweighting two independent Brownian motions with drifts `-v` and `v` by the power `-(u + v)` of the
exponential functional `∫₀ᴸ e^{-(B₁(s) - B₂(s))} ds` alone. When `u + v = 0` nothing is left of the
weight, and the Hariya–Yor law is the law of Brownian motion with drift `u`.

Paths are defined on all of `ℝ≥0`, so a drift that is only seen on `[0, L]` is stopped at time `L`
(`TauCeti.stoppedDrift`).

## Main definitions

* `TauCeti.hariyaYorMeasure L u v`: the reweighted law of the pair of paths.
* `TauCeti.hariyaYorLaw L u v`: the Hariya–Yor law, a measure on `C([0, L], ℝ)`.

## Main results

* `TauCeti.isProbabilityMeasure_hariyaYorMeasure`, `TauCeti.isProbabilityMeasure_hariyaYorLaw`: for
  `0 < L` these are probability measures.
* `TauCeti.hariyaYorMeasure_eq_withDensity_drift`: the drift form of the reweighted law.
* `TauCeti.hariyaYorMeasure_of_add_eq_zero`, `TauCeti.hariyaYorLaw_of_add_eq_zero`: for `u + v = 0`
  the two paths are independent Brownian motions with drifts `u` and `-u`, and the Hariya–Yor law
  is Brownian motion with drift `u`.
* `TauCeti.hasLaw_eval_sub_eval_hariyaYorLaw_neg` and
  `TauCeti.integral_exp_mul_eval_hariyaYorLaw_neg` compute the Gaussian increment law and
  exact exponential moments when `v = -u`.
* `TauCeti.ae_eval_zero_hariyaYorLaw`: the paths start at `0`.
* `TauCeti.integral_exp_mul_eval_hariyaYorLaw_le`: a bound on the exponential moments of the values
  of the path, uniform over `[0, L]`.

## References

* G. Barraquand, I. Corwin, Z. Yang, *Stationary measures for integrable polymers on a strip*,
  Invent. Math. 237 (2024), arXiv:2306.05983, Definition 1.7, (8)–(10).
* Y. Hariya, M. Yor, *Limiting distributions associated with moments of exponential Brownian
  functionals*, Studia Sci. Math. Hungar. 41 (2004).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace TauCeti

variable {L : ℝ}

/-! ### The reweighted law of the pair of paths -/

/-- The law of two independent standard Brownian motions reweighted by the normalised Hariya–Yor
weight. It is a probability measure for `0 < L`. -/
def hariyaYorMeasure (L u v : ℝ) : Measure (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :=
  (wienerMeasure.prod wienerMeasure).withDensity fun ω ↦ ENNReal.ofReal
    (hariyaYorWeight L u v ω / ∫ ω', hariyaYorWeight L u v ω' ∂(wienerMeasure.prod wienerMeasure))

theorem hariyaYorMeasure_def (L u v : ℝ) :
    hariyaYorMeasure L u v = (wienerMeasure.prod wienerMeasure).withDensity fun ω ↦ ENNReal.ofReal
      (hariyaYorWeight L u v ω /
        ∫ ω', hariyaYorWeight L u v ω' ∂(wienerMeasure.prod wienerMeasure)) := (rfl)

/-- The reweighted law is absolutely continuous with respect to two independent Brownian motions. -/
theorem hariyaYorMeasure_absolutelyContinuous (L u v : ℝ) :
    hariyaYorMeasure L u v ≪ wienerMeasure.prod wienerMeasure :=
  withDensity_absolutelyContinuous _ _

/-- The reweighted law is a probability measure. -/
theorem isProbabilityMeasure_hariyaYorMeasure (hL : 0 < L) (u v : ℝ) :
    IsProbabilityMeasure (hariyaYorMeasure L u v) := by
  have hZ := integral_hariyaYorWeight_pos hL u v
  refine MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (.of_forall fun ω ↦ (div_pos (hariyaYorWeight_pos hL u v ω) hZ).le) ?_
  rw [integral_div, div_self hZ.ne']

private theorem ae_nonneg_hariyaYorWeight_div (L u v : ℝ) :
    0 ≤ᵐ[wienerMeasure.prod wienerMeasure] fun ω ↦ hariyaYorWeight L u v ω /
      ∫ ω', hariyaYorWeight L u v ω' ∂(wienerMeasure.prod wienerMeasure) := by
  rcases le_total 0 L with hL | hL
  · exact .of_forall fun ω ↦
      div_nonneg (hariyaYorWeight_nonneg hL u v ω) (integral_nonneg (hariyaYorWeight_nonneg hL u v))
  · have h := hariyaYorWeight_ae_eq_const hL u v
    rw [integral_congr_ae h]
    filter_upwards [h] with ω hω
    rw [hω, integral_const, probReal_univ, one_smul]
    rcases eq_or_ne (L ^ (-(u + v))) 0 with h0 | h0
    · rw [h0, div_zero]
      exact le_rfl
    · rw [div_self h0]
      exact zero_le_one

/-- Integration against the reweighted law. -/
theorem integral_hariyaYorMeasure (L u v : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → E) :
    ∫ ω, f ω ∂hariyaYorMeasure L u v =
      (∫ ω, hariyaYorWeight L u v ω ∂(wienerMeasure.prod wienerMeasure))⁻¹ •
        ∫ ω, hariyaYorWeight L u v ω • f ω ∂(wienerMeasure.prod wienerMeasure) := by
  rw [hariyaYorMeasure_def, MeasureTheory.integral_withDensity_ofReal
    ((measurable_hariyaYorWeight L u v).div_const _).aemeasurable
    (ae_nonneg_hariyaYorWeight_div L u v), ← integral_smul]
  simp_rw [div_eq_inv_mul, mul_smul]

/-- Tilting two independent Brownian motions by `-v (ω₁(L) - ω₂(L))` gives them the drifts `-v` and
`v`. -/
private theorem prod_tilted_neg_mul_sub (L v : ℝ) :
    (wienerMeasure.prod wienerMeasure).tilted
        (fun ω ↦ -(v * (ω.1 L.toNNReal - ω.2 L.toNNReal))) =
      (wienerMeasure.map (· + stoppedDrift (-v) L.toNNReal)).prod
        (wienerMeasure.map (· + stoppedDrift v L.toNNReal)) := by
  rw [← tilted_mul_eval_wienerMeasure, ← tilted_mul_eval_wienerMeasure, Measure.prod_tilted]
  congr with ω
  ring

/-- **Drift form of the reweighted law.** The reweighted law has density proportional to the power
`-(u + v)` of the exponential functional, which is the Hariya–Yor weight with parameters `u + v` and
`0`, with respect to two independent Brownian motions with drifts `-v` and `v`. -/
theorem hariyaYorMeasure_eq_withDensity_drift (L u v : ℝ) :
    hariyaYorMeasure L u v =
      ((wienerMeasure.map (· + stoppedDrift (-v) L.toNNReal)).prod
        (wienerMeasure.map (· + stoppedDrift v L.toNNReal))).withDensity fun ω ↦ ENNReal.ofReal
          (hariyaYorWeight L (u + v) 0 ω / ∫ ω', hariyaYorWeight L (u + v) 0 ω'
            ∂((wienerMeasure.map (· + stoppedDrift (-v) L.toNNReal)).prod
              (wienerMeasure.map (· + stoppedDrift v L.toNNReal)))) := by
  rcases le_or_gt L 0 with hL | hL
  · -- There is no drift, and the two weights are almost surely equal to the same constant.
    have h : hariyaYorWeight L u v =ᵐ[wienerMeasure.prod wienerMeasure]
        hariyaYorWeight L (u + v) 0 := by
      filter_upwards [hariyaYorWeight_ae_eq_const hL u v,
        hariyaYorWeight_ae_eq_const hL (u + v) 0] with ω h1 h2
      rw [h1, h2, add_zero]
    simp only [toNNReal_of_nonpos hL, stoppedDrift_zero_right, add_zero, Measure.map_id']
    rw [hariyaYorMeasure_def, integral_congr_ae h]
    exact withDensity_congr_ae (h.mono fun ω hω ↦ by simp only [hω])
  -- Both sides are tilts, by the logarithms of the weights.
  have hW := isPreBrownianReal_eval_wienerMeasure
  have htilt (a b : ℝ) (μ : Measure (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) :
      μ.tilted (fun ω ↦ log (hariyaYorWeight L a b ω)) = μ.withDensity fun ω ↦ ENNReal.ofReal
        (hariyaYorWeight L a b ω / ∫ ω', hariyaYorWeight L a b ω' ∂μ) := by
    simp_rw [Measure.tilted, exp_log (hariyaYorWeight_pos hL a b _)]
  have hint : Integrable (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
      exp (-(v * (ω.1 L.toNNReal - ω.2 L.toNNReal)))) (wienerMeasure.prod wienerMeasure) := by
    simpa only [neg_mul] using hW.integrable_exp_mul_eval_sub_eval_prod hW (-v) L.toNNReal
  rw [hariyaYorMeasure_def, ← htilt, ← htilt, ← prod_tilted_neg_mul_sub, tilted_tilted hint]
  congr with ω
  rw [Pi.add_apply, hariyaYorWeight_eq_mul L u v,
    log_mul (hariyaYorWeight_pos hL _ _ ω).ne' (exp_ne_zero _), log_exp, add_comm]

/-- The normalising constants of the two forms of the reweighted law differ by the factor
`exp (v² L)`. -/
theorem integral_hariyaYorWeight_eq_exp_mul_integral_drift (hL : 0 ≤ L) (u v : ℝ) :
    ∫ ω, hariyaYorWeight L u v ω ∂(wienerMeasure.prod wienerMeasure) =
      exp (v ^ 2 * L) * ∫ ω, hariyaYorWeight L (u + v) 0 ω
        ∂((wienerMeasure.map (· + stoppedDrift (-v) L.toNNReal)).prod
          (wienerMeasure.map (· + stoppedDrift v L.toNNReal))) := by
  have hW := isPreBrownianReal_eval_wienerMeasure
  have hE : ∫ ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ), exp (-(v * (ω.1 L.toNNReal - ω.2 L.toNNReal)))
      ∂(wienerMeasure.prod wienerMeasure) = exp (v ^ 2 * L) := by
    simpa only [neg_mul, neg_sq, coe_toNNReal L hL] using
      hW.integral_exp_mul_eval_sub_eval_prod hW (-v) L.toNNReal
  rw [← prod_tilted_neg_mul_sub, integral_tilted, hE, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [hariyaYorWeight_eq_mul L u v, smul_eq_mul]
  field_simp

/-- For `u + v = 0` the reweighted law is that of two independent Brownian motions with drifts `u`
and `-u`. -/
theorem hariyaYorMeasure_of_add_eq_zero (L : ℝ) {u v : ℝ} (h : u + v = 0) :
    hariyaYorMeasure L u v =
      (wienerMeasure.map (· + stoppedDrift u L.toNNReal)).prod
        (wienerMeasure.map (· + stoppedDrift (-u) L.toNNReal)) := by
  have ht := prod_tilted_neg_mul_sub L (-u)
  rw [neg_neg] at ht
  rw [← ht, hariyaYorMeasure_def, Measure.tilted]
  simp_rw [hariyaYorWeight_of_add_eq_zero L h, neg_mul, neg_neg]

/-- For `u = v = 0` the reweighted law is that of two independent Brownian motions. -/
@[simp]
theorem hariyaYorMeasure_zero_zero (L : ℝ) :
    hariyaYorMeasure L 0 0 = wienerMeasure.prod wienerMeasure := by
  simp [hariyaYorMeasure_def]

/-! ### The Hariya–Yor law -/

/-- The **Hariya–Yor law** with parameters `u` and `v` on `[0, L]`: the law of the first of the two
paths, restricted to `[0, L]`, under `TauCeti.hariyaYorMeasure L u v`. -/
def hariyaYorLaw (L u v : ℝ) : Measure C(Icc 0 L, ℝ) :=
  (hariyaYorMeasure L u v).map fun ω ↦ (ω.1.comp .realToNNReal).restrict (Icc 0 L)

theorem hariyaYorLaw_def (L u v : ℝ) :
    hariyaYorLaw L u v =
      (hariyaYorMeasure L u v).map fun ω ↦ (ω.1.comp .realToNNReal).restrict (Icc 0 L) := (rfl)

private theorem measurable_restrict_comp_realToNNReal (L : ℝ) :
    Measurable fun ω : C(ℝ≥0, ℝ) ↦ (ω.comp .realToNNReal).restrict (Icc 0 L) :=
  ((ContinuousMap.continuous_restrict _).comp (ContinuousMap.continuous_precomp _)).measurable

private theorem measurable_fst_restrict (L : ℝ) :
    Measurable fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ (ω.1.comp .realToNNReal).restrict (Icc 0 L) :=
  (measurable_restrict_comp_realToNNReal L).comp measurable_fst

/-- The Hariya–Yor law is a probability measure. -/
theorem isProbabilityMeasure_hariyaYorLaw (hL : 0 < L) (u v : ℝ) :
    IsProbabilityMeasure (hariyaYorLaw L u v) :=
  have := isProbabilityMeasure_hariyaYorMeasure hL u v
  (Measure.isProbabilityMeasure_map_iff (measurable_fst_restrict L).aemeasurable).2 this

/-- The paths of the Hariya–Yor law start at `0`. -/
theorem ae_eval_zero_hariyaYorLaw (hL : 0 ≤ L) (u v : ℝ) :
    ∀ᵐ h ∂hariyaYorLaw L u v, h ⟨0, left_mem_Icc.2 hL⟩ = 0 := by
  rw [hariyaYorLaw_def, ae_map_iff (measurable_fst_restrict L).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
  filter_upwards [(hariyaYorMeasure_absolutelyContinuous L u v).ae_le
    (Measure.quasiMeasurePreserving_fst.ae ae_eval_zero_wienerMeasure)] with ω hω
  simpa using hω

/-- For `u + v = 0` the Hariya–Yor law is the law of Brownian motion with drift `u` on `[0, L]`. -/
theorem hariyaYorLaw_of_add_eq_zero (L : ℝ) {u v : ℝ} (h : u + v = 0) :
    hariyaYorLaw L u v = wienerMeasure.map fun ω ↦
      (ω.comp .realToNNReal).restrict (Icc 0 L) + ⟨fun t ↦ u * t, by fun_prop⟩ := by
  have hd (θ : ℝ) : Measurable fun ω : C(ℝ≥0, ℝ) ↦ ω + stoppedDrift θ L.toNNReal := by fun_prop
  have : IsProbabilityMeasure (wienerMeasure.map (· + stoppedDrift (-u) L.toNNReal)) :=
    (Measure.isProbabilityMeasure_map_iff (hd (-u)).aemeasurable).2 inferInstance
  have hfst : hariyaYorLaw L u v = ((hariyaYorMeasure L u v).map Prod.fst).map
      fun ω ↦ (ω.comp .realToNNReal).restrict (Icc 0 L) := by
    rw [Measure.map_map (measurable_restrict_comp_realToNNReal L) measurable_fst, hariyaYorLaw_def,
      Function.comp_def]
  rw [hfst, hariyaYorMeasure_of_add_eq_zero L h, Measure.map_fst_prod, measure_univ, one_smul,
    Measure.map_map (measurable_restrict_comp_realToNNReal L) (hd u)]
  congr with ω t
  simp [min_eq_left (toNNReal_le_toNNReal t.property.2), coe_toNNReal _ t.property.1]

/-- For `u = v = 0` the Hariya–Yor law is the law of standard Brownian motion on `[0, L]`. -/
@[simp]
theorem hariyaYorLaw_zero_zero (L : ℝ) :
    hariyaYorLaw L 0 0 =
      wienerMeasure.map fun ω ↦ (ω.comp .realToNNReal).restrict (Icc 0 L) := by
  rw [hariyaYorLaw_of_add_eq_zero L (add_zero 0)]
  congr with ω t
  simp

/-! ### Exponential moments -/

private theorem memLp_two_hariyaYorWeight (hL : 0 ≤ L) (u v : ℝ) :
    MemLp (hariyaYorWeight L u v) 2 (wienerMeasure.prod wienerMeasure) := by
  rw [memLp_two_iff_integrable_sq (measurable_hariyaYorWeight _ _ _).aestronglyMeasurable]
  simp_rw [← rpow_two, rpow_hariyaYorWeight hL]
  exact integrable_hariyaYorWeight _ _ _

/-- The values of the path have finite exponential moments under the Hariya–Yor law. -/
theorem integrable_exp_mul_eval_hariyaYorLaw (u v p : ℝ) (x : Icc 0 L) :
    Integrable (fun h ↦ exp (p * h x)) (hariyaYorLaw L u v) := by
  have hm : Measurable fun h : C(Icc 0 L, ℝ) ↦ exp (p * h x) :=
    ((ContinuousMap.measurable_eval x).const_mul p).exp
  rw [hariyaYorLaw_def, integrable_map_measure hm.aestronglyMeasurable
    (measurable_fst_restrict L).aemeasurable, hariyaYorMeasure_def,
    MeasureTheory.integrable_withDensity_ofReal_iff
      ((measurable_hariyaYorWeight L u v).div_const _).aemeasurable
      (ae_nonneg_hariyaYorWeight_div L u v)]
  refine (((memLp_two_hariyaYorWeight (x.property.1.trans x.property.2) u v).integrable_mul
    ((isPreBrownianReal_eval_wienerMeasure.memLp_exp_mul_eval p x.val.toNNReal
      (p := 2) ENNReal.ofNat_ne_top).comp_fst _)).div_const
      (∫ ω, hariyaYorWeight L u v ω ∂(wienerMeasure.prod wienerMeasure))).congr
    (.of_forall fun ω ↦ ?_)
  simp only [Pi.mul_apply, Function.comp_apply, ContinuousMap.restrict_apply,
    ContinuousMap.comp_apply, ContinuousMap.realToNNReal_apply, smul_eq_mul]
  ring

/-- **Exponential moments of the Hariya–Yor law.** The bound depends on the time `x` only through
`exp (p² x) ≤ exp (p² L)`, so the exponential moments of the values of the path are bounded
uniformly over `[0, L]`. The second moment of the weight is its mean at the doubled parameters. -/
theorem integral_exp_mul_eval_hariyaYorLaw_le (u v p : ℝ) (x : Icc 0 L) :
    ∫ h, exp (p * h x) ∂hariyaYorLaw L u v ≤
      exp (p ^ 2 * x) * √(∫ ω, hariyaYorWeight L (2 * u) (2 * v) ω
        ∂(wienerMeasure.prod wienerMeasure)) /
        ∫ ω, hariyaYorWeight L u v ω ∂(wienerMeasure.prod wienerMeasure) := by
  have hm : Measurable fun h : C(Icc 0 L, ℝ) ↦ exp (p * h x) :=
    ((ContinuousMap.measurable_eval x).const_mul p).exp
  have hL : 0 ≤ L := x.property.1.trans x.property.2
  have hCS := sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_two_hariyaYorWeight hL u v)
    ((isPreBrownianReal_eval_wienerMeasure.memLp_exp_mul_eval p x.val.toNNReal
      (p := 2) ENNReal.ofNat_ne_top).comp_fst _)
  have hE : ∫ ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ), exp (p * ω.1 x.val.toNNReal) ^ 2
      ∂(wienerMeasure.prod wienerMeasure) = exp (p ^ 2 * x) ^ 2 := by
    have h2 := isPreBrownianReal_eval_wienerMeasure.integral_exp_mul_eval (2 * p) x.val.toNNReal
    rw [coe_toNNReal _ x.property.1] at h2
    simp_rw [← exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc]
    rw [integral_fun_fst (fun ω : C(ℝ≥0, ℝ) ↦ exp (2 * p * ω x.val.toNNReal)), h2]
    simp only [probReal_univ, one_smul]
    ring_nf
  simp_rw [← rpow_two (hariyaYorWeight L u v _), rpow_hariyaYorWeight hL] at hCS
  rw [hE] at hCS
  rw [hariyaYorLaw_def, integral_map (measurable_fst_restrict L).aemeasurable
    hm.aestronglyMeasurable, integral_hariyaYorMeasure, smul_eq_mul, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (integral_nonneg (hariyaYorWeight_nonneg hL u v))
  rw [← sqrt_sq (exp_pos (p ^ 2 * (x : ℝ))).le, ← sqrt_mul (sq_nonneg _), mul_comm (_ ^ 2)]
  refine (le_abs_self _).trans (abs_le_sqrt ?_)
  simpa only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
    ContinuousMap.realToNNReal_apply, smul_eq_mul] using hCS

/-- On the line `v = -u`, increments under the Hariya–Yor law are Gaussian.
Reversing the endpoints negates the mean and preserves the variance. -/
theorem hasLaw_eval_sub_eval_hariyaYorLaw_neg (u : ℝ) (x y : Icc 0 L) :
    HasLaw (fun h : C(Icc 0 L, ℝ) ↦ h x - h y)
      (gaussianReal (u * (x - y : ℝ)) (nnDist (x : ℝ) (y : ℝ))) (hariyaYorLaw L u (-u)) := by
  have hm : Measurable fun h : C(Icc 0 L, ℝ) ↦ h x - h y :=
    (ContinuousMap.measurable_eval x).sub (ContinuousMap.measurable_eval y)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [hariyaYorLaw_of_add_eq_zero L (add_neg_cancel u),
    Measure.map_map hm ((measurable_restrict_comp_realToNNReal L).add_const _)]
  have h := (gaussianReal_add_const (isPreBrownianReal_eval_wienerMeasure.hasLaw_sub
    x.val.toNNReal y.val.toNNReal) (u * (x - y : ℝ))).map_eq
  have hd : nnDist x.val.toNNReal.val y.val.toNNReal.val = nnDist (x : ℝ) (y : ℝ) := by
    exact congrArg₂ nnDist (coe_toNNReal _ x.property.1) (coe_toNNReal _ y.property.1)
  rw [zero_add, hd] at h
  rw [← h]
  congr 1
  ext ω
  change ω x.val.toNNReal + u * x - (ω y.val.toNNReal + u * y) =
    ω x.val.toNNReal - ω y.val.toNNReal + u * (x - y : ℝ)
  ring

/-- Exact exponential moments on the Brownian drift line, including the starting point. -/
theorem integral_exp_mul_eval_hariyaYorLaw_neg (u p : ℝ) (x : Icc 0 L) :
    ∫ h, exp (p * h x) ∂hariyaYorLaw L u (-u) = exp (u * x * p + x * p ^ 2 / 2) := by
  have hL := x.property.1.trans x.property.2
  have h := hasLaw_eval_sub_eval_hariyaYorLaw_neg u x ⟨0, left_mem_Icc.2 hL⟩
  have he := h.congr (Y := fun w ↦ w x) (by
    filter_upwards [ae_eval_zero_hariyaYorLaw hL u (-u)] with w hw
    simp [hw])
  simpa [mgf, Real.dist_eq, abs_of_nonneg x.property.1] using mgf_gaussianReal he p

end TauCeti
