/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.WienerMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Prod.Rpow
import TauCeti.Probability.BrownianMotion.ExponentialMartingale

/-!
# The Hariya–Yor weight

For two paths `ω₁`, `ω₂` on `[0, L]` and real parameters `u`, `v`, the **Hariya–Yor weight** is

`(∫₀ᴸ e^{-(ω₁(s) - ω₂(s))} ds)^{-(u+v)} · e^{-v (ω₁(L) - ω₂(L))}`.

Normalised to have mean one under two independent standard Brownian motions, it is the density that
defines the Hariya–Yor law, the candidate for the stationary law, up to a height shift, of the open
KPZ equation on `[0, L]` with boundary parameters `u` and `v`; stationarity itself is not treated
here. This file defines the weight and shows that its mean is finite and positive for all real `u`
and `v`, so that the normalisation makes sense.

The mean is finite because every real power of the exponential functional
`A = ∫₀ᴸ e^{-(ω₁(s) - ω₂(s))} ds`, positive or negative, is integrable: this follows from Jensen's
inequality and the Gaussian exponential moments of `ω₁(s) - ω₂(s)`, whose variance is `2 s`. The
Cauchy–Schwarz inequality then combines `A` with the exponential of the endpoint.

## Main definitions

* `TauCeti.hariyaYorWeight L u v`: the weight, as a function of a pair of paths in `C(ℝ≥0, ℝ)`.

## Main results

* `TauCeti.hariyaYorWeight_pos`, `TauCeti.measurable_hariyaYorWeight`: the weight is positive for
  `0 < L`, and measurable.
* `TauCeti.rpow_hariyaYorWeight`: its `p`-th power is the weight with parameters `p u` and `p v`.
* `TauCeti.integrable_hariyaYorWeight`, `TauCeti.integral_hariyaYorWeight_pos`: it is integrable
  under two independent Brownian motions, with positive mean for `0 < L`.
* `TauCeti.integral_hariyaYorWeight_of_add_eq_zero`: for `u + v = 0` the mean is `exp (u² L)`.
* `TauCeti.integral_hariyaYorWeight_neg_one_zero`: the mean of the exponential functional `A`, which
  is the weight with parameters `-1` and `0`, is `exp L - 1`.
* `TauCeti.integral_hariyaYorWeight_one_zero_ge`: the reciprocal functional has mean at least
  `(exp L - 1)⁻¹`.

## References

* G. Barraquand, I. Corwin, Z. Yang, *Stationary measures for integrable polymers on a strip*,
  Invent. Math. 237 (2024), arXiv:2306.05983, Definition 1.7, (8)–(10).
* Y. Hariya, M. Yor, *Limiting distributions associated with moments of exponential Brownian
  functionals*, Studia Sci. Math. Hungar. 41 (2004).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti

variable {L : ℝ}

/-- The **Hariya–Yor weight** `(∫₀ᴸ e^{-(ω₁(s) - ω₂(s))} ds)^{-(u+v)} · e^{-v (ω₁(L) - ω₂(L))}` of
a pair of paths `ω = (ω₁, ω₂)`. It only depends on the values of the paths on `[0, L]`, and is meant
for `0 < L`. -/
def hariyaYorWeight (L u v : ℝ) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : ℝ :=
  (∫ s in (0 : ℝ)..L, exp (-(ω.1 s.toNNReal - ω.2 s.toNNReal))) ^ (-(u + v)) *
    exp (-(v * (ω.1 L.toNNReal - ω.2 L.toNNReal)))

theorem hariyaYorWeight_def (L u v : ℝ) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    hariyaYorWeight L u v ω =
      (∫ s in (0 : ℝ)..L, exp (-(ω.1 s.toNNReal - ω.2 s.toNNReal))) ^ (-(u + v)) *
        exp (-(v * (ω.1 L.toNNReal - ω.2 L.toNNReal))) := (rfl)

/-! ### Algebra of the weight -/

private theorem continuous_uncurry_exp_neg_sub :
    Continuous (Function.uncurry fun (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) (s : ℝ) ↦
      exp (-(ω.1 s.toNNReal - ω.2 s.toNNReal))) := by
  unfold Function.uncurry
  fun_prop

private theorem integral_exp_neg_sub_pos (hL : 0 < L) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    0 < ∫ s in (0 : ℝ)..L, exp (-(ω.1 s.toNNReal - ω.2 s.toNNReal)) :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_uncurry_exp_neg_sub.comp (Continuous.prodMk_right ω)).intervalIntegrable _ _)
    (fun _ ↦ exp_pos _) hL

private theorem integral_exp_neg_sub_nonneg (hL : 0 ≤ L) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    0 ≤ ∫ s in (0 : ℝ)..L, exp (-(ω.1 s.toNNReal - ω.2 s.toNNReal)) :=
  intervalIntegral.integral_nonneg hL fun _ _ ↦ (exp_pos _).le

/-- The Hariya–Yor weight is nonnegative, also at `L = 0`. -/
theorem hariyaYorWeight_nonneg (hL : 0 ≤ L) (u v : ℝ) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    0 ≤ hariyaYorWeight L u v ω := by
  rw [hariyaYorWeight_def]
  exact mul_nonneg (rpow_nonneg (integral_exp_neg_sub_nonneg hL ω) _) (exp_pos _).le

/-- The Hariya–Yor weight is positive. -/
theorem hariyaYorWeight_pos (hL : 0 < L) (u v : ℝ) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    0 < hariyaYorWeight L u v ω := by
  rw [hariyaYorWeight_def]
  exact mul_pos (rpow_pos_of_pos (integral_exp_neg_sub_pos hL ω) _) (exp_pos _)

/-- The Hariya–Yor weight is a measurable function of the pair of paths. -/
@[fun_prop]
theorem measurable_hariyaYorWeight (L u v : ℝ) : Measurable (hariyaYorWeight L u v) := by
  have hA : Continuous fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
      ∫ s in (0 : ℝ)..L, exp (-(ω.1 s.toNNReal - ω.2 s.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      continuous_uncurry_exp_neg_sub 0 L
  have hE : Continuous fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
      exp (-(v * (ω.1 L.toNNReal - ω.2 L.toNNReal))) := by fun_prop
  exact (hA.measurable.pow_const _).mul hE.measurable

/-- The weight splits into a power of the exponential functional, which is the weight with
parameters `u + v` and `0`, and the exponential of the endpoint. -/
theorem hariyaYorWeight_eq_mul (L u v : ℝ) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    hariyaYorWeight L u v ω = hariyaYorWeight L (u + v) 0 ω *
      exp (-(v * (ω.1 L.toNNReal - ω.2 L.toNNReal))) := by
  simp [hariyaYorWeight_def]

/-- For `u + v = 0` the weight is the exponential of the endpoint. -/
theorem hariyaYorWeight_of_add_eq_zero (L : ℝ) {u v : ℝ} (h : u + v = 0)
    (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    hariyaYorWeight L u v ω = exp (u * (ω.1 L.toNNReal - ω.2 L.toNNReal)) := by
  simp [hariyaYorWeight_def, eq_neg_of_add_eq_zero_right h]

/-- For `u = v = 0` the weight is constantly `1`. -/
@[simp]
theorem hariyaYorWeight_zero_zero (L : ℝ) : hariyaYorWeight L 0 0 = 1 := by
  ext ω
  simp [hariyaYorWeight_def]

/-- The real powers of the weight are weights: the `p`-th power multiplies both parameters by
`p`. -/
theorem rpow_hariyaYorWeight (hL : 0 ≤ L) (u v p : ℝ) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    hariyaYorWeight L u v ω ^ p = hariyaYorWeight L (p * u) (p * v) ω := by
  have hA := integral_exp_neg_sub_nonneg hL ω
  rw [hariyaYorWeight_def, hariyaYorWeight_def, mul_rpow (rpow_nonneg hA _) (exp_pos _).le,
    ← rpow_mul hA, ← exp_mul]
  congr 2 <;> ring

/-! ### The mean of the weight -/

/-- The exponentials `exp (θ (ω₁(s) - ω₂(s)))` are integrable jointly in the pair of paths and in
the time `s ∈ (0, L]`. -/
private theorem integrable_exp_mul_sub_prod_restrict (θ L : ℝ) :
    Integrable (fun z : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ ↦
      exp (θ * (z.1.1 z.2.toNNReal - z.1.2 z.2.toNNReal)))
      ((wienerMeasure.prod wienerMeasure).prod (volume.restrict (Ioc 0 L))) := by
  have hc : Continuous fun z : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ ↦
      exp (θ * (z.1.1 z.2.toNNReal - z.1.2 z.2.toNNReal)) := by fun_prop
  have hW := isPreBrownianReal_eval_wienerMeasure
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2
    ⟨.of_forall fun s ↦ hW.integrable_exp_mul_eval_sub_eval_prod hW θ s.toNNReal, ?_⟩
  simp_rw [norm_of_nonneg (exp_pos _).le, hW.integral_exp_mul_eval_sub_eval_prod hW]
  exact Continuous.integrableOn_Ioc (by fun_prop)

/-- For `L ≤ 0` only the starting points of the paths enter the weight, which is almost surely
constant. -/
theorem hariyaYorWeight_ae_eq_const (hL : L ≤ 0) (u v : ℝ) :
    hariyaYorWeight L u v =ᵐ[wienerMeasure.prod wienerMeasure] fun _ ↦ L ^ (-(u + v)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_eval_zero_wienerMeasure,
    Measure.quasiMeasurePreserving_snd.ae ae_eval_zero_wienerMeasure] with ω h1 h2
  have hA : ∫ s in (0 : ℝ)..L, exp (-(ω.1 s.toNNReal - ω.2 s.toNNReal)) =
      ∫ _ in (0 : ℝ)..L, 1 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_ge hL] at hs
    simp [toNNReal_of_nonpos hs.2, h1, h2]
  rw [hariyaYorWeight_def, hA]
  simp [toNNReal_of_nonpos hL, h1, h2]

/-- Every real power of the exponential functional is square integrable: by Jensen's inequality its
square is controlled by the exponential moments of `ω₁(s) - ω₂(s)`. -/
private theorem memLp_two_hariyaYorWeight_zero_right (hL : 0 < L) (m : ℝ) :
    MemLp (hariyaYorWeight L m 0) 2 (wienerMeasure.prod wienerMeasure) := by
  rw [memLp_two_iff_integrable_sq (measurable_hariyaYorWeight _ _ _).aestronglyMeasurable]
  have hpow : Integrable (fun z : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ ↦
      exp (-1 * (z.1.1 z.2.toNNReal - z.1.2 z.2.toNNReal)) ^ (-(2 * m)))
      ((wienerMeasure.prod wienerMeasure).prod (volume.restrict (Ioc 0 L))) := by
    refine (integrable_exp_mul_sub_prod_restrict (2 * m) L).congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [← exp_mul]
    ring_nf
  refine ((integrable_exp_mul_sub_prod_restrict (-1) L).integral_prod_left_rpow
    (.of_forall fun _ ↦ exp_pos _) hpow).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← rpow_two, rpow_hariyaYorWeight hL.le, hariyaYorWeight_def,
    intervalIntegral.integral_of_le hL.le]
  simp

/-- **The Hariya–Yor weight has finite mean** under two independent standard Brownian motions, for
all real parameters `u` and `v`. -/
theorem integrable_hariyaYorWeight (L u v : ℝ) :
    Integrable (hariyaYorWeight L u v) (wienerMeasure.prod wienerMeasure) := by
  rcases le_or_gt L 0 with hL | hL
  · exact (integrable_const _).congr (hariyaYorWeight_ae_eq_const hL u v).symm
  have hW := isPreBrownianReal_eval_wienerMeasure
  refine ((memLp_two_hariyaYorWeight_zero_right hL (u + v)).integrable_mul
    (hW.memLp_exp_mul_eval_sub_eval_prod hW (-v) L.toNNReal (p := 2) ENNReal.ofNat_ne_top)).congr
    (.of_forall fun ω ↦ ?_)
  rw [hariyaYorWeight_eq_mul L u v, Pi.mul_apply, neg_mul]

/-- **The Hariya–Yor weight has positive mean** under two independent standard Brownian motions. -/
theorem integral_hariyaYorWeight_pos (hL : 0 < L) (u v : ℝ) :
    0 < ∫ ω, hariyaYorWeight L u v ω ∂(wienerMeasure.prod wienerMeasure) := by
  have hexp : (fun ω ↦ exp (log (hariyaYorWeight L u v ω))) = hariyaYorWeight L u v :=
    funext fun ω ↦ exp_log (hariyaYorWeight_pos hL u v ω)
  have h := integral_exp_pos (μ := wienerMeasure.prod wienerMeasure)
    (hexp ▸ integrable_hariyaYorWeight L u v)
  rwa [hexp] at h

/-- For `u + v = 0` the Hariya–Yor weight has mean `exp (u² L)`. -/
theorem integral_hariyaYorWeight_of_add_eq_zero (hL : 0 ≤ L) {u v : ℝ} (h : u + v = 0) :
    ∫ ω, hariyaYorWeight L u v ω ∂(wienerMeasure.prod wienerMeasure) = exp (u ^ 2 * L) := by
  have hW := isPreBrownianReal_eval_wienerMeasure
  simp_rw [hariyaYorWeight_of_add_eq_zero L h]
  rw [hW.integral_exp_mul_eval_sub_eval_prod hW, coe_toNNReal L hL]

/-- The exponential functional `∫₀ᴸ e^{-(ω₁(s) - ω₂(s))} ds`, which is the Hariya–Yor weight with
parameters `-1` and `0`, has mean `exp L - 1`. -/
theorem integral_hariyaYorWeight_neg_one_zero (hL : 0 ≤ L) :
    ∫ ω, hariyaYorWeight L (-1) 0 ω ∂(wienerMeasure.prod wienerMeasure) = exp L - 1 := by
  have hW := isPreBrownianReal_eval_wienerMeasure
  have h (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : hariyaYorWeight L (-1) 0 ω =
      ∫ s in Ioc 0 L, exp (-1 * (ω.1 s.toNNReal - ω.2 s.toNNReal)) := by
    simp [hariyaYorWeight_def, intervalIntegral.integral_of_le hL]
  have hexp : EqOn (fun s : ℝ ↦ exp ((-1) ^ 2 * (s.toNNReal : ℝ))) exp (uIcc 0 L) := fun s hs ↦ by
    rw [uIcc_of_le hL] at hs
    simp [coe_toNNReal s hs.1]
  simp_rw [h]
  rw [integral_integral_swap (integrable_exp_mul_sub_prod_restrict (-1) L)]
  simp_rw [hW.integral_exp_mul_eval_sub_eval_prod hW]
  rw [← intervalIntegral.integral_of_le hL, intervalIntegral.integral_congr hexp, integral_exp,
    exp_zero]

/-- Scaling both boundary parameters by a convex power exponent gives a mean at least as
large as that power of the original mean. -/
theorem rpow_integral_hariyaYorWeight_le (hL : 0 ≤ L) (u v : ℝ) {p : ℝ}
    (hp : p ≤ 0 ∨ 1 ≤ p) :
    (∫ ω, hariyaYorWeight L u v ω ∂(wienerMeasure.prod wienerMeasure)) ^ p ≤
      ∫ ω, hariyaYorWeight L (p * u) (p * v) ω ∂(wienerMeasure.prod wienerMeasure) := by
  simp_rw [← rpow_hariyaYorWeight hL]
  rcases hL.eq_or_lt with rfl | hL
  · have h := hariyaYorWeight_ae_eq_const (L := 0) le_rfl u v
    have hpw := h.fun_comp (fun x : ℝ ↦ x ^ p)
    simp only [Function.comp_def] at hpw
    rw [integral_congr_ae h, integral_congr_ae hpw]
    simp
  have hi' : Integrable (fun ω ↦ hariyaYorWeight L u v ω ^ p)
      (wienerMeasure.prod wienerMeasure) := by
    simp_rw [rpow_hariyaYorWeight hL.le]
    exact integrable_hariyaYorWeight L (p * u) (p * v)
  simpa only [average_eq_integral] using
    Real.rpow_average_le_average_rpow hp
      (Filter.Eventually.of_forall (hariyaYorWeight_pos hL u v)) hi'

/-- The Hariya–Yor weight with parameters `1` and `0` has mean at least `(exp L - 1)⁻¹`.
For `0 ≤ L`, this lower bound is the reciprocal of the mean of the Brownian exponential
functional. -/
theorem integral_hariyaYorWeight_one_zero_ge (L : ℝ) :
    (exp L - 1)⁻¹ ≤ ∫ ω, hariyaYorWeight L 1 0 ω ∂(wienerMeasure.prod wienerMeasure) := by
  rcases le_or_gt 0 L with hL | hL
  · simpa [integral_hariyaYorWeight_neg_one_zero hL, Real.rpow_neg_one] using
      rpow_integral_hariyaYorWeight_le hL (-1) 0 (p := -1) (Or.inl (by norm_num))
  rw [integral_congr_ae (hariyaYorWeight_ae_eq_const hL.le 1 0)]
  simpa [Real.rpow_neg_one] using
    (inv_le_inv_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr hL)) hL).mpr
      (le_sub_iff_add_le.mpr (add_one_le_exp L))

end TauCeti
