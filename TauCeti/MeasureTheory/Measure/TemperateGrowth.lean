/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Temperate growth from uniformly bounded interval masses

A measure on the real line with uniformly bounded mass on the integer unit intervals
integrates every weight `(1 + ‖x‖) ^ p` with `p < -1`. In particular it has temperate
growth in Mathlib's sense, and hence defines a tempered distribution. No absolute
continuity or absence of atoms is required.

This applies to uniformly locally bounded convolution-harmonic measures, permitting
the use of Fourier transforms of tempered distributions in their rigidity theory.
Only bounds on the integer intervals are needed; bounds on all translated unit
intervals imply this hypothesis directly.

Restricting a measure of temperate growth to a set keeps temperate growth
(`MeasureTheory.Measure.HasTemperateGrowth.restrict`), so for instance Lebesgue measure on a
half-line defines a tempered distribution, the Heaviside function.

A measure of temperate growth gives finite mass to every ball about `0`
(`MeasureTheory.Measure.HasTemperateGrowth.measure_closedBall_lt_top`). So it is σ-finite
(`MeasureTheory.Measure.HasTemperateGrowth.sigmaFinite`), and its surface measure on the unit sphere
is finite (`MeasureTheory.Measure.HasTemperateGrowth.isFiniteMeasure_toSphere`).

The weight `(1 + ‖x‖) ^ n * exp (-b ‖x‖ ^ 2)` with `b > 0` is integrable against every measure of
temperate growth on a normed group whose open sets are measurable
(`MeasureTheory.Measure.integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm`), in particular
against every additive Haar measure of a finite-dimensional real normed space with its Borel sets.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  2nd edition, Wiley, 1971, Chapter XI, for uniformly locally bounded measures in renewal
  theory.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace MeasureTheory.Measure

/-- The restriction of a measure of temperate growth to a set has temperate growth. -/
instance HasTemperateGrowth.restrict {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) [μ.HasTemperateGrowth] (s : Set E) : (μ.restrict s).HasTemperateGrowth :=
  ⟨⟨μ.integrablePower, (integrable_pow_neg_integrablePower μ).restrict⟩⟩

section Finite

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)
  [μ.HasTemperateGrowth]

/-- A measure of temperate growth gives finite mass to every ball about `0`. -/
theorem HasTemperateGrowth.measure_closedBall_lt_top (r : ℝ) :
    μ (Metric.closedBall 0 r) < ⊤ := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [Metric.closedBall_eq_empty.2 hr]
  refine (measure_mono fun x hx ↦ ?_).trans_lt
    ((integrable_pow_neg_integrablePower μ).measure_norm_ge_lt_top
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + r) (-(μ.integrablePower : ℝ))))
  have hx : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 hx
  rw [mem_ofPred_eq, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by simp)

/-- A measure of temperate growth is σ-finite. This is not an instance, so that the search for
`SigmaFinite` does not lead to `HasTemperateGrowth`. -/
theorem HasTemperateGrowth.sigmaFinite : SigmaFinite μ :=
  ⟨⟨{ set := fun n : ℕ ↦ Metric.closedBall 0 n
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ measure_closedBall_lt_top μ n
      spanning := Metric.iUnion_closedBall_nat 0 }⟩⟩

/-- The surface measure on the unit sphere of a measure of temperate growth is finite. -/
instance HasTemperateGrowth.isFiniteMeasure_toSphere [NormedSpace ℝ E] [BorelSpace E] :
    IsFiniteMeasure μ.toSphere where
  measure_univ_lt_top := by
    rw [toSphere_apply_univ']
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) <|
      (measure_mono (sdiff_subset.trans Metric.ball_subset_closedBall)).trans_lt
        (measure_closedBall_lt_top μ 1)

end Finite

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- For `b > 0`, the polynomial-times-Gaussian weight `(1 + ‖x‖) ^ n * exp (-b ‖x‖ ^ 2)` is
integrable against every measure of temperate growth on a normed group with measurable open sets. -/
theorem integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm (μ : Measure E)
    [μ.HasTemperateGrowth] {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ n * Real.exp (-b * ‖x‖ ^ 2)) μ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ r : ℝ,
      (1 + r) ^ (n + μ.integrablePower) * Real.exp (-b * r ^ 2) ≤ M :=
    ⟨_, fun _ ↦ TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hb _⟩
  refine ((integrable_pow_neg_integrablePower μ).const_mul M).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx.le, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx _)]
  calc (1 + ‖x‖) ^ n * Real.exp (-b * ‖x‖ ^ 2) * (1 + ‖x‖) ^ μ.integrablePower
      = (1 + ‖x‖) ^ (n + μ.integrablePower) * Real.exp (-b * ‖x‖ ^ 2) := by ring
    _ ≤ M := hM ‖x‖

/-- For `b > 0`, the weight `(1 + ‖x‖) ^ n * exp (-b ‖x‖ ^ 2 / 2)` is integrable against every
measure of temperate growth on a normed group with measurable open sets. -/
theorem integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm_div_two (μ : Measure E)
    [μ.HasTemperateGrowth] {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ n * Real.exp (-b * ‖x‖ ^ 2 / 2)) μ := by
  simpa only [neg_mul, neg_div, div_mul_eq_mul_div] using
    integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm μ (half_pos hb) n

end Gaussian

/-- Uniformly bounded masses on the integer unit intervals imply integrability of every
inverse power of `1 + ‖x‖` of order greater than one. The measure may have atoms. -/
theorem integrable_one_add_norm_rpow_of_measure_Icc_int_le (μ : Measure ℝ)
    {C : ℝ≥0} (hμ : ∀ n : ℤ, μ (Icc (n : ℝ) (n + 1)) ≤ C)
    {p : ℝ} (hp : p < -1) :
    Integrable (fun x : ℝ => (1 + ‖x‖) ^ p) μ := by
  let f : ℝ → ℝ := fun x => (1 + ‖x‖) ^ p
  let b : ℤ → ℝ := fun n => (2 : ℝ) ^ (-p) * (1 + ‖(n : ℝ)‖) ^ p
  have hf : Continuous f := by
    exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
  -- On each unit interval, the weight is bounded by a constant times its value at the left end.
  have hb (n : ℤ) {x : ℝ} (hx : x ∈ Icc (n : ℝ) (n + 1)) : ‖f x‖ ≤ b n := by
    have hxn : ‖x - n‖ ≤ 1 := by
      simpa [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc (Icc_subset_uIcc hx)
    have h := TauCeti.one_add_norm_rpow_le_two_rpow_abs_mul_of_norm_sub_le_one p hxn
    rw [Real.norm_of_nonneg (by positivity)]
    rwa [abs_of_nonpos (by linarith : p ≤ 0)] at h
  have hi (n : ℤ) : IntegrableOn f (Icc (n : ℝ) (n + 1)) μ := by
    have hm : μ (Icc (n : ℝ) (n + 1)) < ⊤ :=
      (hμ n).trans_lt (by simp)
    let : IsFiniteMeasure (μ.restrict (Icc (n : ℝ) (n + 1))) :=
      ⟨by simpa using hm⟩
    exact ⟨hf.aestronglyMeasurable, .of_bounded
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => hb n hx)⟩
  have hs : Summable (fun n : ℤ => (1 + ‖(n : ℝ)‖) ^ p) := by
    simpa only [Real.norm_eq_abs] using TauCeti.summable_one_add_abs_int_rpow hp
  -- Sum the interval integrals using the uniform mass bound; overlaps at atoms cause no problem.
  have hsum : Summable fun n : ℤ => ∫ x in Icc (n : ℝ) (n + 1), ‖f x‖ ∂μ := by
    refine (hs.mul_left ((2 : ℝ) ^ (-p) * C)).of_nonneg_of_le
      (fun n => integral_nonneg fun x => norm_nonneg _) fun n => ?_
    have hm : μ (Icc (n : ℝ) (n + 1)) < ⊤ := (hμ n).trans_lt (by simp)
    have hmass : μ.real (Icc (n : ℝ) (n + 1)) ≤ C := by
      exact ENNReal.toReal_mono (by simp) (hμ n)
    calc
      (∫ x in Icc (n : ℝ) (n + 1), ‖f x‖ ∂μ) ≤
          b n * μ.real (Icc (n : ℝ) (n + 1)) := by
        simpa only [norm_norm, Real.norm_of_nonneg (integral_nonneg
          (fun x : ℝ => norm_nonneg (f x)))] using
          norm_setIntegral_le_of_norm_le_const (f := fun x => ‖f x‖) hm
            (fun x hx => by simpa only [norm_norm] using hb n hx)
      _ ≤ b n * C := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = ((2 : ℝ) ^ (-p) * C) * (1 + ‖(n : ℝ)‖) ^ p := by dsimp [b]; ring
  simpa only [iUnion_Icc_intCast, integrableOn_univ] using
    integrableOn_iUnion_of_summable_integral_norm hi hsum

/-- A real-line measure with uniformly bounded mass on integer unit intervals has temperate
growth, so Mathlib's measure-to-tempered-distribution construction applies. -/
theorem hasTemperateGrowth_of_measure_Icc_int_le (μ : Measure ℝ)
    {C : ℝ≥0} (hμ : ∀ n : ℤ, μ (Icc (n : ℝ) (n + 1)) ≤ C) :
    μ.HasTemperateGrowth := by
  refine ⟨2, ?_⟩
  exact μ.integrable_one_add_norm_rpow_of_measure_Icc_int_le hμ (by norm_num)

end MeasureTheory.Measure
