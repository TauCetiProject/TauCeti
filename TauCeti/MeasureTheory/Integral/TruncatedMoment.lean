/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Real.Truncation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Truncated moments

Multiplying a squared norm by `min (c * ‖f x‖) 1` gives an integrable weight when `f` has a
finite second moment and `c ≥ 0`. Its integral tends to zero as `c` tends to zero from above.

For a real integrable function `g`, the excess `∫ (|g| - K)⁺` of `|g|` over a level `K` tends to
zero as `K → ∞`. Since `|g| ≤ (|g| - K)⁺ + K`, it controls the integral of `|g ∘ φ|` over a set
`B` by `∫ (|g| - K)⁺ + K P(B)` when `φ` carries `P` to the law of `g`: the integrals of a fixed
law over sets of vanishing mass are uniformly small.

The *truncated second moment* of a measure `μ` on `ℝ` is `L₀ x = ∫_{[-x, x]} y² dμ`. When `μ`
is finite on compacts, it is nondecreasing and increases to the second moment `∫⁻ y² dμ`, which
may be infinite. Without that hypothesis it still tends to the second moment when that is finite.

## Main definitions

* `TauCeti.truncSecondMoment μ x`: the truncated second moment `∫_{[-x, x]} y² dμ`.

## Main results

* `MeasureTheory.Measure.integral_sq_truncate`: the truncated second moment is the second moment of
  the truncation `Real.truncate x`.
* `TauCeti.variance_truncate` expresses the variance of a truncation in terms of its moments.
* `TauCeti.tendsto_sq_integral_truncate_div` compares the squared truncated mean with the
  truncated second moment when the second moment is infinite.
* `TauCeti.integral_min_abs_sq` and `TauCeti.integral_min_one_div_sq` split capped second
  moments into the truncated second moment and a tail term.
* `TauCeti.monotone_truncSecondMoment`, `TauCeti.tendsto_ofReal_truncSecondMoment`: for `μ`
  finite on compacts, the truncated second moment is nondecreasing and increases to the second
  moment `∫⁻ y² dμ`.
* `TauCeti.tendsto_truncSecondMoment_of_lintegral_ne_top`,
  `TauCeti.tendsto_truncSecondMoment_atTop`: the truncated second moment tends to the second
  moment when that is finite, and, for `μ` finite on compacts, to `∞` otherwise.
* `TauCeti.truncSecondMoment_add_sq_mul_measureReal`: the layer-cake formula, for a finite measure,
  `L₀ x + x² μ {|y| > x} = ∫_0^x 2 t μ {|y| > t} dt`.
* `TauCeti.truncSecondMoment_map_sub`: the truncated second moment of a translate.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory.Integrable

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α}
  {f : α → E}

private theorem norm_sq_mul_min_mul_one_le {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ‖r ^ 2 * min (c * r) 1‖ ≤ r ^ 2 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)

/-- For a nonnegative scale, the truncated squared norm is integrable when the squared norm is
integrable. -/
theorem norm_sq_mul_min_mul_one (h : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * min (c * ‖f x‖) 1) μ := by
  have hm : AEMeasurable (fun x ↦ ‖f x‖) μ := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using h.aemeasurable.sqrt
  exact h.mono' (h.aestronglyMeasurable.mul
    ((aemeasurable_const.mul hm).min aemeasurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ norm_sq_mul_min_mul_one_le (norm_nonneg (f x)) hc)

/-- The integral of the truncated squared norm tends to zero as the nonnegative scale tends
to zero. Integrability of the squared norm suffices. -/
theorem tendsto_integral_norm_sq_mul_min_mul_one (h : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    Tendsto (fun c : ℝ ↦ ∫ x, ‖f x‖ ^ 2 * min (c * ‖f x‖) 1 ∂μ)
      (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  have hc : ∀ᶠ c : ℝ in 𝓝[Set.Ici 0] 0, 0 ≤ c := self_mem_nhdsWithin
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ ‖f x‖ ^ 2)
    (hc.mono fun _ hc' ↦ (h.norm_sq_mul_min_mul_one hc').aestronglyMeasurable)
    (hc.mono fun _ hc' ↦ Eventually.of_forall fun x ↦
      norm_sq_mul_min_mul_one_le (norm_nonneg (f x)) hc') h
    (Eventually.of_forall fun x ↦ by
      have ht := (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun c : ℝ ↦ c) (𝓝[Set.Ici 0] 0) (𝓝 0))
      simpa using ((ht.mul_const ‖f x‖).min (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
        (‖f x‖ ^ 2))
  simpa using hlim

end MeasureTheory.Integrable

namespace MeasureTheory

/-- **Excess over a level.** The excess `∫ (|g| - K)⁺` of an integrable real function `g` over
the level `K` tends to zero as `K → ∞`. -/
theorem Integrable.tendsto_integral_max_abs_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) :
    Tendsto (fun K : ℝ ↦ ∫ x, max (|g x| - K) 0 ∂μ) atTop (𝓝 0) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    (memLp_one_iff_integrable.2 hg).tendsto_integral_max_norm_sub_rpow one_ne_zero
      ENNReal.one_ne_top

/-- **Integral over a set, bounded by the excess over a level.** If `φ` carries a finite measure
`P` to `ν` and `g` is `ν`-integrable, then the integral of `|g ∘ φ|` over a set `B` is at most
the excess `∫ (|g| - K)⁺ dν` of `|g|` over the level `K` plus `K` times the mass of `B`. -/
theorem MeasurePreserving.setIntegral_abs_comp_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure α} {φ : Ω → α}
    (hφ : MeasurePreserving φ P ν) {g : α → ℝ} (hg : Integrable g ν) (B : Set Ω) (K : ℝ) :
    ∫ x in B, |g (φ x)| ∂P ≤ ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
  have : IsFiniteMeasure ν := hφ.map_eq ▸ inferInstance
  have hgφ : Integrable (fun x ↦ g (φ x)) P := hφ.integrable_comp_of_integrable hg
  have hex : Integrable (fun y ↦ max (|g y| - K) 0) ν :=
    (hg.abs.sub (integrable_const K)).sup (integrable_zero _ _ _)
  have hexφ : Integrable (fun x ↦ max (|g (φ x)| - K) 0) P :=
    hφ.integrable_comp_of_integrable hex
  calc ∫ x in B, |g (φ x)| ∂P
      ≤ ∫ x in B, (max (|g (φ x)| - K) 0 + K) ∂P :=
        setIntegral_mono hgφ.abs.integrableOn (hexφ.add (integrable_const K)).integrableOn
          fun x ↦ by linarith [le_max_left (|g (φ x)| - K) 0]
    _ = ∫ x in B, max (|g (φ x)| - K) 0 ∂P + K * P.real B := by
        rw [integral_add hexφ.integrableOn (integrable_const K), setIntegral_const, smul_eq_mul,
          mul_comm]
    _ ≤ ∫ x, max (|g (φ x)| - K) 0 ∂P + K * P.real B :=
        add_le_add_left (setIntegral_le_integral hexφ (.of_forall fun x ↦ le_max_right _ _)) _
    _ = ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
        rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable
          (by rw [hφ.map_eq]; exact hex.aestronglyMeasurable)]

end MeasureTheory

namespace TauCeti

open Set MeasureTheory

open scoped ENNReal

/-- The **truncated second moment** `x ↦ ∫_{[-x, x]} y² dμ` of a measure `μ` on `ℝ`; it is `0`
for `x < 0`. -/
noncomputable def truncSecondMoment (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (-x) x, y ^ 2 ∂μ

variable {μ : Measure ℝ}

/-- Unfolding `TauCeti.truncSecondMoment`. -/
theorem truncSecondMoment_def (μ : Measure ℝ) (x : ℝ) :
    truncSecondMoment μ x = ∫ y in Icc (-x) x, y ^ 2 ∂μ :=
  (rfl)

/-- The second moment of the truncation `y 1{|y| ≤ x}` is the truncated second moment at `x`. -/
theorem _root_.MeasureTheory.Measure.integral_sq_truncate (μ : Measure ℝ) (x : ℝ) :
    ∫ y, Real.truncate x y ^ 2 ∂μ = truncSecondMoment μ x := by
  rw [truncSecondMoment_def, ← integral_indicator measurableSet_Icc]
  congr 1 with y
  by_cases hy : y ∈ Icc (-x) x <;> simp [Real.truncate_def, hy]

/-- The truncated second moment vanishes at negative levels, where the window is empty. -/
@[simp]
theorem truncSecondMoment_of_neg (μ : Measure ℝ) {x : ℝ} (hx : x < 0) :
    truncSecondMoment μ x = 0 := by
  rw [truncSecondMoment_def, Icc_eq_empty_of_lt (by linarith), Measure.restrict_empty,
    integral_zero_measure]

/-- The truncated second moment is nonnegative. -/
theorem truncSecondMoment_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ truncSecondMoment μ x :=
  integral_nonneg fun y ↦ sq_nonneg y

/-- A positive truncated second moment at `b` is the integral of an integrable function: `y²` is
integrable on `[-b, b]`. -/
theorem integrableOn_sq_Icc_of_truncSecondMoment_pos {b : ℝ} (hb : 0 < truncSecondMoment μ b) :
    IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ :=
  Integrable.of_integral_ne_zero (by rw [← truncSecondMoment_def]; exact hb.ne')

/-- The truncated second moment is nondecreasing up to any `b` at which `y²` is integrable on
`[-b, b]`. -/
theorem truncSecondMoment_le_of_integrableOn {a b : ℝ} (hab : a ≤ b)
    (hb : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ) :
    truncSecondMoment μ a ≤ truncSecondMoment μ b :=
  setIntegral_mono_set hb (Eventually.of_forall fun y ↦ sq_nonneg y)
    (Eventually.of_forall fun _ hy ↦ Icc_subset_Icc (neg_le_neg hab) hab hy)

/-- The truncated second moment is nondecreasing. -/
theorem monotone_truncSecondMoment [IsFiniteMeasureOnCompacts μ] :
    Monotone (truncSecondMoment μ) := fun _ _ hab ↦
  truncSecondMoment_le_of_integrableOn hab
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc)

/-- The truncated second moment as a lower Lebesgue integral. -/
theorem ofReal_truncSecondMoment [IsFiniteMeasureOnCompacts μ] (x : ℝ) :
    ENNReal.ofReal (truncSecondMoment μ x) = ∫⁻ y in Icc (-x) x, ENNReal.ofReal (y ^ 2) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc)
    (Eventually.of_forall fun y ↦ sq_nonneg y)

/-- The truncated second moment increases to the second moment `∫⁻ y² dμ`, which may be
infinite. -/
theorem tendsto_ofReal_truncSecondMoment [IsFiniteMeasureOnCompacts μ] :
    Tendsto (fun x ↦ ENNReal.ofReal (truncSecondMoment μ x)) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ)) := by
  have hcover := aecover_Icc (μ := μ) tendsto_neg_atTop_atBot tendsto_id
  simpa only [ofReal_truncSecondMoment, id] using
    hcover.lintegral_tendsto_of_countably_generated (f := fun y ↦ ENNReal.ofReal (y ^ 2))
      (by fun_prop)

/-- With finite second moment, the truncated second moment converges to the second moment. -/
theorem tendsto_truncSecondMoment_of_lintegral_ne_top
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ ∞) :
    Tendsto (truncSecondMoment μ) atTop (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ).toReal) := by
  have h0 : 0 ≤ᵐ[μ] fun y : ℝ ↦ y ^ 2 := Eventually.of_forall fun y ↦ sq_nonneg y
  have hi : Integrable (fun y : ℝ ↦ y ^ 2) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal h0).2 h2.lt_top⟩
  rw [← integral_eq_lintegral_of_nonneg_ae h0 (by fun_prop)]
  exact (aecover_Icc tendsto_neg_atTop_atBot tendsto_id).integral_tendsto_of_countably_generated hi

/-- With infinite second moment, the truncated second moment tends to `∞`. -/
theorem tendsto_truncSecondMoment_atTop [IsFiniteMeasureOnCompacts μ]
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) : Tendsto (truncSecondMoment μ) atTop atTop :=
  ENNReal.tendsto_ofReal_nhds_top.1 (h2 ▸ tendsto_ofReal_truncSecondMoment)

section
open Real ProbabilityTheory

/-- The variance of the truncation `y 1{|y| ≤ x}` is the truncated second moment minus the square of
the truncated mean. -/
theorem variance_truncate (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Var[truncate x; μ] = truncSecondMoment μ x - (∫ y, truncate x y ∂μ) ^ 2 := by
  have h : MemLp (truncate x) 2 μ := aemeasurable_id.memLp_truncate_comp x 2
  rw [variance_eq_sub h, ← μ.integral_sq_truncate]
  simp only [Pi.pow_apply]

/-- For `K ≥ 0` and `s > 0`, the truncated mean at `x` is at most
`K μ(ℝ) + s L₀ x + μ {|y| > K} / (4 s)` in absolute value, where `L₀` is the truncated second
moment: if `|y| > K`, then `|y| ≤ s y² + 1 / (4 s)`. -/
private theorem abs_integral_truncate_le (μ : Measure ℝ) [IsFiniteMeasure μ] {x K s : ℝ}
    (hK : 0 ≤ K) (hs : 0 < s) :
    |∫ y, truncate x y ∂μ| ≤
      K * μ.real univ + s * truncSecondMoment μ x + (4 * s)⁻¹ * μ.real {y | K < |y|} := by
  have hms : MeasurableSet {y : ℝ | K < |y|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hsq : Integrable (fun y ↦ truncate x y ^ 2) μ :=
    (aemeasurable_id.memLp_truncate_comp x 2).integrable_sq
  have hind : Integrable ({y : ℝ | K < |y|}.indicator fun _ ↦ (4 * s)⁻¹) μ :=
    (integrable_const _).indicator hms
  have hadd : Integrable (fun y ↦ K + s * truncate x y ^ 2) μ :=
    (integrable_const K).add (hsq.const_mul _)
  have hpt y : |truncate x y| ≤
      K + s * truncate x y ^ 2 + {y : ℝ | K < |y|}.indicator (fun _ ↦ (4 * s)⁻¹) y := by
    rcases le_or_gt |y| K with hy | hy
    · rw [indicator_of_notMem (s := {y : ℝ | K < |y|}) hy.not_gt, add_zero]
      exact ((abs_truncate_le_abs x y).trans hy).trans (le_add_of_nonneg_right (by positivity))
    · rw [indicator_of_mem (s := {y : ℝ | K < |y|}) hy, ← sq_abs (truncate x y)]
      have h : |truncate x y| ≤ s * |truncate x y| ^ 2 + (4 * s)⁻¹ := by
        rw [← sub_nonneg]
        have : s * |truncate x y| ^ 2 + (4 * s)⁻¹ - |truncate x y| =
            (2 * s * |truncate x y| - 1) ^ 2 / (4 * s) := by
          field_simp
          ring
        rw [this]
        positivity
      linarith
  calc |∫ y, truncate x y ∂μ| ≤ ∫ y, |truncate x y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (K + s * truncate x y ^ 2 +
          {y : ℝ | K < |y|}.indicator (fun _ ↦ (4 * s)⁻¹) y) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hadd.add hind)
          (ae_of_all _ hpt)
    _ = _ := by
        rw [integral_add hadd hind, integral_add (integrable_const K) (hsq.const_mul _),
          integral_const_mul, μ.integral_sq_truncate, integral_indicator hms, setIntegral_const,
          integral_const, smul_eq_mul, smul_eq_mul, mul_comm (μ.real univ),
          mul_comm (μ.real {y | K < |y|})]

/-- If `μ` has infinite second moment, then the square of the truncated mean is negligible with
respect to the truncated second moment. -/
theorem tendsto_sq_integral_truncate_div [IsFiniteMeasure μ]
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) :
    Tendsto (fun x ↦ (∫ y, truncate x y ∂μ) ^ 2 / truncSecondMoment μ x) atTop (𝓝 0) := by
  have hs : Tendsto (fun x ↦ √(truncSecondMoment μ x)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_truncSecondMoment_atTop h2)
  suffices h : Tendsto (fun x ↦ (∫ y, truncate x y ∂μ) / √(truncSecondMoment μ x)) atTop (𝓝 0) by
    simpa [div_pow, sq_sqrt, truncSecondMoment_nonneg] using h.pow 2
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  -- the mass of `{K < |y|}` is at most `(δ / 2)²` for some `K`
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ μ.real {y | K < |y|} ≤ (δ / 2) ^ 2 := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := μ)))
    simp only [iSup_singleton, ENNReal.toReal_zero, Real.norm_eq_abs] at h
    exact ((eventually_ge_atTop 0).and
      (h.eventually_le_const (by positivity : 0 < (δ / 2) ^ 2))).exists
  filter_upwards [hs.eventually_gt_atTop 0,
    (hs.const_div_atTop (K * μ.real univ)).eventually_lt_const (half_pos hδ)]
    with x hr hKx
  set r := √(truncSecondMoment μ x)
  have hr2 : truncSecondMoment μ x = r ^ 2 := (sq_sqrt (truncSecondMoment_nonneg _ _)).symm
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hr, div_lt_iff₀ hr]
  rw [div_lt_iff₀ hr] at hKx
  calc |∫ y, truncate x y ∂μ|
      ≤ K * μ.real univ + δ / (4 * r) * r ^ 2 + (4 * (δ / (4 * r)))⁻¹ * μ.real {y | K < |y|} :=
        hr2 ▸ abs_integral_truncate_le μ hK0 (by positivity)
    _ ≤ K * μ.real univ + δ / (4 * r) * r ^ 2 + (4 * (δ / (4 * r)))⁻¹ * (δ / 2) ^ 2 := by gcongr
    _ = K * μ.real univ + δ / 2 * r := by field_simp; ring
    _ < δ * r := by linarith

end

private theorem min_abs_sq_eq_indicator_add (x : ℝ) :
    (fun y : ℝ ↦ (min |y| x) ^ 2) = fun y ↦ (Icc (-x) x).indicator (· ^ 2) y +
      {y : ℝ | x < |y|}.indicator (fun _ ↦ x ^ 2) y := by
  ext y
  rcases le_or_gt |y| x with hy | hy
  · simp [min_eq_left hy, abs_le.1 hy, hy.not_gt]
  · have h : y ∉ Icc (-x) x := fun h ↦ hy.not_ge (abs_le.2 h)
    simp [min_eq_right hy.le, h, hy]

/-- The capped square is integrable if the square is integrable inside the window and the
tail has finite mass. -/
theorem integrable_min_abs_sq {x : ℝ}
    (hsq : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-x) x) μ) (htail : μ {y | x < |y|} ≠ ∞) :
    Integrable (fun y ↦ (min |y| x) ^ 2) μ := by
  rw [min_abs_sq_eq_indicator_add]
  exact (hsq.integrable_indicator measurableSet_Icc).add
    ((integrableOn_const htail).integrable_indicator (measurableSet_lt (by fun_prop) (by fun_prop)))

/-- The integral of the capped square splits at the truncation level. -/
theorem integral_min_abs_sq {x : ℝ}
    (hsq : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-x) x) μ) (htail : μ {y | x < |y|} ≠ ∞) :
    ∫ y, (min |y| x) ^ 2 ∂μ = truncSecondMoment μ x + x ^ 2 * μ.real {y | x < |y|} := by
  have hms : MeasurableSet {y : ℝ | x < |y|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have ht : Integrable ({y : ℝ | x < |y|}.indicator fun _ ↦ x ^ 2) μ :=
    (integrableOn_const htail).integrable_indicator hms
  rw [min_abs_sq_eq_indicator_add, integral_add (hsq.integrable_indicator measurableSet_Icc) ht,
    integral_indicator measurableSet_Icc, truncSecondMoment_def, integral_indicator hms,
    setIntegral_const, smul_eq_mul, mul_comm]

private theorem min_one_div_sq_eq {x : ℝ} (hx : 0 ≤ x) :
    (fun y : ℝ ↦ min 1 ((y / x) ^ 2)) = fun y ↦ (min |y| x) ^ 2 / x ^ 2 := by
  ext y
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [min_pow_of_nonneg (abs_nonneg _) hx.le, sq_abs, ← min_div_div_right (sq_nonneg _),
    div_self (by positivity), min_comm, div_pow]

/-- Integrability of the square capped at one after rescaling. -/
theorem integrable_min_one_div_sq {x : ℝ}
    (hsq : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-x) x) μ) (htail : μ {y | x < |y|} ≠ ∞) :
    Integrable (fun y ↦ min 1 ((y / x) ^ 2)) μ := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [show {y : ℝ | x < |y|} = univ from eq_univ_of_forall fun y ↦
      hx.trans_le (abs_nonneg y)] at htail
    have : IsFiniteMeasure μ := ⟨htail.lt_top⟩
    exact .of_bound (by fun_prop) 1 (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _)
  · rw [min_one_div_sq_eq hx]
    exact (integrable_min_abs_sq hsq htail).div_const _

/-- At a positive scale the capped normalized square integrates to the normalized truncated
second moment plus the tail mass. -/
theorem integral_min_one_div_sq {x : ℝ} (hx : 0 < x)
    (hsq : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-x) x) μ) (htail : μ {y | x < |y|} ≠ ∞) :
    ∫ y, min 1 ((y / x) ^ 2) ∂μ = truncSecondMoment μ x / x ^ 2 + μ.real {y | x < |y|} := by
  rw [min_one_div_sq_eq hx.le, integral_div, integral_min_abs_sq hsq htail, add_div,
    mul_div_cancel_left₀ _ (by positivity)]

/-- The layer-cake formula for `(min |y| x)²`, as a lower integral. -/
private theorem lintegral_ofReal_min_abs_sq (μ : Measure ℝ) [IsFiniteMeasure μ] {x : ℝ}
    (hx : 0 ≤ x) : ∫⁻ y, ENNReal.ofReal ((min |y| x) ^ 2) ∂μ =
      ∫⁻ t in Ioo 0 x, ENNReal.ofReal (2 * t * μ.real {y | t < |y|}) := by
  have h := μ.lintegral_min_rpow_eq (f := fun y ↦ ENNReal.ofReal |y|) (by fun_prop) x.toNNReal
    two_pos
  rw [Real.coe_toNNReal x hx, ENNReal.ofNNReal_toNNReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  convert h using 1
  · refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_min, ENNReal.ofReal_rpow_of_nonneg (le_min (abs_nonneg y) hx) zero_le_two,
      Real.rpow_two]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hset : {y : ℝ | ENNReal.ofReal t < ENNReal.ofReal |y|} = {y | t < |y|} := by
      ext y
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le
    rw [hset, ENNReal.ofReal_mul (by linarith [ht.1]), ENNReal.ofReal_mul zero_le_two,
      ofReal_measureReal, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one]
    ring

/-- **The layer-cake formula for the truncated second moment.** For every real `x`,
`L₀ x + x² μ {|y| > x} = ∫_0^x 2 t μ {|y| > t} dt`; for `x ≥ 0` both sides are the integral of
`(min |y| x)²`. -/
theorem truncSecondMoment_add_sq_mul_measureReal (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    truncSecondMoment μ x + x ^ 2 * μ.real {y | x < |y|} =
      ∫ t in 0..x, 2 * t * μ.real {y | t < |y|} := by
  rcases lt_or_ge x 0 with hx | hx
  · -- At a negative level the window is empty and `{|y| > t}` is everything for `t < 0`.
    have huniv {t : ℝ} (ht : t < 0) : {y : ℝ | t < |y|} = univ :=
      eq_univ_of_forall fun y ↦ ht.trans_le (abs_nonneg y)
    have hprim : ∫ t in 0..x, 2 * t = x ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [truncSecondMoment_of_neg μ hx, zero_add, huniv hx, ← hprim,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae ((volume.ae_ne 0).mono fun t ht0 ht ↦ ?_)
    rw [uIoc_of_ge hx.le] at ht
    rw [huniv (lt_of_le_of_ne ht.2 ht0)]
  have hsq := (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc
    (a := -x) (b := x) (μ := μ)
  have hbdd := integrable_min_abs_sq hsq (measure_ne_top _ _)
  have hmin := integral_min_abs_sq hsq (measure_ne_top _ _)
  have hanti : Antitone fun t : ℝ ↦ μ.real {y : ℝ | t < |y|} := fun s t hst ↦
    measureReal_mono fun y (hy : t < |y|) ↦ hst.trans_lt hy
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] fun t ↦ 2 * t * μ.real {y : ℝ | t < |y|} :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      mul_nonneg (mul_nonneg zero_le_two ht.1.le) measureReal_nonneg
  have hmeas : Measurable fun t ↦ 2 * t * μ.real {y : ℝ | t < |y|} := by
    have := hanti.measurable
    fun_prop
  rw [← hmin, integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ sq_nonneg _) hbdd.1,
    lintegral_ofReal_min_abs_sq μ hx,
    intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]

/-- The truncated second moment of a translate: the image of `μ` under `y ↦ y - c` has truncated
second moment `∫_{[c - x, c + x]} (y - c)² dμ`. -/
theorem truncSecondMoment_map_sub (μ : Measure ℝ) (c x : ℝ) :
    truncSecondMoment (μ.map (· - c)) x = ∫ y in Icc (c - x) (c + x), (y - c) ^ 2 ∂μ := by
  have he : MeasurableEmbedding (· - c : ℝ → ℝ) := (MeasurableEquiv.subRight c).measurableEmbedding
  rw [truncSecondMoment_def, he.setIntegral_map, preimage_sub_const_Icc, neg_add_eq_sub,
    add_comm x c]

end TauCeti
