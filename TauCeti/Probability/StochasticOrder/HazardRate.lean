/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Cdf

/-!
# Hazard rate, reversed hazard rate, likelihood ratio and mean residual life orders

For measures `μ, ν` on `ℝ` write `S_μ(x) = μ.real (Ioi x)` for the survival function and
`F_μ(x) = μ.real (Iic x)` for the distribution function. This file defines four orders, each in
cross-multiplied form so that no division is needed:

* `TauCeti.HazardRateLE μ ν`: `S_μ(y) S_ν(x) ≤ S_μ(x) S_ν(y)` for `x ≤ y`, that is `S_ν / S_μ`
  is nondecreasing;
* `TauCeti.ReversedHazardRateLE μ ν`: `F_μ(y) F_ν(x) ≤ F_μ(x) F_ν(y)` for `x ≤ y`, that is
  `F_ν / F_μ` is nondecreasing;
* `TauCeti.LikelihoodRatioLE μ ν`: `μ(t) ν(s) ≤ μ(s) ν(t)` for measurable sets `s` lying below `t`;
* `TauCeti.MeanResidualLifeLE μ ν`: both laws are integrable and
  `S_ν(t) ∫ (x - t)⁺ dμ ≤ S_μ(t) ∫ (x - t)⁺ dν` for every `t`, that is the mean residual life
  `E [X - t | X > t]` of `μ` is at most that of `ν` wherever both are defined.

## Main results

* `TauCeti.LikelihoodRatioLE.hazardRateLE` and `TauCeti.LikelihoodRatioLE.reversedHazardRateLE`:
  the likelihood ratio order implies both hazard rate orders.
* `TauCeti.HazardRateLE.cdf_le` and `TauCeti.ReversedHazardRateLE.cdf_le`: for probability
  measures, either hazard rate order implies the usual stochastic order `cdf ν ≤ cdf μ`.
* `TauCeti.HazardRateLE.meanResidualLifeLE`: for integrable laws, the hazard rate order implies the
  mean residual life order. The proof writes `∫ (x - t)⁺ dμ = ∫ s in Ioi 0, S_μ(t + s)` by the
  layer-cake formula.
* Reflexivity of all four orders, and transitivity of the hazard rate, reversed hazard rate and
  mean residual life orders through a middle law with positive survival (respectively
  distribution) function.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007: (1.B.2)–(1.B.4), p. 16,
  Theorem 1.B.1, p. 18, (1.B.39), p. 36, Theorem 1.B.42, p. 38, (1.C.1)–(1.C.3), p. 42,
  Theorem 1.C.1, p. 43, (2.A.2)–(2.A.6), p. 82, and Theorem 2.A.1, p. 83.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-- The hazard rate order `μ ≤hr ν`: `S_μ(y) S_ν(x) ≤ S_μ(x) S_ν(y)` for `x ≤ y`, where
`S_μ(x) = μ.real (Ioi x)` is the survival function. -/
def HazardRateLE (μ ν : Measure ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → μ.real (Ioi y) * ν.real (Ioi x) ≤ μ.real (Ioi x) * ν.real (Ioi y)

/-- The reversed hazard rate order `μ ≤rh ν`: `F_μ(y) F_ν(x) ≤ F_μ(x) F_ν(y)` for `x ≤ y`, where
`F_μ(x) = μ.real (Iic x)` is the distribution function. -/
def ReversedHazardRateLE (μ ν : Measure ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → μ.real (Iic y) * ν.real (Iic x) ≤ μ.real (Iic x) * ν.real (Iic y)

/-- The likelihood ratio order `μ ≤lr ν`: for measurable `s` lying below `t`,
`μ(t) ν(s) ≤ μ(s) ν(t)`. -/
def LikelihoodRatioLE (μ ν : Measure ℝ) : Prop :=
  ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t → (∀ x ∈ s, ∀ y ∈ t, x ≤ y) →
    μ.real t * ν.real s ≤ μ.real s * ν.real t

/-- The mean residual life order `μ ≤mrl ν` between laws with finite first moment:
`S_ν(t) ∫ (x - t)⁺ dμ ≤ S_μ(t) ∫ (x - t)⁺ dν` for every `t`. -/
def MeanResidualLifeLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    ∀ t : ℝ, ν.real (Ioi t) * ∫ x, max (x - t) 0 ∂μ ≤ μ.real (Ioi t) * ∫ x, max (x - t) 0 ∂ν

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the hazard rate order. -/
theorem hazardRateLE_def : HazardRateLE μ ν ↔
    ∀ x y : ℝ, x ≤ y → μ.real (Ioi y) * ν.real (Ioi x) ≤ μ.real (Ioi x) * ν.real (Ioi y) :=
  Iff.rfl

/-- Unfolds the reversed hazard rate order. -/
theorem reversedHazardRateLE_def : ReversedHazardRateLE μ ν ↔
    ∀ x y : ℝ, x ≤ y → μ.real (Iic y) * ν.real (Iic x) ≤ μ.real (Iic x) * ν.real (Iic y) :=
  Iff.rfl

/-- Unfolds the likelihood ratio order. -/
theorem likelihoodRatioLE_def : LikelihoodRatioLE μ ν ↔
    ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t → (∀ x ∈ s, ∀ y ∈ t, x ≤ y) →
      μ.real t * ν.real s ≤ μ.real s * ν.real t :=
  Iff.rfl

/-- Unfolds the mean residual life order. -/
theorem meanResidualLifeLE_def : MeanResidualLifeLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧
      ∀ t : ℝ, ν.real (Ioi t) * ∫ x, max (x - t) 0 ∂μ ≤
        μ.real (Ioi t) * ∫ x, max (x - t) 0 ∂ν :=
  Iff.rfl

/-! ### Reflexivity and transitivity -/

/-- The hazard rate order is reflexive. -/
theorem hazardRateLE_refl (μ : Measure ℝ) : HazardRateLE μ μ :=
  fun _ _ _ ↦ (mul_comm _ _).le

/-- The reversed hazard rate order is reflexive. -/
theorem reversedHazardRateLE_refl (μ : Measure ℝ) : ReversedHazardRateLE μ μ :=
  fun _ _ _ ↦ (mul_comm _ _).le

/-- The likelihood ratio order is reflexive. -/
theorem likelihoodRatioLE_refl (μ : Measure ℝ) : LikelihoodRatioLE μ μ :=
  fun _ _ _ _ _ ↦ (mul_comm _ _).le

/-- The mean residual life order is reflexive on integrable laws. -/
theorem meanResidualLifeLE_refl (hμ : Integrable id μ) : MeanResidualLifeLE μ μ :=
  ⟨hμ, hμ, fun _ ↦ le_rfl⟩

/-- The hazard rate order is transitive through a middle law with positive survival function. -/
theorem HazardRateLE.trans (h₁ : HazardRateLE μ ν) (h₂ : HazardRateLE ν ρ)
    (hν : ∀ x, 0 < ν.real (Ioi x)) : HazardRateLE μ ρ := by
  intro x y hxy
  refine le_of_mul_le_mul_left ?_ (hν x)
  nlinarith [mul_le_mul_of_nonneg_right (h₁ x y hxy) (measureReal_nonneg (μ := ρ) (s := Ioi x)),
    mul_le_mul_of_nonneg_left (h₂ x y hxy) (measureReal_nonneg (μ := μ) (s := Ioi x))]

/-- The reversed hazard rate order is transitive through a middle law with positive distribution
function. -/
theorem ReversedHazardRateLE.trans (h₁ : ReversedHazardRateLE μ ν)
    (h₂ : ReversedHazardRateLE ν ρ) (hν : ∀ x, 0 < ν.real (Iic x)) :
    ReversedHazardRateLE μ ρ := by
  intro x y hxy
  refine le_of_mul_le_mul_left ?_ (hν x)
  nlinarith [mul_le_mul_of_nonneg_right (h₁ x y hxy) (measureReal_nonneg (μ := ρ) (s := Iic x)),
    mul_le_mul_of_nonneg_left (h₂ x y hxy) (measureReal_nonneg (μ := μ) (s := Iic x))]

/-- The mean residual life order is transitive through a middle law with positive survival
function. -/
theorem MeanResidualLifeLE.trans (h₁ : MeanResidualLifeLE μ ν) (h₂ : MeanResidualLifeLE ν ρ)
    (hν : ∀ t, 0 < ν.real (Ioi t)) : MeanResidualLifeLE μ ρ := by
  refine ⟨h₁.1, h₂.2.1, fun t ↦ le_of_mul_le_mul_left ?_ (hν t)⟩
  nlinarith [mul_le_mul_of_nonneg_left (h₁.2.2 t) (measureReal_nonneg (μ := ρ) (s := Ioi t)),
    mul_le_mul_of_nonneg_left (h₂.2.2 t) (measureReal_nonneg (μ := μ) (s := Ioi t)),
    integral_nonneg (μ := μ) fun x : ℝ ↦ (le_max_right (x - t) 0 : (0 : ℝ) ≤ max (x - t) 0),
    integral_nonneg (μ := ρ) fun x : ℝ ↦ (le_max_right (x - t) 0 : (0 : ℝ) ≤ max (x - t) 0)]

/-! ### Implications -/

/-- **The likelihood ratio order implies the hazard rate order.** Only `μ` needs to be finite. -/
theorem LikelihoodRatioLE.hazardRateLE [IsFiniteMeasure μ] (h : LikelihoodRatioLE μ ν) :
    HazardRateLE μ ν := by
  intro x y hxy
  by_cases hν : ν (Ioi x) = ∞
  · rw [show ν.real (Ioi x) = 0 by simp [Measure.real, hν], mul_zero]
    positivity
  have hνy : ν (Ioi y) ≠ ∞ := ne_top_of_le_ne_top hν (measure_mono (Ioi_subset_Ioi hxy))
  have hνs : ν (Ioc x y) ≠ ∞ := ne_top_of_le_ne_top hν (measure_mono Ioc_subset_Ioi_self)
  have hd : Disjoint (Ioc x y) (Ioi y) := Ioc_disjoint_Ioi_same
  rw [← Ioc_union_Ioi_eq_Ioi hxy, measureReal_union (μ := μ) hd measurableSet_Ioi,
    measureReal_union (μ := ν) hd measurableSet_Ioi hνs hνy]
  have := h (Ioc x y) (Ioi y) measurableSet_Ioc measurableSet_Ioi
    fun a ha b hb ↦ (ha.2.trans_lt hb).le
  nlinarith

/-- **The likelihood ratio order implies the reversed hazard rate order.** Only `ν` needs to be
finite. -/
theorem LikelihoodRatioLE.reversedHazardRateLE [IsFiniteMeasure ν] (h : LikelihoodRatioLE μ ν) :
    ReversedHazardRateLE μ ν := by
  intro x y hxy
  by_cases hμ : μ (Iic y) = ∞
  · rw [show μ.real (Iic y) = 0 by simp [Measure.real, hμ], zero_mul]
    positivity
  have hμx : μ (Iic x) ≠ ∞ := ne_top_of_le_ne_top hμ (measure_mono (Iic_subset_Iic.2 hxy))
  have hμs : μ (Ioc x y) ≠ ∞ := ne_top_of_le_ne_top hμ (measure_mono Ioc_subset_Iic_self)
  have hd : Disjoint (Iic x) (Ioc x y) := Iic_disjoint_Ioc le_rfl
  rw [← Iic_union_Ioc_eq_Iic hxy, measureReal_union (μ := μ) hd measurableSet_Ioc hμx hμs,
    measureReal_union (μ := ν) hd measurableSet_Ioc]
  have := h (Iic x) (Ioc x y) measurableSet_Iic measurableSet_Ioc
    fun a ha b hb ↦ (mem_Iic.1 ha).trans hb.1.le
  nlinarith

/-- **The hazard rate order implies the usual stochastic order.** -/
theorem HazardRateLE.cdf_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : HazardRateLE μ ν) (x : ℝ) : cdf ν x ≤ cdf μ x := by
  have hS (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Tendsto (fun z ↦ ρ.real (Ioi z)) atBot (𝓝 1) := by
    simpa [Measure.measureReal_Ioi_eq_one_sub_cdf] using (tendsto_cdf_atBot ρ).const_sub 1
  have key : μ.real (Ioi x) * 1 ≤ 1 * ν.real (Ioi x) :=
    le_of_tendsto_of_tendsto ((hS ν).const_mul _) ((hS μ).mul_const _)
      ((eventually_le_atBot x).mono fun z hz ↦ h z x hz)
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf] at key
  linarith

/-- **The reversed hazard rate order implies the usual stochastic order.** -/
theorem ReversedHazardRateLE.cdf_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ReversedHazardRateLE μ ν) (x : ℝ) : cdf ν x ≤ cdf μ x := by
  have hF (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Tendsto (fun y ↦ ρ.real (Iic y)) atTop (𝓝 1) := by
    exact (tendsto_cdf_atTop ρ).congr fun y ↦ cdf_eq_real ρ y
  have key : 1 * ν.real (Iic x) ≤ μ.real (Iic x) * 1 :=
    le_of_tendsto_of_tendsto ((hF μ).mul_const _) ((hF ν).const_mul _)
      ((eventually_ge_atTop x).mono fun y hy ↦ h x y hy)
  rw [cdf_eq_real, cdf_eq_real]
  linarith

/-! ### The stop-loss transform `∫ (x - t)⁺` -/

/-- The positive part `(x - t)⁺` is integrable for a measure on `ℝ` under which `id` is integrable
and `Ioi t` has finite measure: it vanishes off `Ioi t` and is at most `|x| + |t|` on it. -/
theorem integrable_max_sub_zero {ρ : Measure ℝ} (hρ : Integrable id ρ) {t : ℝ}
    (ht : ρ (Ioi t) ≠ ∞) : Integrable (fun x ↦ max (x - t) 0) ρ := by
  have hb : Integrable ((Ioi t).indicator fun x ↦ |x| + |t|) ρ :=
    (hρ.abs.integrableOn.add (integrableOn_const ht)).integrable_indicator measurableSet_Ioi
  refine hb.mono' ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioi t
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (le_max_right _ _),
      max_eq_left (sub_nonneg.2 (le_of_lt hx))]
    linarith [le_abs_self x, neg_abs_le t]
  · rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.2 (not_lt.1 hx)), norm_zero]

/-- For `s ≥ 0`, the superlevel set `{x | s < (x - t)⁺}` is `Ioi (t + s)`. -/
theorem setOf_lt_max_sub_zero {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    {x : ℝ | s < max (x - t) 0} = Ioi (t + s) := by
  ext x
  simp only [mem_ofPred_eq, lt_max_iff, mem_Ioi]
  exact ⟨fun h ↦ h.elim (by intro; linarith) fun h ↦ absurd h (not_lt.2 hs),
    fun h ↦ Or.inl (by linarith)⟩

/-- **Layer-cake formula for the stop-loss transform.** If `(x - t)⁺` is integrable, then
`∫ (x - t)⁺ dρ = ∫ s in Ioi 0, ρ.real (Ioi (t + s))`. -/
theorem integral_max_sub_zero_eq_integral_measureReal_Ioi {ρ : Measure ℝ} {t : ℝ}
    (hf : Integrable (fun x ↦ max (x - t) 0) ρ) :
    ∫ x, max (x - t) 0 ∂ρ = ∫ s in Ioi 0, ρ.real (Ioi (t + s)) := by
  rw [hf.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
  exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
    simp only [setOf_lt_max_sub_zero hs.le]

/-- **The hazard rate order implies the mean residual life order** between integrable laws. No
finiteness of the measures is needed beyond the integrability of `id`. -/
theorem HazardRateLE.meanResidualLifeLE (h : HazardRateLE μ ν) (hμ : Integrable id μ)
    (hν : Integrable id ν) : MeanResidualLifeLE μ ν := by
  refine ⟨hμ, hν, fun t ↦ ?_⟩
  have hR : 0 ≤ μ.real (Ioi t) * ∫ x, max (x - t) 0 ∂ν :=
    mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ le_max_right _ _)
  by_cases hfμ : ¬Integrable (fun x ↦ max (x - t) 0) μ
  · rwa [integral_undef hfμ, mul_zero]
  by_cases hνt : ν (Ioi t) = ∞
  · rwa [show ν.real (Ioi t) = 0 by simp [Measure.real, hνt], zero_mul]
  have hfν := integrable_max_sub_zero hν hνt
  -- The tail `s ↦ ν.real (Ioi (t + s))` is integrable on `Ioi 0` by the layer-cake formula.
  have hint : IntegrableOn (fun s ↦ ν.real (Ioi (t + s))) (Ioi 0) := by
    have hfin : ∫⁻ s in Ioi 0, ν (Ioi (t + s)) < ∞ := by
      rw [← setLIntegral_congr_fun (f := fun s ↦ ν {x | s < max (x - t) 0}) measurableSet_Ioi
        fun s (hs : 0 < s) ↦ by dsimp only; rw [setOf_lt_max_sub_zero hs.le],
        ← lintegral_eq_lintegral_meas_lt (f := fun x ↦ max (x - t) 0) ν
        (ae_of_all _ fun _ ↦ le_max_right _ _) hfν.aemeasurable]
      exact hfν.lintegral_lt_top
    refine ⟨(Antitone.measurable fun a b hab ↦ measure_mono (Ioi_subset_Ioi
      (by linarith : t + a ≤ t + b))).ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    exact (lintegral_mono fun s ↦ ENNReal.ofReal_toReal_le).trans_lt hfin
  rw [integral_max_sub_zero_eq_integral_measureReal_Ioi (not_not.1 hfμ),
    integral_max_sub_zero_eq_integral_measureReal_Ioi hfν, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (hint.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  linarith [h t (t + s) (by linarith), mul_comm (ν.real (Ioi t)) (μ.real (Ioi (t + s)))]

end TauCeti
