/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Finance.RiskMeasure.ValueAtRisk
import Mathlib.Topology.Bases

/-!
# Average Value at Risk and the Rockafellar–Uryasev formula

The **Average Value at Risk** of a law `μ` on `ℝ` at level `t` is the average of Value at Risk
over the levels below `t`,

`AVaR_t(μ) = t⁻¹ ∫_(0, t) VaR_s(μ) ds`.

For a probability law whose negative part is integrable and a level `0 < t < 1`, it is the least
value of the convex function `g(z) = z + t⁻¹ ∫ max(-x - z, 0) dμ(x)`, and the minimizers of `g` are
exactly the points of the interval `[VaR_t(μ), -q⁻(t)]`, where `q⁻` is the lower quantile
(the **Rockafellar–Uryasev formula**). In particular `VaR_t(μ) ≤ AVaR_t(μ)`.

The proof compares values of `g` directly. For `z' ≤ z`, the increment `g z - g z'` lies between
`(z - z') (1 - t⁻¹ μ(-∞, -z'))` and `(z - z') (1 - t⁻¹ μ(-∞, -z])`, which identifies the
minimizers through the Galois characterizations of the two quantiles. At the minimizer
`z = VaR_t(μ) = -q⁺(t)`, inverse transform sampling writes the integral as an integral over the
levels in `(0, t)`. The upper and lower quantiles agree at almost every level
(`MeasureTheory.Measure.upperQuantile_ae_eq_quantile`), which also gives `AVaR_1(μ) = -∫ x dμ`.

## Main definitions

* `TauCeti.Finance.averageValueAtRisk μ t`: the Average Value at Risk at level `t`.

## Main results

* `MeasureTheory.Measure.upperQuantile_ae_eq_quantile`: the upper and lower quantiles agree at
  almost every level in `(0, 1)`.
* `TauCeti.Finance.averageValueAtRisk_eq_neg_setIntegral_quantile`: Average Value at Risk is minus
  the average of the lower quantile over the levels below `t`.
* `TauCeti.Finance.averageValueAtRisk_one`: `AVaR_1(μ) = -∫ x dμ`.
* `TauCeti.Finance.isLeast_averageValueAtRisk`: the Rockafellar–Uryasev formula and the interval
  of minimizers.
* `TauCeti.Finance.valueAtRisk_le_averageValueAtRisk`: `VaR_t(μ) ≤ AVaR_t(μ)`.

## References

* C. Acerbi, D. Tasche, *On the coherence of expected shortfall*, J. Banking Finance 26 (2002),
  1487–1503, Definitions 2.5 and 2.6, Proposition 4.2 and Corollary 4.3.
* R. T. Rockafellar, S. Uryasev, *Conditional value-at-risk for general loss distributions*,
  J. Banking Finance 26 (2002), 1443–1471, Theorem 10.
* H. Föllmer, A. Schied, *Convex and coherent risk measures*, in Encyclopedia of Quantitative
  Finance, Wiley, 2010, equation (2.1), p. 3.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

/-- The upper and lower quantiles of a law on `ℝ` agree at almost every level in `(0, 1)`: the
levels where they differ index pairwise disjoint nonempty open intervals, so they are countable. -/
theorem upperQuantile_ae_eq_quantile (μ : Measure ℝ) :
    μ.upperQuantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] μ.quantile := by
  set D := {s ∈ Ioo (0 : ℝ) 1 | μ.quantile s < μ.upperQuantile s}
  have hdisj : ∀ s ∈ D, ∀ s' ∈ D, s < s' →
      Disjoint (Ioo (μ.quantile s) (μ.upperQuantile s))
        (Ioo (μ.quantile s') (μ.upperQuantile s')) := fun s hs s' hs' h ↦
    Set.disjoint_left.2 fun x hx hx' ↦ (hx.2.trans_le
      (upperQuantile_le_quantile μ hs.1.1 h hs'.1.2)).not_gt hx'.1
  have hD : D.Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun s ↦
      Ioo (μ.quantile s) (μ.upperQuantile s)) (fun s hs s' hs' hne ↦ ?_)
      (fun _ _ ↦ isOpen_Ioo) fun s hs ↦ nonempty_Ioo.2 hs.2
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdisj s hs s' hs' h
    · exact (hdisj s' hs' s hs h).symm
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hD.ae_notMem volume] with s hs hs01
  exact le_antisymm (not_lt.1 fun h ↦ hs ⟨hs01, h⟩) (quantile_le_upperQuantile μ hs01.1 hs01.2)

end MeasureTheory.Measure

namespace TauCeti.Finance

/-- **Average Value at Risk** at level `t` of a law `μ` on `ℝ`: the average
`t⁻¹ ∫_(0, t) VaR_s(μ) ds` of Value at Risk over the levels `0 < s < t`. -/
noncomputable def averageValueAtRisk (μ : Measure ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in Ioo 0 t, valueAtRisk μ s

/-- The defining formula of Average Value at Risk. -/
theorem averageValueAtRisk_def (μ : Measure ℝ) (t : ℝ) :
    averageValueAtRisk μ t = t⁻¹ * ∫ s in Ioo 0 t, valueAtRisk μ s :=
  (rfl)

variable {μ : Measure ℝ} {t z z' : ℝ}

/-- Average Value at Risk is minus the average of the lower quantile over the levels `0 < s < t`:
the upper quantile in the definition may be replaced by the lower one. Above the level `1` both
quantiles are the junk value `0`. -/
theorem averageValueAtRisk_eq_neg_setIntegral_quantile (μ : Measure ℝ) (t : ℝ) :
    averageValueAtRisk μ t = -(t⁻¹ * ∫ s in Ioo 0 t, μ.quantile s) := by
  have hae := Measure.upperQuantile_ae_eq_quantile μ
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
  rw [averageValueAtRisk_def, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [hae, (countable_singleton (1 : ℝ)).ae_notMem volume] with s hs hs1 hst
  rcases lt_or_gt_of_ne (mem_singleton_iff.not.1 hs1) with h | h
  · rw [valueAtRisk_def, hs ⟨hst.1, h⟩]
  · rw [valueAtRisk_of_one_le μ h.le, Measure.quantile_of_one_lt μ h, neg_zero]

/-- **Average Value at Risk at level one** is minus the mean: `AVaR_1(μ) = -∫ x dμ`. Both sides are
the junk value `0` when the law has no finite first moment. -/
theorem averageValueAtRisk_one (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    averageValueAtRisk μ 1 = -∫ x, x ∂μ := by
  rw [averageValueAtRisk_eq_neg_setIntegral_quantile μ 1, inv_one, one_mul,
    Measure.setIntegral_quantile_eq_integral]

/-- If the negative part of a finite law is integrable, so is `x ↦ max (-x - z) 0` for every
`z`: it is at most `max (-x) 0 + |z|`. -/
theorem integrable_max_neg_sub [IsFiniteMeasure μ] (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ)
    (z : ℝ) : Integrable (fun x : ℝ ↦ max (-x - z) 0) μ := by
  refine (hμ.add (integrable_const |z|)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _), Pi.add_apply]
  exact max_le (by linarith [le_max_left (-x) 0, neg_abs_le z]) (by positivity)

/-- **The left increment bound.** For `z' ≤ z`, lowering the threshold from `-z'` to `-z` lowers
`∫ max (-x - ·) 0 dμ` by at least `(z - z') μ (-∞, -z]`. -/
theorem mul_measureReal_Iic_le_integral_sub [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (hz : z' ≤ z) :
    (z - z') * μ.real (Iic (-z)) ≤
      ∫ x, max (-x - z') 0 ∂μ - ∫ x, max (-x - z) 0 ∂μ := by
  rw [← integral_sub (integrable_max_neg_sub hμ z') (integrable_max_neg_sub hμ z), mul_comm,
    ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Iic]
  refine integral_mono ((integrable_const _).indicator measurableSet_Iic)
    ((integrable_max_neg_sub hμ z').sub (integrable_max_neg_sub hμ z)) fun x ↦ ?_
  simp only [indicator_apply, mem_Iic]
  split_ifs with hx
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · exact sub_nonneg.2 (max_le_max (by linarith) le_rfl)

/-- **The right increment bound.** For `z' ≤ z`, lowering the threshold from `-z'` to `-z` lowers
`∫ max (-x - ·) 0 dμ` by at most `(z - z') μ (-∞, -z')`. -/
theorem integral_sub_le_mul_measureReal_Iio [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (hz : z' ≤ z) :
    ∫ x, max (-x - z') 0 ∂μ - ∫ x, max (-x - z) 0 ∂μ ≤ (z - z') * μ.real (Iio (-z')) := by
  rw [← integral_sub (integrable_max_neg_sub hμ z') (integrable_max_neg_sub hμ z), mul_comm,
    ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Iio]
  refine integral_mono ((integrable_max_neg_sub hμ z').sub (integrable_max_neg_sub hμ z))
    ((integrable_const _).indicator measurableSet_Iio) fun x ↦ ?_
  simp only [indicator_apply, mem_Iio]
  split_ifs with hx
  · exact sub_le_iff_le_add'.2 (max_le (by linarith [le_max_left (-x - z) 0])
      (by linarith [le_max_right (-x - z) 0]))
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

/-- Bounds for the increments of the Rockafellar–Uryasev function
`g z = z + t⁻¹ ∫ max (-x - z) 0 dμ`: for `t > 0` and `z' ≤ z`, the increment `g z - g z'` lies
between `(z - z') (1 - t⁻¹ μ (-∞, -z'))` and `(z - z') (1 - t⁻¹ μ (-∞, -z])`. -/
private theorem increment_bounds [IsFiniteMeasure μ] (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ)
    (h0 : 0 < t) (hz : z' ≤ z) :
    (z - z') * (1 - t⁻¹ * μ.real (Iio (-z'))) ≤
        (z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) - (z' + t⁻¹ * ∫ x, max (-x - z') 0 ∂μ) ∧
      (z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) - (z' + t⁻¹ * ∫ x, max (-x - z') 0 ∂μ) ≤
        (z - z') * (1 - t⁻¹ * μ.real (Iic (-z))) := by
  have ht : 0 < t⁻¹ := inv_pos.2 h0
  have h₁ := mul_le_mul_of_nonneg_left (mul_measureReal_Iic_le_integral_sub hμ hz) ht.le
  have h₂ := mul_le_mul_of_nonneg_left (integral_sub_le_mul_measureReal_Iio hμ hz) ht.le
  constructor <;> nlinarith

/-- The value of the Rockafellar–Uryasev function at `z = VaR_t(μ) = -q⁺(t)` is
`-t⁻¹ ∫_(0, t) q⁻(s) ds`, by inverse transform sampling. -/
private theorem value_at_valueAtRisk [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) :
    valueAtRisk μ t + t⁻¹ * ∫ x, max (-x - valueAtRisk μ t) 0 ∂μ = averageValueAtRisk μ t := by
  set Q := μ.upperQuantile t
  set φ : ℝ → ℝ := fun s ↦ max (-μ.quantile s - -Q) 0
  have hmap := Measure.map_quantile_volume_Ioo μ
  -- Inverse transform sampling turns the integral into an integral over levels.
  have hint : IntegrableOn φ (Ioo 0 1) := by
    have := integrable_max_neg_sub hμ (-Q)
    rw [← hmap] at this
    exact (integrable_map_measure (by fun_prop) (Measure.measurable_quantile μ).aemeasurable).1 this
  have htrans : ∫ x, max (-x - -Q) 0 ∂μ = ∫ s in Ioo 0 1, φ s := by
    conv_lhs => rw [← hmap]
    exact integral_map (Measure.measurable_quantile μ).aemeasurable (by fun_prop)
  -- Below the level `t` the integrand is `Q - q⁻(s)`, above it `0`.
  have hbelow : ∀ s ∈ Ioo 0 t, φ s = Q - μ.quantile s := fun s hs ↦ by
    have := (Measure.monotoneOn_quantile μ ⟨hs.1, hs.2.trans h1⟩ ⟨h0, h1⟩ hs.2.le).trans
      (Measure.quantile_le_upperQuantile μ h0 h1)
    simp only [φ]
    rw [max_eq_left (by linarith)]
    ring
  have habove : ∀ s ∈ Ioo t 1, φ s = 0 := fun s hs ↦
    max_eq_right (by linarith [Measure.upperQuantile_le_quantile μ h0 hs.1 hs.2])
  have hq : IntegrableOn μ.quantile (Ioo 0 t) := by
    refine (((integrableOn_const (by simp) : IntegrableOn (fun _ ↦ Q) (Ioo 0 t))).sub
      (hint.mono_set (Ioo_subset_Ioo_right h1.le))).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    rw [Pi.sub_apply, hbelow s hs]
    ring
  have hsplit : ∫ s in Ioo 0 1, φ s = t * Q - ∫ s in Ioo 0 t, μ.quantile s := by
    rw [← Ioc_union_Ioo_eq_Ioo h0.le h1,
      setIntegral_union (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self)
      measurableSet_Ioo (hint.mono_set (Ioc_subset_Ioo_right h1))
      (hint.mono_set (Ioo_subset_Ioo_left h0.le)), setIntegral_eq_zero_of_forall_eq_zero habove,
      add_zero, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hbelow,
      integral_sub (integrableOn_const (by simp)) hq, setIntegral_const, Real.volume_real_Ioo_of_le
      h0.le, sub_zero, smul_eq_mul]
  rw [averageValueAtRisk_eq_neg_setIntegral_quantile μ t, valueAtRisk_def, htrans, hsplit]
  field_simp
  ring

/-- The points of `[VaR_t(μ), -q⁻(t)]` minimize the Rockafellar–Uryasev function: there
`μ (-∞, -z₀) ≤ t ≤ μ (-∞, -z₀]`. -/
private theorem le_of_mem_Icc [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ)
    (h0 : 0 < t) (h1 : t < 1) {z₀ : ℝ} (hz₀ : z₀ ∈ Icc (valueAtRisk μ t) (-μ.quantile t)) (z : ℝ) :
    z₀ + t⁻¹ * ∫ x, max (-x - z₀) 0 ∂μ ≤ z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ := by
  have hQ : μ.real (Iio (-z₀)) ≤ t :=
    (Measure.le_upperQuantile_iff μ h0 h1).1 (by rw [valueAtRisk_def] at hz₀; linarith [hz₀.1])
  have hq : t ≤ μ.real (Iic (-z₀)) := by
    rw [← cdf_eq_real, ← Measure.quantile_le_iff μ h0 h1]
    linarith [hz₀.2]
  rcases le_total z₀ z with hz | hz
  · have := (increment_bounds hμ h0 hz).1
    have : t⁻¹ * μ.real (Iio (-z₀)) ≤ 1 := by
      rw [inv_mul_le_iff₀ h0]
      linarith
    nlinarith
  · have := (increment_bounds hμ h0 hz).2
    have : 1 ≤ t⁻¹ * μ.real (Iic (-z₀)) := by
      rw [le_inv_mul_iff₀ h0]
      linarith
    nlinarith

/-- The points outside `[VaR_t(μ), -q⁻(t)]` do not minimize the Rockafellar–Uryasev function: its
value there exceeds its value at `VaR_t(μ)`. -/
private theorem lt_of_notMem_Icc [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) {z : ℝ}
    (hz : z ∉ Icc (valueAtRisk μ t) (-μ.quantile t)) :
    valueAtRisk μ t + t⁻¹ * ∫ x, max (-x - valueAtRisk μ t) 0 ∂μ <
      z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ := by
  have hle : ∀ y, μ.real (Iio y) ≤ μ.real (Iic y) := fun y ↦ measureReal_mono Iio_subset_Iic_self
  have hmin := fun z₀ (hz₀ : z₀ ∈ Icc (valueAtRisk μ t) (-μ.quantile t)) ↦
    le_of_mem_Icc hμ h0 h1 hz₀
  have hV : valueAtRisk μ t ∈ Icc (valueAtRisk μ t) (-μ.quantile t) := by
    rw [valueAtRisk_def]
    exact ⟨le_rfl, neg_le_neg (Measure.quantile_le_upperQuantile μ h0 h1)⟩
  rcases not_and_or.1 hz with hz | hz <;> push Not at hz
  · -- Left of `VaR_t`: the function decreases on `[z, z₁]` with `z₁` halfway to `VaR_t`.
    set z₁ := (z + valueAtRisk μ t) / 2 with hz₁
    have hlt : t < μ.real (Iio (-z₁)) := by
      rw [← Measure.upperQuantile_lt_iff μ h0 h1, hz₁]
      rw [valueAtRisk_def] at hz ⊢
      linarith
    have := (increment_bounds hμ h0 (show z ≤ z₁ by rw [hz₁]; linarith)).2
    have : 1 < t⁻¹ * μ.real (Iic (-z₁)) := by
      rw [lt_inv_mul_iff₀ h0]
      linarith [hle (-z₁)]
    have hzz : 0 < z₁ - z := by rw [hz₁]; linarith
    linarith [hmin _ hV z₁, mul_neg_of_pos_of_neg hzz (by linarith : 1 - t⁻¹ *
      μ.real (Iic (-z₁)) < 0)]
  · -- Right of `-q⁻(t)`: the function increases on `[z₁, z]` with `z₁` halfway to `-q⁻(t)`.
    set z₁ := (z + -μ.quantile t) / 2 with hz₁
    have hlt : μ.real (Iic (-z₁)) < t := by
      rw [← cdf_eq_real, ← not_le, ← Measure.quantile_le_iff μ h0 h1, hz₁]
      exact not_le.2 (by linarith)
    have := (increment_bounds hμ h0 (show z₁ ≤ z by rw [hz₁]; linarith)).1
    have : t⁻¹ * μ.real (Iio (-z₁)) < 1 := by
      rw [inv_mul_lt_iff₀ h0]
      linarith [hle (-z₁)]
    have hzz : 0 < z - z₁ := by rw [hz₁]; linarith
    linarith [hmin _ hV z₁, mul_pos hzz (by linarith : 0 < 1 - t⁻¹ * μ.real (Iio (-z₁)))]

/-- **The Rockafellar–Uryasev formula.** For a probability law `μ` on `ℝ` whose negative part is
integrable and a level `0 < t < 1`, Average Value at Risk is the least value of
`z ↦ z + t⁻¹ ∫ max (-x - z) 0 dμ`, and the points where this least value is attained are exactly
those of the interval from `VaR_t(μ)` to minus the lower quantile `-q⁻(t)`. -/
theorem isLeast_averageValueAtRisk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    IsLeast (range fun z : ℝ ↦ z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) (averageValueAtRisk μ t) ∧
      {z : ℝ | z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ = averageValueAtRisk μ t} =
        Icc (valueAtRisk μ t) (-μ.quantile t) := by
  have hmin := fun z₀ (hz₀ : z₀ ∈ Icc (valueAtRisk μ t) (-μ.quantile t)) ↦
    le_of_mem_Icc hμ h0 h1 hz₀
  have hstrict := fun z (hz : z ∉ Icc (valueAtRisk μ t) (-μ.quantile t)) ↦
    lt_of_notMem_Icc hμ h0 h1 hz
  have hV : valueAtRisk μ t ∈ Icc (valueAtRisk μ t) (-μ.quantile t) := by
    rw [valueAtRisk_def]
    exact ⟨le_rfl, neg_le_neg (Measure.quantile_le_upperQuantile μ h0 h1)⟩
  rw [← value_at_valueAtRisk hμ h0 h1]
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hmin _ hV z
  · ext z
    refine ⟨fun hz ↦ by_contra fun h ↦ (hstrict z h).ne' hz, fun hz ↦ ?_⟩
    exact le_antisymm (hmin z hz _) (hmin _ hV z)

/-- **Value at Risk is at most Average Value at Risk.** For a probability law with integrable
negative part and a level `0 < t < 1`, `VaR_t(μ) ≤ AVaR_t(μ)`. -/
theorem valueAtRisk_le_averageValueAtRisk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) :
    valueAtRisk μ t ≤ averageValueAtRisk μ t := by
  rw [← value_at_valueAtRisk hμ h0 h1, le_add_iff_nonneg_right]
  exact mul_nonneg (inv_pos.2 h0).le (integral_nonneg fun x ↦ le_max_right _ _)

end TauCeti.Finance
