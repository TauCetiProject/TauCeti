/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Finance.RiskMeasure.ValueAtRisk
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Average Value at Risk and the Rockafellar–Uryasev formula

The **Average Value at Risk** of a law `μ` on `ℝ` at level `t` is the average of Value at Risk
over the levels below `t`,

`AVaR_t(μ) = t⁻¹ ∫_(0, t) VaR_s(μ) ds`.

For a probability law whose negative part is integrable and a level `0 < t < 1`, it is the least
value of the convex function `g(z) = z + t⁻¹ ∫ max(-x - z, 0) dμ(x)`, and the minimizers of `g` are
exactly the points of the interval `[VaR_t(μ), -q⁻(t)]`, where `q⁻` is the lower quantile
(the **Rockafellar–Uryasev formula**). In particular `VaR_t(μ) ≤ AVaR_t(μ)`.

The proof compares values of `g` directly. For all `z`, `z'`, the increment `g z - g z'` lies
between `(z - z') (1 - t⁻¹ μ(-∞, -z'))` and `(z - z') (1 - t⁻¹ μ(-∞, -z])`
(`MeasureTheory.Integrable.integral_max_neg_sub_sub_le_mul_measureReal_Iio` and
`MeasureTheory.Integrable.mul_measureReal_Iic_le_integral_max_neg_sub_sub`), which identifies the
minimizers through the Galois characterizations of the two quantiles. At the minimizer
`z = VaR_t(μ) = -q⁺(t)`, inverse transform sampling writes the integral as an integral over the
levels in `(0, t)`. The upper and lower quantiles agree at almost every level
(`MeasureTheory.Measure.upperQuantile_ae_eq_quantile`), which also gives `AVaR_1(μ) = -∫ x dμ`.

Applied to the law `P.map X` of a position `X : Ω → ℝ` under a probability measure `P`, Average
Value at Risk at a level `0 < t < 1` is a **coherent** risk measure on almost everywhere measurable
positions with integrable negative part: it is antitone for almost sure order, cash invariant,
positively homogeneous and subadditive. Monotonicity and the affine rules are those of Value at
Risk averaged over the levels. Subadditivity comes from the Rockafellar–Uryasev formula: the
objective for `X + Y` at `VaR_t(X) + VaR_t(Y)` is at most the sum of the objectives for `X` and
`Y` at their Values at Risk, because `(-x - y - a - b)⁺ ≤ (-x - a)⁺ + (-y - b)⁺`.

## Main definitions

* `TauCeti.Finance.averageValueAtRisk μ t`: the Average Value at Risk at level `t`.

## Main results

* `TauCeti.Finance.averageValueAtRisk_eq_neg_setIntegral_quantile`: Average Value at Risk is minus
  the average of the lower quantile over the levels below `t`.
* `TauCeti.Finance.averageValueAtRisk_one`: `AVaR_1(μ) = -∫ x dμ`.
* `TauCeti.Finance.averageValueAtRisk_eq_valueAtRisk_add`:
  `AVaR_t(μ) = VaR_t(μ) + t⁻¹ ∫ max (-x - VaR_t(μ)) 0 dμ`.
* `TauCeti.Finance.isLeast_averageValueAtRisk`: the Rockafellar–Uryasev formula and the interval
  of minimizers.
* `TauCeti.Finance.valueAtRisk_le_averageValueAtRisk`: `VaR_t(μ) ≤ AVaR_t(μ)`.
* `TauCeti.Finance.averageValueAtRisk_coherent`: on any probability space and at every level
  `0 < t < 1`, Average Value at Risk of positions is coherent; the four parts are also
  `TauCeti.Finance.averageValueAtRisk_map_le_of_ae_le`,
  `TauCeti.Finance.averageValueAtRisk_map_add_const`, `TauCeti.Finance.averageValueAtRisk_map_smul`
  and `TauCeti.Finance.averageValueAtRisk_map_add_le`.

## References

* C. Acerbi, D. Tasche, *On the coherence of expected shortfall*, J. Banking Finance 26 (2002),
  1487–1503, Definitions 2.5 and 2.6, Proposition 3.1 with its Appendix, Proposition 4.2 and
  Corollary 4.3.
* R. T. Rockafellar, S. Uryasev, *Conditional value-at-risk for general loss distributions*,
  J. Banking Finance 26 (2002), 1443–1471, Theorem 10 and Corollary 12.
* H. Föllmer, A. Schied, *Convex and coherent risk measures*, in Encyclopedia of Quantitative
  Finance, Wiley, 2010, equation (2.1), p. 3.
* R. Coelho, *formal-mathfin* (Lean 4), release v1.11.0, November 2026, states the coherence of
  expected shortfall for integrable losses in the loss convention; it is a prior formalization,
  and nothing here is taken from it.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Finance

/-- **Average Value at Risk** at level `t` of a law `μ` on `ℝ`: the average
`t⁻¹ ∫_(0, t) VaR_s(μ) ds` of Value at Risk over the levels `0 < s < t`. -/
noncomputable def averageValueAtRisk (μ : Measure ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in Ioo 0 t, valueAtRisk μ s

/-- The defining formula of Average Value at Risk. -/
theorem averageValueAtRisk_def (μ : Measure ℝ) (t : ℝ) :
    averageValueAtRisk μ t = t⁻¹ * ∫ s in Ioo 0 t, valueAtRisk μ s :=
  (rfl)

variable {μ : Measure ℝ} {t : ℝ}

/-- At nonpositive levels the averaging interval is empty, so Average Value at Risk is zero. -/
@[simp]
theorem averageValueAtRisk_of_nonpos (μ : Measure ℝ) (ht : t ≤ 0) :
    averageValueAtRisk μ t = 0 := by
  simp [averageValueAtRisk_def, Ioo_eq_empty ht.not_gt]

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
@[simp]
theorem averageValueAtRisk_one (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    averageValueAtRisk μ 1 = -∫ x, x ∂μ := by
  rw [averageValueAtRisk_eq_neg_setIntegral_quantile μ 1, inv_one, one_mul,
    Measure.setIntegral_quantile_eq_integral]

/-- Bounds for the increments of the Rockafellar–Uryasev function
`g z = z + t⁻¹ ∫ max (-x - z) 0 dμ`: for `t > 0`, the increment `g z - g z'` lies
between `(z - z') (1 - t⁻¹ μ (-∞, -z'))` and `(z - z') (1 - t⁻¹ μ (-∞, -z])`. -/
private theorem increment_bounds [IsFiniteMeasure μ] (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ)
    (h0 : 0 < t) (z z' : ℝ) :
    (z - z') * (1 - t⁻¹ * μ.real (Iio (-z'))) ≤
        (z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) - (z' + t⁻¹ * ∫ x, max (-x - z') 0 ∂μ) ∧
      (z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) - (z' + t⁻¹ * ∫ x, max (-x - z') 0 ∂μ) ≤
        (z - z') * (1 - t⁻¹ * μ.real (Iic (-z))) := by
  have ht : 0 < t⁻¹ := inv_pos.2 h0
  have h₁ := mul_le_mul_of_nonneg_left
    (hμ.mul_measureReal_Iic_le_integral_max_neg_sub_sub z z') ht.le
  have h₂ := mul_le_mul_of_nonneg_left
    (hμ.integral_max_neg_sub_sub_le_mul_measureReal_Iio z z') ht.le
  constructor <;> nlinarith

/-- **Average Value at Risk is Value at Risk plus `t⁻¹` times the expected loss beyond it.** For a
probability law `μ` on `ℝ` whose negative part is integrable and a level `0 < t < 1`,
`AVaR_t(μ) = VaR_t(μ) + t⁻¹ ∫ max (-x - VaR_t(μ)) 0 dμ`: the Rockafellar–Uryasev function takes
the value `AVaR_t(μ)` at `z = VaR_t(μ)`. -/
theorem averageValueAtRisk_eq_valueAtRisk_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) :
    averageValueAtRisk μ t = valueAtRisk μ t + t⁻¹ * ∫ x, max (-x - valueAtRisk μ t) 0 ∂μ := by
  set Q := μ.upperQuantile t
  set φ : ℝ → ℝ := fun s ↦ max (-μ.quantile s - -Q) 0
  -- Inverse transform sampling turns the integral into an integral over levels.
  have hmap := Measure.measurePreserving_quantile μ
  have hμQ : Integrable (fun x : ℝ ↦ max (-x - -Q) 0) μ := (integrable_max_neg_sub_iff _).2 hμ
  have hint : IntegrableOn φ (Ioo 0 1) :=
    hmap.integrable_comp_of_integrable hμQ
  have htrans : ∫ x, max (-x - -Q) 0 ∂μ = ∫ s in Ioo 0 1, φ s :=
    (hmap.hasLaw.integral_comp hμQ.aestronglyMeasurable).symm
  -- Below the level `t` the integrand is `Q - q⁻(s)`, above it `0`.
  have hbelow : ∀ s ∈ Ioo 0 t, φ s = Q - μ.quantile s := fun s hs ↦ by
    have := (Measure.monotoneOn_quantile μ ⟨hs.1, hs.2.trans h1⟩ ⟨h0, h1⟩ hs.2.le).trans
      (Measure.quantile_le_upperQuantile μ h0 h1)
    simp only [φ]
    rw [max_eq_left (by linarith)]
    ring
  have habove : ∀ s ∈ Ioo t 1, φ s = 0 := fun s hs ↦
    max_eq_right (by linarith [Measure.upperQuantile_le_quantile μ h0 hs.1 hs.2])
  have hsplit : ∫ s in Ioo 0 1, φ s = (∫ s in Ioc 0 t, φ s) + ∫ s in Ioo t 1, φ s := by
    rw [← Ioc_union_Ioo_eq_Ioo h0.le h1]
    exact setIntegral_union (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self)
      measurableSet_Ioo (hint.mono_set (Ioc_subset_Ioo_right h1))
      (hint.mono_set (Ioo_subset_Ioo_left h0.le))
  have hupper : ∫ s in Ioo t 1, φ s = 0 := setIntegral_eq_zero_of_forall_eq_zero habove
  have hlower : ∫ s in Ioc 0 t, φ s = t * Q - ∫ s in Ioo 0 t, μ.quantile s := by
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hbelow,
      integral_sub (integrableOn_const (by simp)) (Measure.integrableOn_quantile_Ioo_zero μ hμ h1)]
    simp [Real.volume_real_Ioo_of_le h0.le]
  rw [averageValueAtRisk_eq_neg_setIntegral_quantile μ t, valueAtRisk_def, htrans, hsplit,
    hupper, add_zero, hlower]
  field_simp
  ring

/-- The points of `[VaR_t(μ), -q⁻(t)]` minimize the Rockafellar–Uryasev function: there
`μ (-∞, -z₀) ≤ t ≤ μ (-∞, -z₀]`. -/
private theorem le_of_mem_Icc [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ)
    (h0 : 0 < t) (h1 : t < 1) {z₀ : ℝ} (hz₀ : z₀ ∈ Icc (valueAtRisk μ t) (-μ.quantile t)) (z : ℝ) :
    z₀ + t⁻¹ * ∫ x, max (-x - z₀) 0 ∂μ ≤ z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ := by
  have hQ := (valueAtRisk_le_iff μ h0 h1).1 hz₀.1
  have hq : t ≤ μ.real (Iic (-z₀)) := by
    rw [← cdf_eq_real, ← Measure.quantile_le_iff μ h0 h1]
    linarith [hz₀.2]
  rcases le_total z₀ z with hz | hz
  · have := (increment_bounds hμ h0 z z₀).1
    have : t⁻¹ * μ.real (Iio (-z₀)) ≤ 1 := by
      rw [inv_mul_le_iff₀ h0]
      linarith
    nlinarith
  · have := (increment_bounds hμ h0 z₀ z).2
    have : 1 ≤ t⁻¹ * μ.real (Iic (-z₀)) := by
      rw [le_inv_mul_iff₀ h0]
      linarith
    nlinarith

/-- Value at Risk belongs to the interval of minimizers. -/
private theorem valueAtRisk_mem_Icc (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    valueAtRisk μ t ∈ Icc (valueAtRisk μ t) (-μ.quantile t) := by
  rw [valueAtRisk_def]
  exact ⟨le_rfl, neg_le_neg (Measure.quantile_le_upperQuantile μ h0 h1)⟩

/-- The points outside `[VaR_t(μ), -q⁻(t)]` do not minimize the Rockafellar–Uryasev function: its
value there exceeds its value at `VaR_t(μ)`. -/
private theorem lt_of_notMem_Icc [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) {z : ℝ}
    (hz : z ∉ Icc (valueAtRisk μ t) (-μ.quantile t)) :
    valueAtRisk μ t + t⁻¹ * ∫ x, max (-x - valueAtRisk μ t) 0 ∂μ <
      z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ := by
  have hle : ∀ y, μ.real (Iio y) ≤ μ.real (Iic y) := fun y ↦ measureReal_mono Iio_subset_Iic_self
  have hV := valueAtRisk_mem_Icc μ h0 h1
  rcases not_and_or.1 hz with hz | hz <;> push Not at hz
  · -- Left of `VaR_t`: the function decreases on `[z, z₁]` with `z₁` halfway to `VaR_t`.
    set z₁ := (z + valueAtRisk μ t) / 2 with hz₁
    have hlt : t < μ.real (Iio (-z₁)) :=
      (lt_valueAtRisk_iff μ h0 h1).1 (by rw [hz₁]; linarith)
    have := (increment_bounds hμ h0 z₁ z).2
    have : 1 < t⁻¹ * μ.real (Iic (-z₁)) := by
      rw [lt_inv_mul_iff₀ h0]
      linarith [hle (-z₁)]
    have hzz : 0 < z₁ - z := by rw [hz₁]; linarith
    linarith [le_of_mem_Icc hμ h0 h1 hV z₁, mul_neg_of_pos_of_neg hzz (by linarith : 1 - t⁻¹ *
      μ.real (Iic (-z₁)) < 0)]
  · -- Right of `-q⁻(t)`: the function increases on `[z₁, z]` with `z₁` halfway to `-q⁻(t)`.
    set z₁ := (z + -μ.quantile t) / 2 with hz₁
    have hlt : μ.real (Iic (-z₁)) < t := by
      rw [← cdf_eq_real, ← not_le, ← Measure.quantile_le_iff μ h0 h1, hz₁]
      exact not_le.2 (by linarith)
    have := (increment_bounds hμ h0 z z₁).1
    have : t⁻¹ * μ.real (Iio (-z₁)) < 1 := by
      rw [inv_mul_lt_iff₀ h0]
      linarith [hle (-z₁)]
    have hzz : 0 < z - z₁ := by rw [hz₁]; linarith
    linarith [le_of_mem_Icc hμ h0 h1 hV z₁,
      mul_pos hzz (by linarith : 0 < 1 - t⁻¹ * μ.real (Iio (-z₁)))]

/-- **The Rockafellar–Uryasev formula.** For a probability law `μ` on `ℝ` whose negative part is
integrable and a level `0 < t < 1`, Average Value at Risk is the least value of
`z ↦ z + t⁻¹ ∫ max (-x - z) 0 dμ`, and the points where this least value is attained are exactly
those of the interval from `VaR_t(μ)` to minus the lower quantile `-q⁻(t)`. -/
theorem isLeast_averageValueAtRisk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    IsLeast (range fun z : ℝ ↦ z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) (averageValueAtRisk μ t) ∧
      {z : ℝ | z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ = averageValueAtRisk μ t} =
        Icc (valueAtRisk μ t) (-μ.quantile t) := by
  have hV := valueAtRisk_mem_Icc μ h0 h1
  rw [averageValueAtRisk_eq_valueAtRisk_add μ hμ h0 h1]
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact le_of_mem_Icc hμ h0 h1 hV z
  · ext z
    refine ⟨fun hz ↦ by_contra fun h ↦ (lt_of_notMem_Icc hμ h0 h1 h).ne' hz, fun hz ↦ ?_⟩
    exact le_antisymm (le_of_mem_Icc hμ h0 h1 hz _) (le_of_mem_Icc hμ h0 h1 hV z)

/-- **Value at Risk is at most Average Value at Risk.** For a probability law with integrable
negative part and a level `0 < t < 1`, `VaR_t(μ) ≤ AVaR_t(μ)`. For the zero measure both sides are
the junk value `0`. -/
theorem valueAtRisk_le_averageValueAtRisk (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) :
    valueAtRisk μ t ≤ averageValueAtRisk μ t := by
  have hmono := setIntegral_mono_on (integrableOn_const (C := valueAtRisk μ t) (by simp))
    (integrableOn_valueAtRisk_Ioo_zero μ hμ h1) measurableSet_Ioo
    fun s hs ↦ antitoneOn_valueAtRisk μ ⟨hs.1, hs.2.trans h1⟩ ⟨h0, h1⟩ hs.2.le
  rw [setIntegral_const, Real.volume_real_Ioo_of_le h0.le, sub_zero, smul_eq_mul] at hmono
  rwa [averageValueAtRisk_def, le_inv_mul_iff₀ h0]

/-! ### Average Value at Risk is coherent -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- The law of an almost everywhere measurable position with integrable negative part has
integrable negative part. -/
private theorem integrable_max_neg_map (hX : AEMeasurable X P)
    (hXi : Integrable (fun ω ↦ max (-X ω) 0) P) :
    Integrable (fun x : ℝ ↦ max (-x) 0) (P.map X) :=
  (integrable_map_measure (by fun_prop) hX).2 hXi

/-- The stop-loss function is subadditive: `(-(u + v) - (a + b))⁺ ≤ (-u - a)⁺ + (-v - b)⁺`. -/
private theorem max_neg_add_sub_le (u v a b : ℝ) :
    max (-(u + v) - (a + b)) 0 ≤ max (-u - a) 0 + max (-v - b) 0 := by
  have h := max_add_add_le_max_add_max (a := -u - a) (b := -v - b) (c := (0 : ℝ)) (d := 0)
  rwa [add_zero, show -u - a + (-v - b) = -(u + v) - (a + b) by ring] at h

/-- Average Value at Risk is antitone for almost sure order: if `X ≤ Y` almost surely and the
negative part of `X` is integrable, then `AVaR_t(Y) ≤ AVaR_t(X)` at every level `t < 1` (at levels
`t ≤ 0` both sides are `0`). The negative part of `Y` is then integrable as well, since it is at
most that of `X`. -/
theorem averageValueAtRisk_map_le_of_ae_le [IsZeroOrProbabilityMeasure P] (h1 : t < 1)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXi : Integrable (fun ω ↦ max (-X ω) 0) P)
    (h : X ≤ᵐ[P] Y) :
    averageValueAtRisk (P.map Y) t ≤ averageValueAtRisk (P.map X) t := by
  rcases le_or_gt t 0 with h0 | h0
  · simp [h0]
  have hYi : Integrable (fun ω ↦ max (-Y ω) 0) P :=
    hXi.mono' (by fun_prop) (h.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max_right 0 (neg_le_neg hω))
  rw [averageValueAtRisk_def, averageValueAtRisk_def]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ?_ measurableSet_Ioo
    fun s hs ↦ valueAtRisk_map_le_of_ae_le hs.1 hX hY h) (inv_nonneg.2 h0.le)
  · exact integrableOn_valueAtRisk_Ioo_zero _ (integrable_max_neg_map hY hYi) h1
  · exact integrableOn_valueAtRisk_Ioo_zero _ (integrable_max_neg_map hX hXi) h1

/-- Average Value at Risk is cash invariant: `AVaR_t(X + m) = AVaR_t(X) - m` at every level
`0 < t < 1`, for an almost everywhere measurable position whose negative part is integrable. -/
theorem averageValueAtRisk_map_add_const [IsProbabilityMeasure P] (h0 : 0 < t) (h1 : t < 1)
    (hX : AEMeasurable X P) (hXi : Integrable (fun ω ↦ max (-X ω) 0) P) (m : ℝ) :
    averageValueAtRisk (P.map (X + Function.const Ω m)) t =
      averageValueAtRisk (P.map X) t - m := by
  have hint := integrableOn_valueAtRisk_Ioo_zero _ (integrable_max_neg_map hX hXi) h1
  rw [averageValueAtRisk_def, averageValueAtRisk_def,
    setIntegral_congr_fun measurableSet_Ioo
      fun s hs ↦ valueAtRisk_map_add_const hs.1 (hs.2.trans h1) hX m,
    integral_sub hint (integrableOn_const (by simp)), setIntegral_const,
    Real.volume_real_Ioo_of_le h0.le, smul_eq_mul]
  field_simp
  ring

/-- Average Value at Risk is positively homogeneous: `AVaR_t(c X) = c AVaR_t(X)` for `c ≥ 0` at
every level `t`, for an almost everywhere measurable position. -/
theorem averageValueAtRisk_map_smul [IsProbabilityMeasure P] (hX : AEMeasurable X P) {c : ℝ}
    (hc : 0 ≤ c) :
    averageValueAtRisk (P.map (c • X)) t = c * averageValueAtRisk (P.map X) t := by
  rw [averageValueAtRisk_def, averageValueAtRisk_def,
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ valueAtRisk_map_smul hs.1 hX hc,
    integral_const_mul]
  ring

/-- Average Value at Risk is subadditive: `AVaR_t(X + Y) ≤ AVaR_t(X) + AVaR_t(Y)` at every level
`t < 1`, for almost everywhere measurable positions whose negative parts are integrable (at levels
`t ≤ 0` all three terms are `0`). -/
theorem averageValueAtRisk_map_add_le [IsProbabilityMeasure P] (h1 : t < 1)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXi : Integrable (fun ω ↦ max (-X ω) 0) P)
    (hYi : Integrable (fun ω ↦ max (-Y ω) 0) P) :
    averageValueAtRisk (P.map (X + Y)) t ≤
      averageValueAtRisk (P.map X) t + averageValueAtRisk (P.map Y) t := by
  rcases le_or_gt t 0 with h0 | h0
  · simp [h0]
  have hXY : AEMeasurable (X + Y) P := hX.add hY
  have hXYi : Integrable (fun ω ↦ max (-(X + Y) ω) 0) P :=
    (hXi.add hYi).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _), Pi.add_apply, Pi.add_apply]
      simpa using max_neg_add_sub_le (X ω) (Y ω) 0 0)
  -- The objectives of the laws as integrals over `Ω`, and their integrability.
  have hmap {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (z : ℝ) :
      ∫ x, max (-x - z) 0 ∂(P.map Z) = ∫ ω, max (-Z ω - z) 0 ∂P :=
    integral_map hZ (by fun_prop)
  have hint {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (hZi : Integrable (fun ω ↦ max (-Z ω) 0) P)
      (z : ℝ) : Integrable (fun ω ↦ max (-Z ω - z) 0) P :=
    (integrable_map_measure (by fun_prop) hZ).1
      ((integrable_max_neg_sub_iff z).2 (integrable_max_neg_map hZ hZi))
  set a := valueAtRisk (P.map X) t
  set b := valueAtRisk (P.map Y) t
  -- The objective for `X + Y` at `a + b` is at most the sum of the objectives at `a` and `b`.
  have hle : averageValueAtRisk (P.map (X + Y)) t ≤
      a + b + t⁻¹ * ∫ ω, max (-(X + Y) ω - (a + b)) 0 ∂P := by
    rw [← hmap hXY]
    exact (isLeast_averageValueAtRisk (P.map (X + Y)) (integrable_max_neg_map hXY hXYi) h0
      h1).1.2 ⟨a + b, rfl⟩
  have hsum : ∫ ω, max (-(X + Y) ω - (a + b)) 0 ∂P ≤
      ∫ ω, max (-X ω - a) 0 ∂P + ∫ ω, max (-Y ω - b) 0 ∂P := by
    rw [← integral_add (hint hX hXi a) (hint hY hYi b)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ le_max_right _ _)
      ((hint hX hXi a).add (hint hY hYi b)) (ae_of_all _ fun ω ↦ ?_)
    exact max_neg_add_sub_le (X ω) (Y ω) a b
  rw [averageValueAtRisk_eq_valueAtRisk_add _ (integrable_max_neg_map hX hXi) h0 h1,
    averageValueAtRisk_eq_valueAtRisk_add _ (integrable_max_neg_map hY hYi) h0 h1, hmap hX,
    hmap hY]
  have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 h0.le)
  linarith

/-- **Average Value at Risk is coherent.** On any probability space and at every level
`0 < t < 1`, Average Value at Risk of the law of an almost everywhere measurable position with
integrable negative part is antitone for almost sure order, cash invariant, positively
homogeneous and subadditive. For monotonicity only the negative part of the smaller position needs
to be integrable. -/
theorem averageValueAtRisk_coherent (P : Measure Ω) [IsProbabilityMeasure P] (h0 : 0 < t)
    (h1 : t < 1) :
    (∀ X Y : Ω → ℝ, AEMeasurable X P → AEMeasurable Y P →
        Integrable (fun ω ↦ max (-X ω) 0) P → X ≤ᵐ[P] Y →
        averageValueAtRisk (P.map Y) t ≤ averageValueAtRisk (P.map X) t) ∧
      (∀ X : Ω → ℝ, AEMeasurable X P → Integrable (fun ω ↦ max (-X ω) 0) P → ∀ m : ℝ,
        averageValueAtRisk (P.map (X + Function.const Ω m)) t =
          averageValueAtRisk (P.map X) t - m) ∧
      (∀ X : Ω → ℝ, AEMeasurable X P → ∀ c : ℝ, 0 ≤ c →
        averageValueAtRisk (P.map (c • X)) t = c * averageValueAtRisk (P.map X) t) ∧
      (∀ X Y : Ω → ℝ, AEMeasurable X P → AEMeasurable Y P →
        Integrable (fun ω ↦ max (-X ω) 0) P → Integrable (fun ω ↦ max (-Y ω) 0) P →
        averageValueAtRisk (P.map (X + Y)) t ≤
          averageValueAtRisk (P.map X) t + averageValueAtRisk (P.map Y) t) :=
  ⟨fun _ _ hX hY hXi h ↦ averageValueAtRisk_map_le_of_ae_le h1 hX hY hXi h,
    fun _ hX hXi m ↦ averageValueAtRisk_map_add_const h0 h1 hX hXi m,
    fun _ hX _ hc ↦ averageValueAtRisk_map_smul hX hc,
    fun _ _ hX hY hXi hYi ↦ averageValueAtRisk_map_add_le h1 hX hY hXi hYi⟩

end TauCeti.Finance
