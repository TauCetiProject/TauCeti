/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.PointProcess.PoissonDirichlet.Intensity
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# The Lévy measure of a scalar stable law

For `0 < α < 2` and `|β| ≤ 1`, the stable Lévy measure has density proportional to
`|x| ^ (-1 - α)`, with respective weights `1 + β` and `1 - β` on the positive and
negative half-lines. It has no atom at zero. Parameters outside this non-Gaussian range
give the zero measure. At skewness `1` it is a multiple of the Poisson–Dirichlet intensity
`TauCeti.Probability.zetaIntensity α`.

Restricting to either tail gives a multiple of a Pareto law or its reflection, and at full
skewness `|β| = 1` the measure lives on a single half-line. In particular,
removing a positive neighbourhood of zero leaves positive finite mass, and conditioning on
that set gives a probability jump law for compound Poisson approximations. The absolute jump
size under this conditioned law is Pareto, independently of skewness.

Integrability against the Lévy measure is Lebesgue integrability after multiplying by the
density, and integrals against it split into power-weighted integrals over the two half-lines.

Dilation by `s > 0` multiplies the measure by `s ^ α`. For `0 < α < 2`, the dilations of the
measures `stableLevyMeasure α β` with `|β| ≤ 1` are exactly the nonzero measures with a power-law
density `c₁ x ^ (-α - 1)` on `(0, ∞)` and `c₂ |x| ^ (-α - 1)` on `(-∞, 0)`
(`TauCeti.Probability.powerLevyDensity`), by
`TauCeti.Probability.map_const_mul_stableLevyMeasure_eq_withDensity` and
`TauCeti.Probability.exists_withDensity_powerLevyDensity_eq_map`.

## References

* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer,
  2020, chapter 1.

The tail normalization reuses Mathlib's `paretoMeasure` and its probability theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {α β ε : ℝ}

/-- The real density of the stable Lévy measure, with value zero at zero and outside
`0 < α < 2`, `|β| ≤ 1`. This is a Lévy density, rather than a probability density. -/
def stableLevyDensity (α β x : ℝ) : ℝ :=
  if 0 < α ∧ α < 2 ∧ |β| ≤ 1 ∧ x ≠ 0 then
    Gamma (1 + α) * sin (π * α / 2) / π *
      (if 0 < x then 1 + β else 1 - β) * |x| ^ (-(α + 1))
  else 0

/-- The stable Lévy measure. Its restrictions away from zero supply finite jump measures. -/
def stableLevyMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (stableLevyDensity α β x)

/-- The stable Lévy measure is Lebesgue measure weighted by its real density. -/
theorem stableLevyMeasure_def (α β : ℝ) :
    stableLevyMeasure α β =
      volume.withDensity (fun x ↦ ENNReal.ofReal (stableLevyDensity α β x)) := (rfl)

@[simp]
theorem stableLevyDensity_zero (α β : ℝ) : stableLevyDensity α β 0 = 0 := by
  simp [stableLevyDensity]

/-- In the non-Gaussian range, the Lévy density has the prescribed power-law expression off zero. -/
theorem stableLevyDensity_of_ne_zero (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1)
    {x : ℝ} (hx : x ≠ 0) :
    stableLevyDensity α β x = Gamma (1 + α) * sin (π * α / 2) / π *
      (if 0 < x then 1 + β else 1 - β) * |x| ^ (-(α + 1)) := by
  have h : 0 < α ∧ α < 2 ∧ |β| ≤ 1 ∧ x ≠ 0 := ⟨hα.1, hα.2, hβ, hx⟩
  simp [stableLevyDensity, h]

/-- Parameters outside the non-Gaussian range give the zero Lévy density. -/
@[simp]
theorem stableLevyDensity_eq_zero_of_not (h : ¬ (0 < α ∧ α < 2 ∧ |β| ≤ 1)) (x : ℝ) :
    stableLevyDensity α β x = 0 := by
  have hx : ¬ (0 < α ∧ α < 2 ∧ |β| ≤ 1 ∧ x ≠ 0) :=
    fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩
  simp [stableLevyDensity, hx]

/-- Parameters outside the non-Gaussian range give the zero Lévy measure. -/
@[simp]
theorem stableLevyMeasure_eq_zero_of_not (h : ¬ (0 < α ∧ α < 2 ∧ |β| ≤ 1)) :
    stableLevyMeasure α β = 0 := by
  simp [stableLevyMeasure_def, stableLevyDensity_eq_zero_of_not h]

/-- The normalizing coefficient of a non-Gaussian stable Lévy density is positive. -/
theorem stableLevyDensity_coefficient_pos (hα : α ∈ Ioo 0 2) :
    0 < Gamma (1 + α) * sin (π * α / 2) / π := by
  apply div_pos (mul_pos (Gamma_pos_of_pos (by linarith [hα.1])) ?_) pi_pos
  apply sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos pi_pos hα.1) (by norm_num)
  · nlinarith [pi_pos, hα.2]

/-- The real Lévy density is nonnegative for all parameters. -/
theorem stableLevyDensity_nonneg (α β x : ℝ) : 0 ≤ stableLevyDensity α β x := by
  by_cases h : 0 < α ∧ α < 2 ∧ |β| ≤ 1 ∧ x ≠ 0
  · rw [stableLevyDensity_of_ne_zero ⟨h.1, h.2.1⟩ h.2.2.1 h.2.2.2]
    have hb := abs_le.mp h.2.2.1
    exact mul_nonneg
      (mul_nonneg (stableLevyDensity_coefficient_pos ⟨h.1, h.2.1⟩).le
        (by split_ifs <;> linarith)) (rpow_nonneg (abs_nonneg _) _)
  · simp only [stableLevyDensity, ite_eq_right h, le_refl]

/-- The Lévy density is jointly measurable in both shapes and the jump size. -/
@[fun_prop]
theorem measurable_stableLevyDensity :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ stableLevyDensity p.1.1 p.1.2 p.2 := by
  unfold stableLevyDensity
  have hsign : Measurable fun p : (ℝ × ℝ) × ℝ ↦
      if 0 < p.2 then 1 + p.1.2 else 1 - p.1.2 :=
    Measurable.ite (by measurability) (by fun_prop) (by fun_prop)
  have hcoeff : Measurable fun p : (ℝ × ℝ) × ℝ ↦
      Gamma (1 + p.1.1) * sin (π * p.1.1 / 2) / π := by fun_prop
  exact Measurable.ite (by measurability)
    ((hcoeff.mul hsign).mul (by fun_prop)) measurable_const

/-- For fixed shapes, the Lévy density is measurable in the jump size. -/
@[fun_prop]
theorem measurable_stableLevyDensity_apply (α β : ℝ) : Measurable (stableLevyDensity α β) :=
  measurable_stableLevyDensity.comp
    (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ ↦ ((α, β), x)))

/-- The full totalized Lévy measure family is Giry measurable. -/
@[fun_prop]
theorem measurable_stableLevyMeasure :
    Measurable fun p : ℝ × ℝ ↦ stableLevyMeasure p.1 p.2 := by
  simp only [stableLevyMeasure_def]
  exact measurable_withDensity measurable_stableLevyDensity.ennreal_ofReal

/-- The stable Lévy measure has no atoms. -/
instance (α β : ℝ) : NullSingletonClass (stableLevyMeasure α β) := by
  rw [stableLevyMeasure_def]
  infer_instance

/-- The stable Lévy measure is sigma-finite for all parameters. -/
instance (α β : ℝ) : SigmaFinite (stableLevyMeasure α β) := by
  rw [stableLevyMeasure_def]
  infer_instance

/-- Reflection changes the sign of the skewness parameter in the Lévy density. -/
@[simp]
theorem stableLevyDensity_neg (α β x : ℝ) :
    stableLevyDensity α β (-x) = stableLevyDensity α (-β) x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hsign : (if 0 < -x then 1 + β else 1 - β) =
        (if 0 < x then 1 + -β else 1 - -β) := by
      rcases lt_or_gt_of_ne hx with hx | hx <;> simp [hx, not_lt_of_ge hx.le, sub_eq_add_neg]
    simp only [stableLevyDensity, neg_ne_zero, abs_neg, hsign]

/-- Reflecting the stable Lévy measure negates its skewness. -/
theorem map_neg_stableLevyMeasure (α β : ℝ) :
    (stableLevyMeasure α β).map (fun x ↦ -x) = stableLevyMeasure α (-β) := by
  simp only [← Measure.neg_def, stableLevyMeasure_def, Measure.neg_withDensity,
    Measure.neg_eq_self, stableLevyDensity_neg]

/-- Above a positive cutoff, the stable Lévy measure is a finite multiple of a Pareto law.
This includes zero positive-tail mass at skewness `-1`. -/
theorem stableLevyMeasure_restrict_Ioi (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1)
    (hε : 0 < ε) :
    (stableLevyMeasure α β).restrict (Ioi ε) =
      ENNReal.ofReal (Gamma (1 + α) * sin (π * α / 2) / π * (1 + β) /
        (α * ε ^ α)) • paretoMeasure ε α := by
  have hc : 0 ≤ Gamma (1 + α) * sin (π * α / 2) / π * (1 + β) /
      (α * ε ^ α) := by
    exact div_nonneg
      (mul_nonneg (stableLevyDensity_coefficient_pos hα).le (by linarith [(abs_le.mp hβ).1]))
      (mul_nonneg hα.1.le (rpow_nonneg hε.le _))
  have hε' : α * ε ^ α ≠ 0 := mul_ne_zero hα.1.ne' (rpow_pos_of_pos hε α).ne'
  rw [stableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_congr_set Ioi_ae_eq_Ici, smul_paretoMeasure hc, div_mul_cancel₀ _ hε']
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ici).mono fun x (hx : ε ≤ x) ↦ ?_)
  have hx₀ : 0 < x := hε.trans_le hx
  simp only [stableLevyDensity_of_ne_zero hα hβ hx₀.ne', ite_eq_left hx₀, abs_of_pos hx₀]

/-- The mass above a positive cutoff, including the vanishing tail at skewness `-1`. -/
theorem stableLevyMeasure_Ioi (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) (hε : 0 < ε) :
    stableLevyMeasure α β (Ioi ε) =
      ENNReal.ofReal (Gamma (1 + α) * sin (π * α / 2) / π * (1 + β) /
        (α * ε ^ α)) := by
  have := isProbabilityMeasure_paretoMeasure hε hα.1
  simpa using congrArg (fun μ : Measure ℝ ↦ μ univ)
    (stableLevyMeasure_restrict_Ioi hα hβ hε)

/-- For `1 < α < 2`, `|β| ≤ 1` and `c > 0`, the identity is integrable against
`stableLevyMeasure α β` over `(c, ∞)`. -/
theorem integrableOn_id_stableLevyMeasure_Ioi {α β c : ℝ} (hα : α ∈ Ioo 1 2) (hβ : |β| ≤ 1)
    (hc : 0 < c) : IntegrableOn (fun r : ℝ => r) (Ioi c) (stableLevyMeasure α β) := by
  have hα0 : α ∈ Ioo 0 2 := ⟨by linarith [hα.1], hα.2⟩
  have hpar : Integrable (fun x : ℝ => x) (paretoMeasure c α) :=
    (integrable_id_paretoMeasure_iff hc (by linarith [hα.1])).2 hα.1
  rw [IntegrableOn, stableLevyMeasure_restrict_Ioi hα0 hβ hc]
  exact hpar.smul_measure ENNReal.ofReal_ne_top

/-- Below a negative cutoff, the stable Lévy measure is a finite multiple of a reflected Pareto law.
This includes zero negative-tail mass at skewness `1`. -/
theorem stableLevyMeasure_restrict_Iio (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1)
    (hε : 0 < ε) :
    (stableLevyMeasure α β).restrict (Iio (-ε)) =
      ENNReal.ofReal (Gamma (1 + α) * sin (π * α / 2) / π * (1 - β) /
        (α * ε ^ α)) • (paretoMeasure ε α).map (fun x ↦ -x) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (-ε) = Ioi ε := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_Ioi, neg_lt_neg_iff]
  have hreflect := map_neg_stableLevyMeasure α (-β)
  simp only [neg_neg] at hreflect
  rw [← hreflect, Measure.restrict_map measurable_neg measurableSet_Iio, hpre,
    stableLevyMeasure_restrict_Ioi hα (by simpa only [abs_neg] using hβ) hε,
    Measure.map_smul _ measurable_neg.aemeasurable, sub_eq_add_neg]

/-- The mass below a negative cutoff, including the vanishing tail at skewness `1`. -/
theorem stableLevyMeasure_Iio (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) (hε : 0 < ε) :
    stableLevyMeasure α β (Iio (-ε)) =
      ENNReal.ofReal (Gamma (1 + α) * sin (π * α / 2) / π * (1 - β) /
        (α * ε ^ α)) := by
  have := isProbabilityMeasure_paretoMeasure hε hα.1
  simpa [Measure.map_apply measurable_neg] using congrArg (fun μ : Measure ℝ ↦ μ univ)
    (stableLevyMeasure_restrict_Iio hα hβ hε)

/-- **Self-similarity of the stable Lévy measure.** Dilation by `s > 0` multiplies it by `s ^ α`.
This holds for all parameters, since the measure is zero outside `0 < α < 2`, `|β| ≤ 1`. -/
theorem map_const_mul_stableLevyMeasure (α β : ℝ) {s : ℝ} (hs : 0 < s) :
    (stableLevyMeasure α β).map (s * ·) = ENNReal.ofReal (s ^ α) • stableLevyMeasure α β := by
  by_cases h : 0 < α ∧ α < 2 ∧ |β| ≤ 1
  swap
  · simp [stableLevyMeasure_eq_zero_of_not h]
  have hα : α ∈ Ioo 0 2 := ⟨h.1, h.2.1⟩
  -- Dilation multiplies the mass `C / (α x ^ α)` of a tail by `s ^ α`.
  have hC (C : ℝ) {x : ℝ} (hx : 0 < x) : ENNReal.ofReal (C / (α * (x / s) ^ α)) =
      ENNReal.ofReal (s ^ α) * ENNReal.ofReal (C / (α * x ^ α)) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_rpow hx.le hs.le]
    congr 1
    field_simp
  have hIoi (x : ℝ) (hx : 0 < x) : (stableLevyMeasure α β).map (s * ·) (Ioi x) =
      ENNReal.ofReal (s ^ α) * stableLevyMeasure α β (Ioi x) := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, preimage_const_mul_Ioi₀ _ hs,
      stableLevyMeasure_Ioi hα h.2.2 (div_pos hx hs), hC _ hx, stableLevyMeasure_Ioi hα h.2.2 hx]
  have hIio (x : ℝ) (hx : 0 < x) : (stableLevyMeasure α β).map (s * ·) (Iio (-x)) =
      ENNReal.ofReal (s ^ α) * stableLevyMeasure α β (Iio (-x)) := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio, preimage_const_mul_Iio₀ _ hs, neg_div,
      stableLevyMeasure_Iio hα h.2.2 (div_pos hx hs), hC _ hx, stableLevyMeasure_Iio hα h.2.2 hx]
  refine Measure.ext_of_Iio_of_Ioi 0 ?_ (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) hIoi
  · have h0 : (s * ·) ⁻¹' {(0 : ℝ)} = {0} := by
      ext x
      simp [hs.ne']
    simp [Measure.map_apply (measurable_const_mul s) (measurableSet_singleton 0), h0]
  · rw [← neg_neg x, hIio _ (neg_pos.2 hx), stableLevyMeasure_Iio hα h.2.2 (neg_pos.2 hx)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [hIoi _ hx, stableLevyMeasure_Ioi hα h.2.2 hx]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · simpa using hIio (-x) (neg_pos.2 hx)

/-! ### Power-law densities -/

/-- The power-law Lévy density, equal to `c₁ x ^ (-α - 1)` on `(0, ∞)`, to `c₂ |x| ^ (-α - 1)` on
`(-∞, 0)` and to `0` at `0`. -/
def powerLevyDensity (α : ℝ) (c₁ c₂ : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  if 0 < x then c₁ * ENNReal.ofReal (x ^ (-α - 1))
  else if x < 0 then c₂ * ENNReal.ofReal ((-x) ^ (-α - 1)) else 0

@[simp]
theorem powerLevyDensity_zero (α : ℝ) (c₁ c₂ : ℝ≥0) : powerLevyDensity α c₁ c₂ 0 = 0 := by
  simp [powerLevyDensity]

/-- The power-law density on the positive half-line. -/
@[simp]
theorem powerLevyDensity_of_pos (α : ℝ) (c₁ c₂ : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    powerLevyDensity α c₁ c₂ x = c₁ * ENNReal.ofReal (x ^ (-α - 1)) := by
  simp [powerLevyDensity, hx]

/-- The power-law density on the negative half-line. -/
@[simp]
theorem powerLevyDensity_of_neg (α : ℝ) (c₁ c₂ : ℝ≥0) {x : ℝ} (hx : x < 0) :
    powerLevyDensity α c₁ c₂ x = c₂ * ENNReal.ofReal ((-x) ^ (-α - 1)) := by
  simp [powerLevyDensity, hx, hx.le]

/-- Reflection exchanges the two weights of a power-law density. -/
@[simp]
theorem powerLevyDensity_neg (α : ℝ) (c₁ c₂ : ℝ≥0) (x : ℝ) :
    powerLevyDensity α c₁ c₂ (-x) = powerLevyDensity α c₂ c₁ x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [powerLevyDensity_of_pos _ _ _ (neg_pos.2 hx), powerLevyDensity_of_neg _ _ _ hx]
  · simp
  · rw [powerLevyDensity_of_neg _ _ _ (neg_neg_iff_pos.2 hx), powerLevyDensity_of_pos _ _ _ hx,
      neg_neg]

/-- The power-law density with both weights `0` vanishes. -/
@[simp]
theorem powerLevyDensity_zero_zero (α : ℝ) : powerLevyDensity α 0 0 = 0 := by
  ext x
  simp [powerLevyDensity]

@[fun_prop]
theorem measurable_powerLevyDensity (α : ℝ) (c₁ c₂ : ℝ≥0) :
    Measurable (powerLevyDensity α c₁ c₂) := by
  unfold powerLevyDensity
  exact Measurable.ite measurableSet_Ioi (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

/-- **The density of a dilated stable Lévy measure.** For `s > 0`, the image of
`stableLevyMeasure α β` under `x ↦ s x` has a power-law density, with weights proportional to
`1 + β` and `1 - β`. -/
theorem map_const_mul_stableLevyMeasure_eq_withDensity (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) {s : ℝ}
    (hs : 0 < s) :
    (stableLevyMeasure α β).map (s * ·) = volume.withDensity (powerLevyDensity α
      (s ^ α * (Gamma (1 + α) * sin (π * α / 2) / π) * (1 + β)).toNNReal
      (s ^ α * (Gamma (1 + α) * sin (π * α / 2) / π) * (1 - β)).toNNReal) := by
  have hK := (stableLevyDensity_coefficient_pos hα).le
  obtain ⟨hβ₁, hβ₂⟩ := abs_le.1 hβ
  have h₁ : 0 ≤ 1 + β := by linarith
  rw [map_const_mul_stableLevyMeasure α β hs, stableLevyMeasure_def,
    ← withDensity_smul _ (by fun_prop)]
  congr 1 with x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [powerLevyDensity_of_neg _ _ _ hx, ENNReal.ofNNReal_toNNReal,
      ← ENNReal.ofReal_mul (by positivity), stableLevyDensity_of_ne_zero hα hβ hx.ne,
      ite_eq_right hx.not_gt, abs_of_neg hx, neg_add']
    congr 1
    ring
  · simp
  · rw [powerLevyDensity_of_pos _ _ _ hx, ENNReal.ofNNReal_toNNReal,
      ← ENNReal.ofReal_mul (by positivity), stableLevyDensity_of_ne_zero hα hβ hx.ne',
      ite_eq_left hx, abs_of_pos hx, neg_add']
    congr 1
    ring

/-- A one-sided power-law density gives a multiple of `zetaIntensity α`. -/
theorem withDensity_powerLevyDensity_zero_right (hα : 0 < α) (c : ℝ≥0) :
    volume.withDensity (powerLevyDensity α c 0) = ENNReal.ofReal (c / α) • zetaIntensity α := by
  rw [zetaIntensity_def, ← withDensity_indicator measurableSet_Ioi,
    ← withDensity_smul _ (Measurable.indicator (by fun_prop) measurableSet_Ioi)]
  congr 1 with x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [powerLevyDensity_of_neg _ _ _ hx, hx.not_gt]
  · simp
  · rw [powerLevyDensity_of_pos _ _ _ hx, Pi.smul_apply, indicator_of_mem (mem_Ioi.2 hx),
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ hα.ne',
      ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, show -α - 1 = -1 - α by ring]

/-- The Lévy measure of a stable law with skewness `1` is a multiple of `zetaIntensity α`. -/
theorem stableLevyMeasure_one_eq_smul_zetaIntensity (hα₂ : α ≤ 2) :
    stableLevyMeasure α 1 =
      ENNReal.ofReal (2 * Gamma (1 + α) * sin (π * α / 2) / (π * α)) •
        zetaIntensity α := by
  rcases le_or_gt α 0 with hα₀ | hα₀
  · rw [zetaIntensity_of_nonpos hα₀, smul_zero, stableLevyMeasure_eq_zero_of_not (by grind)]
  rcases hα₂.eq_or_lt with rfl | hα₂
  · rw [stableLevyMeasure_eq_zero_of_not (by grind)]
    simp
  have hα : α ∈ Ioo 0 2 := ⟨hα₀, hα₂⟩
  have h := map_const_mul_stableLevyMeasure_eq_withDensity hα (β := 1) (by simp) one_pos
  simp only [one_mul, Measure.map_id', one_rpow, sub_self, mul_zero, toNNReal_zero] at h
  rw [h, withDensity_powerLevyDensity_zero_right hα₀,
    coe_toNNReal _ (mul_nonneg (stableLevyDensity_coefficient_pos hα).le (by norm_num))]
  congr 2
  field

/-- Two weights `c₁, c₂ ≥ 0`, not both `0`, have the form `s ^ α K (1 + β)` and `s ^ α K (1 - β)`
for some skewness `|β| ≤ 1` and scale `s > 0`, when `K > 0` and `α ≠ 0`. -/
theorem exists_rpow_mul_one_add_eq_and_one_sub_eq {K c₁ c₂ : ℝ} (hα : α ≠ 0) (hK : 0 < K)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hc : 0 < c₁ + c₂) :
    ∃ β, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧
      (s : ℝ) ^ α * K * (1 + β) = c₁ ∧ (s : ℝ) ^ α * K * (1 - β) = c₂ := by
  have hβ : |(c₁ - c₂) / (c₁ + c₂)| ≤ 1 := by
    rw [abs_div, abs_of_pos hc, div_le_one hc, abs_le]
    constructor <;> linarith
  -- The scale solves `2 K s ^ α = c₁ + c₂`.
  have hS : 0 < (c₁ + c₂) / (2 * K) := by positivity
  refine ⟨_, hβ, (((c₁ + c₂) / (2 * K)) ^ α⁻¹).toNNReal, toNNReal_pos.2 (by positivity), ?_⟩
  rw [coe_toNNReal _ (by positivity), rpow_inv_rpow hS.le hα]
  constructor <;> field_simp <;> ring

/-- **Power-law Lévy measures are dilated stable Lévy measures.** For `0 < α < 2` and weights that
are not both `0`, the measure with density `powerLevyDensity α c₁ c₂` is the image of
`stableLevyMeasure α β` under `x ↦ s x` for some `|β| ≤ 1` and `s > 0`. -/
theorem exists_withDensity_powerLevyDensity_eq_map (hα : α ∈ Ioo 0 2) {c₁ c₂ : ℝ≥0}
    (hc : 0 < c₁ + c₂) :
    ∃ β, |β| ≤ 1 ∧ ∃ s : ℝ≥0, 0 < s ∧
      volume.withDensity (powerLevyDensity α c₁ c₂) =
        (stableLevyMeasure α β).map ((s : ℝ) * ·) := by
  obtain ⟨β, hβ, s, hs, h₁, h₂⟩ := exists_rpow_mul_one_add_eq_and_one_sub_eq hα.1.ne'
    (stableLevyDensity_coefficient_pos hα) c₁.coe_nonneg c₂.coe_nonneg (by exact_mod_cast hc)
  refine ⟨β, hβ, s, hs, ?_⟩
  rw [map_const_mul_stableLevyMeasure_eq_withDensity hα hβ (NNReal.coe_pos.2 hs), h₁, h₂,
    toNNReal_coe, toNNReal_coe]

/-! ### Skewness, cutoffs and integrals -/

/-- At full skewness the stable Lévy measure lives on one half-line: if `β * t ≤ 0`, then
`t * x ≤ 0` for almost every jump `x`. -/
theorem ae_mul_nonpos_stableLevyMeasure {t : ℝ} (hβ : |β| = 1) (ht : β * t ≤ 0) :
    ∀ᵐ x ∂stableLevyMeasure α β, t * x ≤ 0 := by
  -- The density vanishes wherever `0 < t * x`, since there the skewness weight is zero.
  have hzero (x : ℝ) (hx : 0 < t * x) : stableLevyDensity α β x = 0 := by
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    by_cases hα : α ∈ Ioo 0 2
    · rw [stableLevyDensity_of_ne_zero hα hβ.le hx0]
      rcases (abs_eq zero_le_one).mp hβ with rfl | rfl
      · have hx0 : ¬ 0 < x := fun h ↦ by nlinarith
        simp [hx0]
      · have hx0 : 0 < x := by nlinarith
        simp [hx0]
    · exact stableLevyDensity_eq_zero_of_not (fun h ↦ hα ⟨h.1, h.2.1⟩) x
  rw [stableLevyMeasure_def,
    ae_withDensity_iff (measurable_stableLevyDensity_apply α β).ennreal_ofReal]
  refine ae_of_all _ fun x hx ↦ not_lt.mp fun h ↦ hx ?_
  rw [hzero x h, ENNReal.ofReal_zero]

/-- Removing a positive neighbourhood of zero leaves finite mass independent of skewness. -/
theorem stableLevyMeasure_abs_gt (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) (hε : 0 < ε) :
    stableLevyMeasure α β {x | ε < |x|} =
      ENNReal.ofReal (2 * Gamma (1 + α) * sin (π * α / 2) / (π * α * ε ^ α)) := by
  have hd : Disjoint (Iio (-ε)) (Ioi ε) := Iio_disjoint_Ioi_of_le (neg_le_self hε.le)
  have hc := (stableLevyDensity_coefficient_pos hα).le
  have hden : 0 ≤ α * ε ^ α := mul_nonneg hα.1.le (rpow_nonneg hε.le _)
  rw [setOf_lt_abs, measure_union hd measurableSet_Ioi,
    stableLevyMeasure_Iio hα hβ hε, stableLevyMeasure_Ioi hα hβ hε,
    ← ENNReal.ofReal_add (div_nonneg (mul_nonneg hc (by linarith [(abs_le.mp hβ).2])) hden)
      (div_nonneg (mul_nonneg hc (by linarith [(abs_le.mp hβ).1])) hden)]
  congr 1
  ring

/-- The cutoff Lévy measure has positive mass, even at either full-skewness boundary. -/
theorem stableLevyMeasure_abs_gt_pos (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) :
    0 < stableLevyMeasure α β {x | ε < |x|} := by
  have hδ : 0 < max ε 1 := lt_max_of_lt_right one_pos
  refine lt_of_lt_of_le ?_ (measure_mono (s := {x | max ε 1 < |x|}) fun x hx ↦
    lt_of_le_of_lt (le_max_left ε 1) hx)
  rw [stableLevyMeasure_abs_gt hα hβ hδ]
  apply ENNReal.ofReal_pos.mpr
  have hcoeff := stableLevyDensity_coefficient_pos hα
  have hden : 0 < α * max ε 1 ^ α := mul_pos hα.1 (rpow_pos_of_pos hδ _)
  have heq : 2 * Gamma (1 + α) * sin (π * α / 2) / (π * α * max ε 1 ^ α) =
      2 * (Gamma (1 + α) * sin (π * α / 2) / π) / (α * max ε 1 ^ α) := by ring
  rw [heq]
  positivity

/-- A nonempty stable jump band has positive Lévy mass. -/
theorem stableLevyMeasure_smallJumpBand_pos {α β ε r : ℝ} (hα : α ∈ Ioo 0 2)
    (hβ : |β| ≤ 1) (hε : 0 < ε) (hεr : ε < r) :
    0 < stableLevyMeasure α β {x : ℝ | ε < |x| ∧ |x| ≤ r} := by
  let ν := stableLevyMeasure α β
  let large : Set ℝ := {x | r < |x|}
  let retained : Set ℝ := {x | ε < |x|}
  let band : Set ℝ := {x | ε < |x| ∧ |x| ≤ r}
  have hsplit : retained = band ∪ large := by
    ext x
    simp only [mem_union, mem_ofPred_eq, retained, band, large]
    grind
  have hdisj : Disjoint band large := by
    rw [Set.disjoint_left]
    exact fun _ hx hy ↦ hx.2.not_gt hy
  have hlarge : MeasurableSet large := by measurability
  have hmass : ν large < ν retained := by
    rw [stableLevyMeasure_abs_gt hα hβ (hε.trans hεr),
      stableLevyMeasure_abs_gt hα hβ hε]
    have hc : 0 < 2 * Gamma (1 + α) * sin (π * α / 2) / (π * α) := by
      have hcoef := stableLevyDensity_coefficient_pos hα
      have heq : 2 * Gamma (1 + α) * sin (π * α / 2) / (π * α) =
          2 * (Gamma (1 + α) * sin (π * α / 2) / π) / α := by ring
      rw [heq]
      exact div_pos (mul_pos zero_lt_two hcoef) hα.1
    have hp : ε ^ α < r ^ α := Real.rpow_lt_rpow hε.le hεr hα.1
    have he : 0 < ε ^ α := rpow_pos_of_pos hε _
    have hr : 0 < r ^ α := rpow_pos_of_pos (hε.trans hεr) _
    have hrhs : 0 < 2 * Gamma (1 + α) * sin (π * α / 2) / (π * α * ε ^ α) := by
      have heq : 2 * Gamma (1 + α) * sin (π * α / 2) / (π * α * ε ^ α) =
          (2 * Gamma (1 + α) * sin (π * α / 2) / (π * α)) / ε ^ α := by ring
      rw [heq]
      exact div_pos hc he
    rw [ENNReal.ofReal_lt_ofReal_iff hrhs]
    calc
        2 * Gamma (1 + α) * sin (π * α / 2) / (π * α * r ^ α) =
            (2 * Gamma (1 + α) * sin (π * α / 2) / (π * α)) / r ^ α := by ring
        _ < (2 * Gamma (1 + α) * sin (π * α / 2) / (π * α)) / ε ^ α :=
          (div_lt_div_iff₀ hr he).2 (mul_lt_mul_of_pos_left hp hc)
        _ = 2 * Gamma (1 + α) * sin (π * α / 2) / (π * α * ε ^ α) := by ring
  rw [hsplit, measure_union hdisj hlarge] at hmass
  exact pos_iff_ne_zero.mpr fun hzero ↦ by
    rw [hzero, zero_add] at hmass
    exact hmass.false

/-- The cutoff Lévy measure has finite mass for all parameters. -/
theorem stableLevyMeasure_abs_gt_ne_top (hε : 0 < ε) :
    stableLevyMeasure α β {x | ε < |x|} ≠ ∞ := by
  by_cases h : 0 < α ∧ α < 2 ∧ |β| ≤ 1
  · rw [stableLevyMeasure_abs_gt ⟨h.1, h.2.1⟩ h.2.2 hε]
    exact ENNReal.ofReal_ne_top
  · simp [stableLevyMeasure_eq_zero_of_not h]

/-- Restricting the stable Lévy measure away from zero gives a finite measure for all parameters. -/
theorem isFiniteMeasure_stableLevyMeasure_restrict_abs_gt (hε : 0 < ε) :
    IsFiniteMeasure ((stableLevyMeasure α β).restrict {x | ε < |x|}) :=
  isFiniteMeasure_restrict.mpr (stableLevyMeasure_abs_gt_ne_top hε)

/-- Normalizing jumps larger than a positive cutoff gives a probability jump law. -/
theorem isProbabilityMeasure_cond_stableLevyMeasure (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1)
    (hε : 0 < ε) :
    IsProbabilityMeasure (cond (stableLevyMeasure α β) {x | ε < |x|}) := by
  exact cond_isProbabilityMeasure_of_finite (stableLevyMeasure_abs_gt_pos hα hβ).ne'
    (stableLevyMeasure_abs_gt_ne_top hε)

/-- The absolute-value pushforward of the large-jump intensity is a multiple of a Pareto
law. Its mass includes both tails, even when one of them vanishes at full skewness. -/
theorem map_abs_restrict_stableLevyMeasure (hε : 0 < ε) :
    ((stableLevyMeasure α β).restrict {x : ℝ | ε < |x|}).map abs =
      stableLevyMeasure α β {x : ℝ | ε < |x|} • paretoMeasure ε α := by
  by_cases h : 0 < α ∧ α < 2 ∧ |β| ≤ 1
  swap
  · simp [stableLevyMeasure_eq_zero_of_not h]
  obtain ⟨hα, hβ⟩ : α ∈ Ioo 0 2 ∧ |β| ≤ 1 := ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have hd : Disjoint (Iio (-ε)) (Ioi ε) := Iio_disjoint_Ioi_of_le (neg_le_self hε.le)
  have hmap : (paretoMeasure ε α).map abs = paretoMeasure ε α := by
    calc
      _ = (paretoMeasure ε α).map id := Measure.map_congr <|
        (ae_paretoMeasure_mem_Ici ε α).mono fun x hx ↦ abs_of_nonneg (hε.le.trans hx)
      _ = _ := Measure.map_id
  have hneg : ((paretoMeasure ε α).map (fun x ↦ -x)).map abs = paretoMeasure ε α := by
    rw [Measure.map_map continuous_abs.measurable measurable_neg]
    simpa only [Function.comp_def, abs_neg] using hmap
  calc
    _ = ((stableLevyMeasure α β).restrict (Iio (-ε))).map abs +
        ((stableLevyMeasure α β).restrict (Ioi ε)).map abs := by
      rw [setOf_lt_abs, Measure.restrict_union hd measurableSet_Ioi,
        Measure.map_add _ _ continuous_abs.measurable]
    _ = stableLevyMeasure α β (Iio (-ε)) • paretoMeasure ε α +
        stableLevyMeasure α β (Ioi ε) • paretoMeasure ε α := by
      simp only [stableLevyMeasure_restrict_Iio hα hβ hε,
        stableLevyMeasure_restrict_Ioi hα hβ hε,
        Measure.map_smul _ continuous_abs.measurable.aemeasurable, hneg, hmap,
        stableLevyMeasure_Iio hα hβ hε, stableLevyMeasure_Ioi hα hβ hε]
    _ = (stableLevyMeasure α β (Iio (-ε)) + stableLevyMeasure α β (Ioi ε)) •
        paretoMeasure ε α := (add_smul _ _ _).symm
    _ = _ := by rw [setOf_lt_abs, measure_union hd measurableSet_Ioi]

/-- The size of a stable Lévy jump conditioned to exceed a positive cutoff is Pareto,
independently of the skewness parameter. -/
@[simp]
theorem map_abs_cond_stableLevyMeasure (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1)
    (hε : 0 < ε) :
    (cond (stableLevyMeasure α β) {x : ℝ | ε < |x|}).map abs = paretoMeasure ε α := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ continuous_abs.measurable.aemeasurable,
    map_abs_restrict_stableLevyMeasure hε, smul_smul,
    ENNReal.inv_mul_cancel (stableLevyMeasure_abs_gt_pos hα hβ).ne'
      (stableLevyMeasure_abs_gt_ne_top hε), one_smul]

/-- For valid parameters, every nonempty stable jump band gives a probability jump law. -/
theorem isProbabilityMeasure_cond_stableLevyMeasure_smallJumpBand {α β ε r : ℝ}
    (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) (hε : 0 < ε) (hεr : ε < r) :
    IsProbabilityMeasure
      (cond (stableLevyMeasure α β) {x : ℝ | ε < |x| ∧ |x| ≤ r}) := by
  apply cond_isProbabilityMeasure_of_finite
  · exact (stableLevyMeasure_smallJumpBand_pos hα hβ hε hεr).ne'
  · exact ne_top_of_le_ne_top (stableLevyMeasure_abs_gt_ne_top hε)
      (measure_mono fun _ hx ↦ hx.1)

/-- The density of a stable Lévy measure turns integrable functions into Lebesgue-integrable
ones. -/
theorem integrable_stableLevyDensity_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α β : ℝ) {g : ℝ → E} :
    Integrable g (stableLevyMeasure α β) ↔
      Integrable (fun x ↦ stableLevyDensity α β x • g x) := by
  have hd := measurable_stableLevyDensity_apply α β
  rw [stableLevyMeasure_def, integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (stableLevyDensity_nonneg _ _ _)]

/-- Integrals against a stable Lévy measure split into power-weighted integrals over the two
half-lines. -/
theorem integral_stableLevyMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hα : α ∈ Ioo 0 2) (hβ : |β| ≤ 1) {g : ℝ → E} (hg : Integrable g (stableLevyMeasure α β)) :
    ∫ x, g x ∂stableLevyMeasure α β =
      (Gamma (1 + α) * sin (π * α / 2) / π * (1 + β)) •
          (∫ x in Ioi (0 : ℝ), x ^ (-(α + 1)) • g x) +
        (Gamma (1 + α) * sin (π * α / 2) / π * (1 - β)) •
          ∫ x in Ioi (0 : ℝ), x ^ (-(α + 1)) • g (-x) := by
  have hd := measurable_stableLevyDensity_apply α β
  have hint := (integrable_stableLevyDensity_smul_iff α β).mp hg
  rw [stableLevyMeasure_def, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (stableLevyDensity_nonneg _ _ _)]
  have hIic := integral_comp_neg_Ioi 0 (fun x ↦ stableLevyDensity α β x • g x)
  rw [neg_zero] at hIic
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn,
    ← hIic, add_comm, ← integral_smul, ← integral_smul]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [stableLevyDensity_of_ne_zero hα hβ hx.ne', ite_eq_left hx, abs_of_pos hx, smul_smul]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [stableLevyDensity_of_ne_zero hα hβ (neg_ne_zero.mpr hx.ne'),
      ite_eq_right (not_lt.mpr (neg_nonpos.mpr hx.le)), abs_neg, abs_of_pos hx, smul_smul]

end TauCeti.Probability
