/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
-- `TauCeti.MeasureTheory.Integral.Average.Indicator`,
-- `TauCeti.MeasureTheory.Measure.Lebesgue.Basic` and `TauCeti.MeasureTheory.OuterMeasure.Basic`
-- are imported privately: they supply
-- `TauCeti.setLAverage_enorm_indicator_one`, `TauCeti.volume_Icc_inter_ball_le` and
-- `MeasureTheory.measure_inter_div_le_one`, used only inside proofs.
import TauCeti.MeasureTheory.Integral.Average.Indicator
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.OuterMeasure.Basic
-- `Mathlib.Analysis.SpecialFunctions.NonIntegrable` is imported privately: it supplies
-- `not_integrableOn_Ioi_inv`, used only inside the proof that the maximal function of the
-- indicator is not integrable.
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
-- `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` is imported privately: it supplies
-- `integral_Ioi_rpow_of_lt`, used only inside the computation of the `Lᵖ` norms.
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The maximal function of the indicator of an interval

Let `f = 1_{[a, b]}` on `ℝ`, with `a < b`, and let `M f` be its centred Hardy–Littlewood maximal
function for Lebesgue measure (`TauCeti.maximalFunction`). The maximal function of the indicator
of any measurable set is at most `1` (`TauCeti.maximalFunction_indicator_one_le_one`), and this
file computes `M f` exactly:

* `M f x = 1` for `a < x < b` (`TauCeti.maximalFunction_indicator_Icc_of_mem_Ioo`);
* `M f x = (b - a) / (2 (x - a))` for `x ≥ b`
  (`TauCeti.maximalFunction_indicator_Icc_of_right_le`), the supremum being attained at the
  radius `x - a`, whose ball `(a, 2 x - a)` contains `(a, b]`;
* `M f x = (b - a) / (2 (b - x))` for `x ≤ a` (`TauCeti.maximalFunction_indicator_Icc_of_le_left`),
  by the symmetry `M f (a + b - x) = M f x` (`TauCeti.maximalFunction_indicator_Icc_add_sub`).

At the endpoints both formulas give `1 / 2`.

The tails decay like `1 / |x|`, so `M f` is not integrable although `f` is
(`TauCeti.lintegral_maximalFunction_indicator_Icc_eq_top`): **the maximal function is not
bounded on `L¹`**, and the weak type `(1, 1)` bound `TauCeti.mul_measure_lt_maximalFunction_le`
is the correct `L¹` statement. The superlevel sets are explicit: for `0 < t ≤ 1 / 2`,
`{M f > t}` is the interval of half-length `(1 - t) (b - a) / (2 t)` about the midpoint of `[a, b]`
(`TauCeti.setOf_lt_maximalFunction_indicator_Icc`), so

`t · |{M f > t}| = (1 - t) (b - a) = (1 - t) ‖f‖₁`

(`TauCeti.ofReal_mul_volume_lt_maximalFunction_indicator_Icc`). The weak type `(1, 1)` quotient
`t · |{M f > t}| / ‖f‖₁` therefore tends to `1` as `t → 0`, below the constant `4` of the general
inequality in dimension one, while the integral `∫ M f = ∫₀^∞ |{M f > t}| dt` diverges at
`t = 0`.

For `p > 1` the `Lᵖ` norm of `M f` is explicit:

`∫ (M f)ᵖ = (1 + 2^{1 - p} / (p - 1)) (b - a) = (1 + 2^{1 - p} / (p - 1)) ∫ |f|ᵖ`

(`TauCeti.lintegral_rpow_maximalFunction_indicator_Icc`, with `∫ |f|ᵖ = b - a` by
`TauCeti.lintegral_rpow_enorm_indicator_Icc`), while for `p ≤ 1` the integral of
`(M f)ᵖ` diverges (`TauCeti.lintegral_rpow_maximalFunction_indicator_Icc_eq_top`). So `M f` lies in
`Lᵖ` exactly for `p > 1` (`TauCeti.memLp_maximalFunction_indicator_Icc_iff`). The ratio
`1 + 2^{1 - p} / (p - 1)` is therefore a lower bound for every constant `C` in the strong type
`(p, p)` inequality `∫ (M g)ᵖ ≤ C ∫ |g|ᵖ` on `ℝ`
(`TauCeti.ofReal_le_of_forall_lintegral_rpow_maximalFunction_le`), and it tends to infinity as
`p → 1`: no such constant stays bounded as `p → 1`
(`TauCeti.tendsto_nhds_top_of_forall_lintegral_rpow_maximalFunction_le`). The constant of the
general strong type bound `TauCeti.lintegral_rpow_maximalFunction_le` is of order `(p - 1)⁻¹`, and
this example shows that this order of growth is the true one.

## References

* E. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter I, §1.
* L. Grafakos, *Classical Fourier Analysis*, Section 2.1.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The maximal function of the indicator of a measurable set is at most `1`: each of its
averages is the proportion of a ball that the set covers. -/
theorem maximalFunction_indicator_one_le_one {X G : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [SeminormedAddCommGroup G] [One G] [NormOneClass G] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (x : X) :
    maximalFunction μ (s.indicator (1 : X → G)) x ≤ 1 :=
  maximalFunction_le fun _ _ => by
    rw [setLAverage_enorm_indicator_one hs]
    exact measure_inter_div_le_one _ _

variable {a b : ℝ}

/-- Inside the interval, the maximal function of its indicator is `1`: small balls lie in the
interval, and no average of the indicator exceeds `1`. -/
theorem maximalFunction_indicator_Icc_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo a b) :
    maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x = 1 := by
  refine le_antisymm (maximalFunction_indicator_one_le_one measurableSet_Icc x) ?_
  · set r := min (x - a) (b - x)
    have hr : 0 < r := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
    have hsub : ball x r ⊆ Icc a b := by
      intro y hy
      rw [Real.ball_eq_Ioo] at hy
      have h₁ := min_le_left (x - a) (b - x)
      have h₂ := min_le_right (x - a) (b - x)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    calc (1 : ℝ≥0∞) = volume (Icc a b ∩ ball x r) / ENNReal.ofReal (2 * r) := by
          rw [inter_eq_right.2 hsub, Real.volume_ball,
            ENNReal.div_self (by simpa using hr) ENNReal.ofReal_ne_top]
      _ ≤ _ := Eq.trans_le
          (by rw [setLAverage_enorm_indicator_one measurableSet_Icc, Real.volume_ball])
          (setLAverage_le_maximalFunction _ _ x hr)

/-- To the right of the interval, the maximal function of its indicator is
`(b - a) / (2 (x - a))`. The supremum is attained at the radius `x - a`, whose ball
`(a, 2 x - a)` contains `(a, b]`. -/
theorem maximalFunction_indicator_Icc_of_right_le (hab : a ≤ b) {x : ℝ} (hx : b ≤ x) :
    maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x =
      ENNReal.ofReal ((b - a) / (2 * (x - a))) := by
  rcases hab.eq_or_lt with rfl | hab
  · -- A degenerate interval is a null set, so both sides vanish.
    rw [sub_self, zero_div, ENNReal.ofReal_zero]
    refine le_antisymm (maximalFunction_le fun r _ => ?_) zero_le
    rw [setLAverage_enorm_indicator_one measurableSet_Icc, Icc_self,
      measure_mono_null inter_subset_left (Real.volume_singleton), ENNReal.zero_div]
  have hxa : 0 < x - a := by linarith
  refine le_antisymm (maximalFunction_le fun r _ => ?_) ?_
  · rw [setLAverage_enorm_indicator_one measurableSet_Icc, Real.volume_ball]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine volume_Icc_inter_ball_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rcases le_total (x - r) a with h | h
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right h]
      nlinarith
  · have hsub : Ioo a b ⊆ Icc a b ∩ ball x (x - a) := by
      intro y hy
      rw [Real.ball_eq_Ioo]
      exact ⟨Ioo_subset_Icc_self hy, by linarith [hy.1], by linarith [hy.2]⟩
    calc ENNReal.ofReal ((b - a) / (2 * (x - a)))
        = volume (Ioo a b) / ENNReal.ofReal (2 * (x - a)) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_div_of_pos (by positivity)]
      _ ≤ volume (Icc a b ∩ ball x (x - a)) / ENNReal.ofReal (2 * (x - a)) := by
          gcongr
      _ ≤ _ := Eq.trans_le
          (by rw [setLAverage_enorm_indicator_one measurableSet_Icc, Real.volume_ball])
          (setLAverage_le_maximalFunction _ _ x hxa)

/-- The maximal function of the indicator of `[a, b]` is symmetric about the midpoint of the
interval. This is the invariance of the maximal function under the reflection `x ↦ a + b - x`,
a dilation by `-1` followed by a translation. -/
theorem maximalFunction_indicator_Icc_add_sub (x : ℝ) :
    maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) (a + b - x) =
      maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x := by
  have hsymm : (fun y => (Icc a b).indicator (1 : ℝ → ℝ) ((-1 : ℝ) • y + (a + b))) =
      (Icc a b).indicator 1 := by
    ext y
    have hmem : -y + (a + b) ∈ Icc a b ↔ y ∈ Icc a b := by
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator_apply, smul_eq_mul, neg_one_mul, hmem, Pi.one_apply]
  have h := maximalFunction_comp_smul (μ := volume)
    (fun z => (Icc a b).indicator (1 : ℝ → ℝ) (z + (a + b))) (t := -1) (by norm_num) x
  rw [hsymm, maximalFunction_comp_add_right] at h
  rw [h, neg_one_smul, neg_add_eq_sub]

/-- To the left of the interval, the maximal function of its indicator is
`(b - a) / (2 (b - x))`. -/
theorem maximalFunction_indicator_Icc_of_le_left (hab : a ≤ b) {x : ℝ} (hx : x ≤ a) :
    maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x =
      ENNReal.ofReal ((b - a) / (2 * (b - x))) := by
  rw [← maximalFunction_indicator_Icc_add_sub,
    maximalFunction_indicator_Icc_of_right_le hab (by linarith),
    show a + b - x - a = b - x by ring]

/-- **The maximal function is not bounded on `L¹`.** The indicator of `[a, b]` is integrable, but
its maximal function is not: its tail `(b - a) / (2 (x - a))` decays only like `1 / x`. -/
theorem lintegral_maximalFunction_indicator_Icc_eq_top (hab : a < b) :
    ∫⁻ x, maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x = ∞ := by
  -- Beyond `c`, the maximal function dominates `k / x` with `k = (b - a) / 4`, which is not
  -- integrable there.
  set c := max b |a|
  set k := (b - a) / 4
  have hk : 0 < k := by positivity [sub_pos.2 hab]
  have hc : 0 < c := by
    rcases le_or_gt b 0 with hb | hb
    · exact lt_max_of_lt_right (abs_pos.2 (by linarith))
    · exact lt_max_of_lt_left hb
  have hle : ∫⁻ x in Ioi c, ENNReal.ofReal (k * x⁻¹) ≤
      ∫⁻ x, maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x := by
    refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall
      fun x hx => ?_))).trans (setLIntegral_le_lintegral _ _)
    have hbx : b < x := (le_max_left b |a|).trans_lt hx
    have hax : -a < x := (neg_le_abs a).trans_lt ((le_max_right b |a|).trans_lt hx)
    rw [maximalFunction_indicator_Icc_of_right_le hab.le hbx.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  by_contra h
  have hint : IntegrableOn (fun x : ℝ => k * x⁻¹) (Ioi c) :=
    ⟨(measurable_const.mul measurable_inv).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun x hx => by have : 0 < x := hc.trans hx; positivity))).2
        (hle.trans_lt (lt_top_iff_ne_top.2 h))⟩
  exact not_integrableOn_Ioi_inv (a := c) (by
    simpa [IntegrableOn, inv_mul_cancel_left₀ hk.ne'] using hint.const_mul k⁻¹)

/-- For `0 < t ≤ 1 / 2`, the set where the maximal function of the indicator of `[a, b]` exceeds
`t` is the open interval of half-length `(1 - t) (b - a) / (2 t)` about the midpoint of
`[a, b]`. -/
theorem setOf_lt_maximalFunction_indicator_Icc (hab : a < b) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1 / 2) :
    {x | ENNReal.ofReal t < maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x} =
      Ioo (b - (b - a) / (2 * t)) (a + (b - a) / (2 * t)) := by
  set d := (b - a) / (2 * t) with hd_def
  have hd : 2 * t * d = b - a := by
    rw [hd_def]
    field_simp
  have hwide : b - a ≤ d := by nlinarith
  ext x
  simp only [mem_ofPred_eq, mem_Ioo]
  rcases le_or_gt b x with hbx | hxb
  · rw [maximalFunction_indicator_Icc_of_right_le hab.le hbx,
      ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) (by linarith)), lt_div_iff₀ (by linarith)]
    constructor
    · intro h
      exact ⟨by linarith, by nlinarith⟩
    · intro h
      nlinarith [h.2]
  rcases le_or_gt x a with hxa | hax
  · rw [maximalFunction_indicator_Icc_of_le_left hab.le hxa,
      ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) (by linarith)), lt_div_iff₀ (by linarith)]
    constructor
    · intro h
      exact ⟨by nlinarith, by linarith⟩
    · intro h
      nlinarith [h.1]
  · rw [maximalFunction_indicator_Icc_of_mem_Ioo ⟨hax, hxb⟩, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact iff_of_true (by linarith) ⟨by linarith, by linarith⟩

/-- The weak type `(1, 1)` quantity of the indicator of `[a, b]`: for `0 < t ≤ 1 / 2`,
`t · |{M f > t}| = (1 - t) (b - a)`, which is `(1 - t) ‖f‖₁`. -/
theorem ofReal_mul_volume_lt_maximalFunction_indicator_Icc (hab : a < b) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1 / 2) :
    ENNReal.ofReal t *
        volume {x | ENNReal.ofReal t < maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x} =
      ENNReal.ofReal ((1 - t) * (b - a)) := by
  rw [setOf_lt_maximalFunction_indicator_Icc hab ht ht', Real.volume_Ioo,
    ← ENNReal.ofReal_mul ht.le]
  congr 1
  field_simp
  ring


/-! ### The `Lᵖ` norms -/

/-- The maximal function of the indicator of a degenerate interval `[a, b]`, `b ≤ a`, vanishes,
since the interval is a null set. -/
theorem maximalFunction_indicator_Icc_eq_zero_of_le (hba : b ≤ a) (x : ℝ) :
    maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x = 0 := by
  rw [maximalFunction_congr_ae (g := (0 : ℝ → ℝ)), maximalFunction_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (by
    rw [Real.volume_Icc, ENNReal.ofReal_of_nonpos (sub_nonpos.2 hba)])] with y hy
  simp [indicator_of_notMem hy]

/-- The `p`-th power of the indicator of an interval integrates to the interval's length: for
`p > 0`, `∫ |1_{[a, b]}|ᵖ = b - a`, since `|1_{[a, b]}|ᵖ = 1_{[a, b]}`. -/
theorem lintegral_rpow_enorm_indicator_Icc {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖(Icc a b).indicator (1 : ℝ → ℝ) x‖ₑ ^ p = ENNReal.ofReal (b - a) := by
  have : (fun x => ‖(Icc a b).indicator (1 : ℝ → ℝ) x‖ₑ ^ p) = (Icc a b).indicator 1 := by
    ext x
    by_cases hx : x ∈ Icc a b <;> simp [hx, ENNReal.zero_rpow_of_pos hp]
  rw [this, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]

/-- The tail of `(M f)ᵖ` beyond `b`: for `p > 1`,
`∫_{x ≥ b} ((b - a) / (2 (x - a)))ᵖ dx = 2⁻ᵖ (b - a) / (p - 1)`. -/
private theorem setLIntegral_Ici_rpow_maximalFunction_indicator_Icc (hab : a < b) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ x in Ici b, maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x ^ p =
      ENNReal.ofReal (2 ^ (-p) * (b - a) / (p - 1)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hp' : -p < -1 := by linarith
  -- Translating by `a` turns the tail integral of `((b - a) / 2)ᵖ (x - a)⁻ᵖ` into one over
  -- `y > b - a`.
  have hpre := (measurePreserving_sub_right volume a).setLIntegral_comp_preimage
    (measurableSet_Ioi (a := b - a))
    (f := fun y => ENNReal.ofReal (((b - a) / 2) ^ p * y ^ (-p))) (by fun_prop)
  rw [preimage_sub_const_Ioi, sub_add_cancel] at hpre
  rw [← setLIntegral_congr Ioi_ae_eq_Ici]
  calc ∫⁻ x in Ioi b, maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x ^ p
      = ∫⁻ x in Ioi b, ENNReal.ofReal (((b - a) / 2) ^ p * (x - a) ^ (-p)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : b < x) => ?_
        have hxa : 0 < x - a := by linarith
        rw [maximalFunction_indicator_Icc_of_right_le hab.le hx.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), Real.rpow_neg hxa.le,
          ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hxa.le, div_div]
    _ = ∫⁻ y in Ioi (b - a), ENNReal.ofReal (((b - a) / 2) ^ p * y ^ (-p)) := hpre
    _ = ENNReal.ofReal (∫ y in Ioi (b - a), ((b - a) / 2) ^ p * y ^ (-p)) :=
        (ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_Ioi_rpow_of_lt hp' hba).const_mul _)
          ((ae_restrict_iff' measurableSet_Ioi).2
            (.of_forall fun y (hy : b - a < y) => by positivity [hba.trans hy]))).symm
    _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp' hba, Real.div_rpow hba.le zero_le_two,
          Real.rpow_add_one hba.ne', Real.rpow_neg hba.le, Real.rpow_neg zero_le_two]
        have hp1 : -p + 1 ≠ 0 := by linarith
        have hp2 : p - 1 ≠ 0 := by linarith
        congr 1
        field_simp
        ring

/-- **The `Lᵖ` norms of the maximal function of the indicator of an interval.** For `p > 1`,

`∫ (M f)ᵖ = (1 + 2^{1 - p} / (p - 1)) (b - a)`

for `f = 1_{[a, b]}`: the interval contributes `b - a`, and each of the two tails
`(b - a) / (2 |x - c|)`, `c` the far endpoint, contributes `2⁻ᵖ (b - a) / (p - 1)`. Since
`∫ |f|ᵖ = b - a` (`TauCeti.lintegral_rpow_enorm_indicator_Icc`), the ratio
`1 + 2^{1 - p} / (p - 1)` does not depend on the interval. For `b ≤ a` both sides vanish. -/
theorem lintegral_rpow_maximalFunction_indicator_Icc {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x ^ p =
      ENNReal.ofReal ((1 + 2 ^ (1 - p) / (p - 1)) * (b - a)) := by
  rcases le_or_gt b a with hba | hab
  · have hc : 0 ≤ 1 + 2 ^ (1 - p) / (p - 1) := by
      have := div_nonneg (Real.rpow_nonneg zero_le_two (1 - p)) (sub_pos.2 hp).le
      linarith
    simp only [maximalFunction_indicator_Icc_eq_zero_of_le hba,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp), lintegral_zero]
    exact (ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.2 hba))).symm
  have hmeas : Measurable fun x =>
      maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x ^ p :=
    (measurable_maximalFunction _ _).pow_const p
  -- The reflection `x ↦ a + b - x` about the midpoint exchanges the two halves of the line and
  -- preserves the maximal function.
  have hsymm : ∫⁻ x in Iio ((a + b) / 2),
        maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x ^ p =
      ∫⁻ x in Ici ((a + b) / 2),
        maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x ^ p := by
    have hpre := (Measure.measurePreserving_sub_left volume (a + b)).setLIntegral_comp_preimage
      measurableSet_Iio hmeas (s := Iio ((a + b) / 2))
    rw [preimage_const_sub_Iio, show a + b - (a + b) / 2 = (a + b) / 2 by ring] at hpre
    rw [← hpre, setLIntegral_congr Ioi_ae_eq_Ici]
    simp only [maximalFunction_indicator_Icc_add_sub]
  -- Between the midpoint and `b` the maximal function is `1`.
  have hmid : ∫⁻ x in Ico ((a + b) / 2) b,
      maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x ^ p =
        ENNReal.ofReal ((b - a) / 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ico fun x (hx : (a + b) / 2 ≤ x ∧ x < b) => by
        rw [maximalFunction_indicator_Icc_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩,
          ENNReal.one_rpow],
      setLIntegral_const, one_mul, Real.volume_Ico]
    congr 1
    ring
  have htail : 0 ≤ 2 ^ (-p) * (b - a) / (p - 1) := by positivity [sub_pos.2 hab, sub_pos.2 hp]
  rw [← lintegral_add_compl _ measurableSet_Iio, compl_Iio, hsymm,
    ← Ico_union_Ici_eq_Ici (show (a + b) / 2 ≤ b by linarith),
    lintegral_union measurableSet_Ici
      (disjoint_left.2 fun x (hx : x ∈ Ico _ b) (hx' : b ≤ x) => hx.2.not_ge hx'), hmid,
    setLIntegral_Ici_rpow_maximalFunction_indicator_Icc hab hp,
    ← ENNReal.ofReal_add (by positivity) htail,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [show (2 : ℝ) ^ (1 - p) = 2 * 2 ^ (-p) by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]]
  ring

/-- For `p ≤ 1` the `p`-th power of the maximal function of the indicator of `[a, b]` is not
integrable: the maximal function is at most `1`, so its `p`-th power dominates it, and it is not
integrable (`TauCeti.lintegral_maximalFunction_indicator_Icc_eq_top`). -/
theorem lintegral_rpow_maximalFunction_indicator_Icc_eq_top (hab : a < b) {p : ℝ} (hp : p ≤ 1) :
    ∫⁻ x, maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)) x ^ p = ∞ :=
  top_le_iff.1 <| (lintegral_maximalFunction_indicator_Icc_eq_top hab).symm.le.trans <|
    lintegral_mono fun x => by
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge
        (maximalFunction_indicator_one_le_one measurableSet_Icc x) hp

/-- **The maximal function of `1_{[a, b]}` lies in `Lᵖ` exactly for `p > 1`.** For `1 < p < ∞`
this is the exact formula `TauCeti.lintegral_rpow_maximalFunction_indicator_Icc`, and for
`p = ∞` the bound `M f ≤ 1`; for `0 < p ≤ 1` the `p`-th power is not integrable. -/
theorem memLp_maximalFunction_indicator_Icc_iff (hab : a < b) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp (maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ))) p volume ↔ 1 < p := by
  have hmeas := (measurable_maximalFunction volume ((Icc a b).indicator (1 : ℝ → ℝ)))
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact iff_of_true (memLp_top_of_bound_eNorm hmeas.aestronglyMeasurable 1
      (.of_forall fun x => by
        simpa using maximalFunction_indicator_one_le_one measurableSet_Icc x))
      ENNReal.one_lt_top
  have key : 1 < p.toReal ↔ 1 < p := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp_top hmeas.aestronglyMeasurable,
    ENNReal.rpow_lt_top_iff_of_pos (by simp [ENNReal.toReal_pos hp hp_top])]
  simp only [eNorm_eq_self]
  rcases lt_or_ge 1 p.toReal with h | h
  · rw [lintegral_rpow_maximalFunction_indicator_Icc h]
    exact iff_of_true ENNReal.ofReal_lt_top (key.1 h)
  · rw [lintegral_rpow_maximalFunction_indicator_Icc_eq_top hab h]
    exact iff_of_false (lt_irrefl ∞) (key.not.1 h.not_gt)

/-- **The strong type `(p, p)` constant of the maximal function on `ℝ` is at least
`1 + 2^{1 - p} / (p - 1)`.** If `∫ (M f)ᵖ ≤ C ∫ |f|ᵖ` for every measurable `f`, then testing with
`f = 1_{[0, 1]}` (`TauCeti.lintegral_rpow_maximalFunction_indicator_Icc`) gives this lower bound,
which is of order `(p - 1)⁻¹` as `p → 1`. -/
theorem ofReal_le_of_forall_lintegral_rpow_maximalFunction_le {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ, Measurable f →
      ∫⁻ x, maximalFunction volume f x ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p) :
    ENNReal.ofReal (1 + 2 ^ (1 - p) / (p - 1)) ≤ C := by
  have h := hC _ (measurable_one.indicator measurableSet_Icc (s := Icc (0 : ℝ) 1))
  rwa [lintegral_rpow_enorm_indicator_Icc (zero_lt_one.trans hp),
    lintegral_rpow_maximalFunction_indicator_Icc hp, sub_zero, ENNReal.ofReal_one, mul_one,
    mul_one] at h

/-- **No strong type `(p, p)` bound for the maximal function is uniform as `p → 1`.** If `C p` is
a constant in `∫ (M f)ᵖ ≤ C p ∫ |f|ᵖ` on `ℝ` for every `p > 1`, then `C p → ∞` as `p → 1`. This
matches the blow-up of the constant of the strong type bound
`TauCeti.lintegral_rpow_maximalFunction_le`, which is of order `(p - 1)⁻¹`. -/
theorem tendsto_nhds_top_of_forall_lintegral_rpow_maximalFunction_le {C : ℝ → ℝ≥0∞}
    (hC : ∀ p, 1 < p → ∀ f : ℝ → ℝ, Measurable f →
      ∫⁻ x, maximalFunction volume f x ^ p ≤ C p * ∫⁻ x, ‖f x‖ₑ ^ p) :
    Tendsto C (𝓝[>] 1) (𝓝 ∞) := by
  refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp ?_)
    (eventually_nhdsWithin_of_forall fun p hp =>
      ofReal_le_of_forall_lintegral_rpow_maximalFunction_le hp (hC p hp))
  -- `2^{1 - p} → 1` and `(p - 1)⁻¹ → ∞` as `p → 1⁺`.
  have h2 : Tendsto (fun p : ℝ => (2 : ℝ) ^ (1 - p)) (𝓝[>] 1) (𝓝 1) := by
    have : Continuous fun p : ℝ => (2 : ℝ) ^ (1 - p) :=
      continuous_const.rpow (continuous_const.sub continuous_id) fun _ => Or.inl two_ne_zero
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun p : ℝ => p - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun p hp => sub_pos.2 hp⟩
    simpa using ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
  simpa [div_eq_mul_inv] using
    tendsto_atTop_add_const_left _ 1 (h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h0))

end TauCeti
