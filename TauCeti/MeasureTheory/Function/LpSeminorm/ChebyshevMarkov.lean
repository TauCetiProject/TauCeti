/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Superlevel sets, small values and Chebyshev bounds for `Lᵖ` functions

For `f ∈ Lᵖ` with `0 < p < ∞`, valued in a normed lattice such as `ℝ`, every superlevel set
`{ε < f}` with `ε > 0` has finite measure (`MeasureTheory.MemLp.measure_gt_lt_top`). This is
the non-quantitative Markov inequality `MeasureTheory.MemLp.meas_ge_lt_top'` stated for the
superlevel sets of `f` itself, as Mathlib's `MeasureTheory.Integrable.measure_gt_lt_top` does
for `p = 1`.

If `f ∈ Lᵖ` with `0 < p < ∞` takes values in a seminormed additive group and `s` has infinite
measure, then for every `ε > 0` there is an `x ∈ s` with `‖f x‖ < ε`. The set need not be
measurable (`MeasureTheory.MemLp.exists_mem_norm_lt_of_measure_eq_top`).

For a locally finite measure on a seminormed additive group, a set on which the identity has a
finite `p`-th moment, `0 < p < ∞`, has finite measure
(`MeasureTheory.measure_ne_top_of_memLp_id`). When the group is proper, `p = ∞` is allowed as well:
a measure which is finite on compact sets and for which the identity is in `Lᵖ`, `p ≠ 0`, is finite
(`MeasureTheory.MemLp.isFiniteMeasure_of_id`).

Chebyshev's inequality normalized by the `Lᵖ` norm: if `p ≠ ∞` and `‖f‖_{Lᵖ}` is positive
and finite, then `μ {x | c ‖f‖_{Lᵖ} ≤ ‖f x‖} ≤ c ^ (-p)` for every `c : ℝ≥0∞`
(`MeasureTheory.meas_ge_mul_eLpNorm_le_inv_rpow`). Its closed-ball form for seminorms, which only
needs the `Lᵖ` norm to be finite, is `Seminorm.measure_compl_closedBall_mul_le`.

Two steps of the proof that singular integral operators are of weak type `(1, 1)` hold for any
measure. If `u = v + w` almost everywhere and `‖w‖ₑ` is a.e. measurable, then `t μ{‖u‖ > t}` is
at most `t μ{‖v‖ > t / 2} + t μ(Ω) + 2 ∫_{X \ Ω} ‖w‖` for every set `Ω`
(`Filter.EventuallyEq.mul_measure_lt_enorm_le_of_ae_eq_add`). If `T : L²(μ) → L²(ν)` is bounded
and `‖g‖₂² ≤ A t I`, then `t ν{‖T g‖ > t / 2} ≤ 4 A ‖T‖² I`
(`ContinuousLinearMap.mul_measure_half_lt_enorm_le_of_sq_eLpNorm_le`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- If `f ∈ Lᵖ` with `0 < p < ∞`, then for any `ε > 0` the set `{x | ε < f x}` has finite
measure. -/
theorem MemLp.measure_gt_lt_top {α β : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup β] [Lattice β] [HasSolidNorm β] [AddLeftMono β] {f : α → β}
    (hf : MemLp f p μ) (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞) {ε : β} (hε : 0 < ε) :
    μ {x | ε < f x} < ∞ :=
  lt_of_le_of_lt (measure_mono fun x (hx : ε < f x) ↦ ENNReal.coe_le_coe.2 <|
      norm_le_norm_of_abs_le_abs <| (abs_of_nonneg hε.le).symm ▸ hx.le.trans (le_abs_self (f x)))
    (hf.meas_ge_lt_top' hp_ne_zero hp_ne_top (ε := ‖ε‖₊) (by simpa using hε.ne'))

/-- On a set of infinite measure, an `Lᵖ` function with finite positive exponent takes values
of arbitrarily small norm. The set need not be measurable. -/
theorem MemLp.exists_mem_norm_lt_of_measure_eq_top {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {μ : Measure α} {f : α → E} {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) {s : Set α} (hs : μ s = ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ s, ‖f x‖ < ε := by
  have hfin := hf.meas_ge_lt_top'_eNorm hp₀ hp (ε := ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.2 hε).ne' (by simp)
  by_contra! h
  apply (measure_mono (t := {x | ENNReal.ofReal ε ≤ ‖f x‖ₑ}) ?_ |>.trans_lt hfin).ne hs
  intro x hx
  simpa only [Set.mem_ofPred_eq, ofReal_norm] using ENNReal.ofReal_le_ofReal (h x hx)

/-- A set on which the identity has a finite `p`-th moment, `0 < p < ∞`, has finite measure, for a
locally finite measure: otherwise the part of `s` outside a ball `ball 0 r` of finite measure has
infinite measure, so it contains a point of norm less than `r`. The set need not be measurable. -/
theorem measure_ne_top_of_memLp_id {F : Type*} [SeminormedAddGroup F] [MeasurableSpace F]
    {μ : Measure F} [IsLocallyFiniteMeasure μ] {s : Set F} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (h : MemLp id p (μ.restrict s)) : μ s ≠ ∞ := by
  intro hs
  obtain ⟨U, hU, hUfin⟩ := μ.finiteAt_nhds 0
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hball : μ.restrict s (Metric.ball (0 : F) r) ≠ ∞ :=
    ((Measure.restrict_apply_le _ _).trans_lt ((measure_mono hrU).trans_lt hUfin)).ne
  have hcompl : μ.restrict s (Metric.ball (0 : F) r)ᶜ = ∞ := by
    by_contra hc
    refine measure_union_ne_top hball hc ?_
    rw [Set.union_compl_self, Measure.restrict_apply_univ, hs]
  obtain ⟨x, hx, hxr⟩ := h.exists_mem_norm_lt_of_measure_eq_top hp hp' hcompl hr
  exact hx (mem_ball_zero_iff.2 hxr)

/-- A measure on a proper seminormed additive group which is finite on compact sets and has a finite
moment of some order `p ≠ 0` is a finite measure. For `p = 0` this fails: the identity is in `L⁰`
for Lebesgue measure. -/
theorem MemLp.isFiniteMeasure_of_id {E : Type*} [SeminormedAddGroup E] [ProperSpace E]
    [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞} (hp : p ≠ 0)
    (h : MemLp id p μ) : IsFiniteMeasure μ := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · -- Almost every point lies in a closed ball, which is compact.
    obtain ⟨C, hC⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.eLpNorm_lt_top
    have hnull : μ {x | (C : ℝ≥0∞) ≤ ‖x‖ₑ} = 0 :=
      measure_mono_null
        (fun x hx ↦ (eLpNorm_exponent_top h.aestronglyMeasurable ▸ hC.1).trans_le hx)
        (meas_eLpNormEssSup_lt (f := id) (μ := μ))
    refine ⟨(measure_mono fun x _ ↦ ?_).trans_lt (measure_union_lt_top
      (isCompact_closedBall (0 : E) C).measure_lt_top (hnull.trans_lt ENNReal.zero_lt_top))⟩
    rcases le_total ‖x‖ₑ C with hx | hx
    · exact .inl (mem_closedBall_zero_iff.2 (NNReal.coe_le_coe.2 (eNorm_le_coe.1 hx)))
    · exact .inr hx
  · exact ⟨(measure_ne_top_of_memLp_id hp hp' (h.restrict Set.univ)).lt_top⟩

/-- **Chebyshev's inequality, normalized by the `Lᵖ` norm.** If `p ≠ ∞` and the `Lᵖ` norm of `f`
is positive and finite (which forces `p ≠ 0`), then the set where `‖f‖ₑ` is at least `c` times that
norm has measure at most `c⁻¹ ^ p`, for every `c : ℝ≥0∞`. -/
theorem meas_ge_mul_eLpNorm_le_inv_rpow {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ContinuousENorm ε] (μ : Measure α) {p : ℝ≥0∞} (hp_ne_top : p ≠ ∞) {f : α → ε}
    (hf0 : eLpNorm f p μ ≠ 0) (hf : eLpNorm f p μ ≠ ∞) (c : ℝ≥0∞) :
    μ {x | c * eLpNorm f p μ ≤ ‖f x‖ₑ} ≤ c⁻¹ ^ p.toReal := by
  have hp_ne_zero : p ≠ 0 := by
    rintro rfl
    exact hf0 (eLpNorm_exponent_zero (aestronglyMeasurable_of_eLpNorm_ne_top hf))
  have h := mul_meas_ge_le_pow_eLpNorm' μ hp_ne_zero hp_ne_top (f := f) (c * eLpNorm f p μ)
  rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, mul_comm (c ^ _), mul_assoc] at h
  have hσ0 : eLpNorm f p μ ^ p.toReal ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hf0) hf).ne'
  have hσ : eLpNorm f p μ ^ p.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hf
  rw [ENNReal.inv_rpow, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact (ENNReal.mul_le_mul_iff_right hσ0 hσ).1 (by rwa [mul_one])

end MeasureTheory

namespace Seminorm

open MeasureTheory Set

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [MeasurableSpace E] [AddCommGroup E] [SMul 𝕜 E]
  {μ : Measure E}

/-- Chebyshev's inequality for a seminorm: for `q ∈ (0, ∞)` and `r > 0`, if the `L^q` norm of `p`
is finite, then the mass outside the `p`-ball of radius `r` times that norm is at most
`r ^ (-q)`. -/
theorem measure_compl_closedBall_mul_le (p : Seminorm 𝕜 E) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hq' : q ≠ ∞) (hσ : eLpNorm p q μ ≠ ∞) {r : ℝ} (hr : 0 < r) :
    μ (p.closedBall 0 (r * (eLpNorm p q μ).toReal))ᶜ ≤ ENNReal.ofReal (r ^ (-q.toReal)) := by
  set σ := eLpNorm p q μ
  rcases eq_or_ne σ 0 with hσ0 | hσ0
  · -- If the norm vanishes, then `p = 0` almost everywhere, so the complement of the ball is null.
    refine (measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 ((eLpNorm_eq_zero_iff hq).1 hσ0))).trans_le zero_le
    simp only [hσ0, ENNReal.toReal_zero, mul_zero, mem_compl_iff, mem_closedBall_zero,
      not_le] at hx
    simpa using hx.ne'
  calc μ (p.closedBall 0 (r * σ.toReal))ᶜ ≤ μ {x | ENNReal.ofReal r * σ ≤ ‖p x‖ₑ} :=
        measure_mono fun x hx ↦ by
          simp only [mem_compl_iff, mem_closedBall_zero, not_le] at hx
          rw [mem_ofPred_eq, Real.eNorm_eq_ofReal (apply_nonneg p x), ← ENNReal.ofReal_toReal hσ,
            ← ENNReal.ofReal_mul hr.le]
          exact ENNReal.ofReal_le_ofReal hx.le
    _ ≤ (ENNReal.ofReal r)⁻¹ ^ q.toReal :=
        meas_ge_mul_eLpNorm_le_inv_rpow μ hq' hσ0 hσ (ENNReal.ofReal r)
    _ = ENNReal.ofReal (r ^ (-q.toReal)) := by
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hr]

end Seminorm

namespace Filter.EventuallyEq

open MeasureTheory Set

section Split

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [TopologicalSpace F]
  [ESeminormedAddMonoid F]

/-- **Splitting the weak-type estimate along `u = v + w`.** If `u = v + w` almost everywhere and
`‖w‖ₑ` is almost everywhere measurable, then for every set `Ω` and every height `t`,

`t μ{‖u‖ > t} ≤ t μ{‖v‖ > t / 2} + t μ(Ω) + 2 ∫_{X \ Ω} ‖w‖`.

At almost every point where `‖u‖ > t`, either `‖v‖ > t / 2`, or the point lies in `Ω`, or
`‖w‖ > t / 2` off `Ω`; the last set is handled by Chebyshev's inequality. This is the last step
of the proof of the Calderón–Zygmund theorem, with `v` the image of the good part, `w` that of
the bad part and `Ω` the union of the enlarged balls about the stopping cubes. -/
theorem mul_measure_lt_enorm_le_of_ae_eq_add {u v w : X → F} (h : u =ᵐ[μ] v + w)
    (hw : AEMeasurable (fun x ↦ ‖w x‖ₑ) μ) (Ω : Set X) (t : ℝ≥0∞) :
    t * μ {x | t < ‖u x‖ₑ} ≤
      t * μ {x | t / 2 < ‖v x‖ₑ} + t * μ Ω + 2 * ∫⁻ x in Ωᶜ, ‖w x‖ₑ ∂μ := by
  have hsub : {x | t < ‖u x‖ₑ} ≤ᵐ[μ]
      {x | t / 2 < ‖v x‖ₑ} ∪ Ω ∪ ({x | t / 2 < ‖w x‖ₑ} ∩ Ωᶜ) := by
    filter_upwards [h] with x hx hxt
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_or, not_and,
      not_not, not_lt] at hnot hxt
    obtain ⟨⟨hvx, hxΩ⟩, hwx⟩ := hnot
    refine (hxt.trans_le ?_).false
    rw [hx, Pi.add_apply, ← ENNReal.add_halves t]
    exact (eNorm_add_le _ _).trans (add_le_add hvx (not_lt.1 fun h => hxΩ (hwx h)))
  -- Chebyshev's inequality off `Ω`, at height `t / 2`.
  have hcheb : t * μ ({x | t / 2 < ‖w x‖ₑ} ∩ Ωᶜ) ≤ 2 * ∫⁻ x in Ωᶜ, ‖w x‖ₑ ∂μ := by
    have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    nth_rewrite 1 [ht2]
    rw [mul_assoc]
    exact mul_le_mul_right ((mul_le_mul_right ((Measure.le_restrict_apply _ _).trans
      (measure_mono (ofPred_subset_ofPred.2 fun _ hx => hx.le))) _).trans
        (mul_meas_ge_le_lintegral₀ hw.restrict _)) _
  calc t * μ {x | t < ‖u x‖ₑ}
      ≤ t * μ {x | t / 2 < ‖v x‖ₑ} + t * μ Ω + t * μ ({x | t / 2 < ‖w x‖ₑ} ∩ Ωᶜ) := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_right ((measure_mono_ae hsub).trans <| (measure_union_le _ _).trans <|
          add_le_add_left (measure_union_le _ _) _) _
    _ ≤ _ := add_le_add le_rfl hcheb

end Split

end Filter.EventuallyEq

namespace ContinuousLinearMap

open MeasureTheory Set

section Chebyshev

variable {X Y 𝕜 E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {ν : Measure Y} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Chebyshev's inequality for the image of an `L²` function with controlled norm.** If
`T : L²(μ) → L²(ν)` is bounded and `‖g‖₂² ≤ A t I`, then `t ν{‖T g‖ > t / 2} ≤ 4 A ‖T‖² I`. This
handles the good part of the Calderón–Zygmund decomposition at height `t`, whose `L²` norm is
controlled by `t` and `‖f‖₁`. -/
theorem mul_measure_half_lt_enorm_le_of_sq_eLpNorm_le (T : Lp E 2 μ →L[𝕜] Lp F 2 ν)
    {g : X → E} (hg : MemLp g 2 μ) {t A I : ℝ≥0∞} (hgt : eLpNorm g 2 μ ^ 2 ≤ A * t * I) :
    t * ν {y | t / 2 < ‖T (hg.toLp g) y‖ₑ} ≤ 4 * A * ‖T‖ₑ ^ 2 * I := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t ∞ with rfl | ht'
  · simp [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
  set u := T (hg.toLp g)
  set V := ν {y | t / 2 < ‖u y‖ₑ}
  have hs : t / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨ht, ENNReal.ofNat_ne_top⟩
  have hs' : t / 2 ≠ ∞ := ENNReal.div_ne_top ht' two_ne_zero
  have hcheb : (t / 2) ^ 2 * V ≤ eLpNorm u 2 ν ^ 2 := by
    have h := mul_meas_ge_le_pow_eLpNorm' (μ := ν) two_ne_zero ENNReal.ofNat_ne_top
      (f := u) (t / 2)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    exact (mul_le_mul_right (measure_mono (ofPred_subset_ofPred.2 fun _ hx => hx.le)) _).trans h
  have hu : eLpNorm u 2 ν ^ 2 ≤ ‖T‖ₑ ^ 2 * (A * t * I) := by
    rw [← Lp.eNorm_def]
    calc ‖u‖ₑ ^ 2 ≤ (‖T‖ₑ * ‖hg.toLp g‖ₑ) ^ 2 := pow_le_pow_left₀ zero_le (T.le_opENorm _) 2
      _ = ‖T‖ₑ ^ 2 * eLpNorm g 2 μ ^ 2 := by rw [mul_pow, Lp.eNorm_toLp]
      _ ≤ _ := mul_le_mul_right hgt _
  -- With `t = 2 s`, the two bounds read `s² V ≤ ‖T‖² A (2 s) I`; cancel one factor of `s`.
  have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
  rw [← ENNReal.mul_le_mul_iff_right hs hs']
  calc t / 2 * (t * V) = 2 * ((t / 2) ^ 2 * V) := by
        nth_rewrite 2 [ht2]
        ring
    _ ≤ 2 * (‖T‖ₑ ^ 2 * (A * t * I)) := mul_le_mul_right (hcheb.trans hu) _
    _ = t / 2 * (4 * A * ‖T‖ₑ ^ 2 * I) := by
        nth_rewrite 1 [ht2]
        ring

end Chebyshev

end ContinuousLinearMap
