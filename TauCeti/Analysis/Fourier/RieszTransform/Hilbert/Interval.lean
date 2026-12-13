/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.LowerSemicontinuity
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic

/-!
# Interval projections and the Hilbert transform

The Fourier projections onto nonempty bounded intervals have a common multiplier norm.
For `1 ≤ p ≤ ∞`, this norm lies between half the Hilbert multiplier norm and that norm,
for arbitrary complex Banach fibres. Norms take values in the extended nonnegative reals,
so the comparisons also apply when no bounded extension exists.

These estimates relate sharp frequency localization to the Hilbert transform and allow a
bound for even one interval projection to control the Hilbert transform.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The operator-valued symbol of the Fourier projection onto the open interval `(a,b)`.
Changing endpoint values does not change the associated multiplier. -/
def intervalProjectionSymbol (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a b : ℝ) : ℝ → X →L[ℂ] X :=
  (Ioo a b).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X)

/-- The interval symbol is the identity on the interval and zero elsewhere. -/
@[simp]
theorem intervalProjectionSymbol_apply (a b ξ : ℝ) :
    intervalProjectionSymbol X a b ξ =
      if a < ξ ∧ ξ < b then ContinuousLinearMap.id ℂ X else 0 := by
  simp only [intervalProjectionSymbol, indicator, mem_Ioo]

/-- An empty interval has zero projection symbol. -/
@[simp]
theorem intervalProjectionSymbol_eq_zero {a b : ℝ} (hab : b ≤ a) :
    intervalProjectionSymbol X a b = 0 := by
  funext ξ
  simp [intervalProjectionSymbol, Ioo_eq_empty_of_le hab]

/-- The interval symbol is strongly measurable in operator norm. -/
@[fun_prop]
theorem stronglyMeasurable_intervalProjectionSymbol (a b : ℝ) :
    StronglyMeasurable (intervalProjectionSymbol X a b) :=
  stronglyMeasurable_const.indicator measurableSet_Ioo

/-- Interval symbols are uniformly essentially bounded and measurable on each vector. -/
theorem isFourierSymbol_intervalProjectionSymbol (a b : ℝ) :
    IsFourierSymbol volume (intervalProjectionSymbol X a b) := by
  refine isFourierSymbol_iff.mpr ⟨⟨1, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [intervalProjectionSymbol_apply]
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · simp
  · exact ((ContinuousLinearMap.apply ℂ X x).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_intervalProjectionSymbol a b)).aestronglyMeasurable

/-- An interval projection is half the difference of two modulated Hilbert transforms,
multiplied by `i`. The identity holds away from the interval endpoints. -/
theorem intervalProjectionSymbol_eq_hilbert_ae {a b : ℝ} (hab : a ≤ b) :
    intervalProjectionSymbol X a b =ᵐ[volume]
      fun ξ ↦ (Complex.I / 2) •
        (rieszSymbol (1 : ℝ) (ξ - a) • ContinuousLinearMap.id ℂ X -
          rieszSymbol (1 : ℝ) (ξ - b) • ContinuousLinearMap.id ℂ X) := by
  filter_upwards [volume.ae_ne a, volume.ae_ne b] with ξ ha hb
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  all_goals simp only [intervalProjectionSymbol_apply, rieszSymbol_real, one_mul]
  · simp [ha.not_gt, Real.sign_of_neg (sub_neg.mpr ha),
      Real.sign_of_neg (sub_neg.mpr hb)]
  · exact (not_lt_of_ge hab (hb.trans ha)).elim
  · rw [ite_eq_left ⟨ha, hb⟩,
      Real.sign_of_pos (sub_pos.mpr ha), Real.sign_of_neg (sub_neg.mpr hb)]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_neg]
    rw [← sub_smul, smul_smul]
    norm_num [mul_sub, div_mul_eq_mul_div]
  · simp [hb.not_gt, Real.sign_of_pos (sub_pos.mpr ha),
      Real.sign_of_pos (sub_pos.mpr hb)]

variable [CompleteSpace X] {p : ℝ≥0∞} {C : ℝ≥0}

private theorem interval_bound_of_estimate (hp : p ≠ 0) (a b : ℝ)
    (h : ∀ g : ℝ → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ intervalProjectionSymbol X a b ξ (g ξ)) p volume ≤
        C * eLpNorm (𝓕⁻ g) p volume) :
    FourierMultiplierBound p (intervalProjectionSymbol X a b) C := by
  refine ⟨isFourierSymbol_intervalProjectionSymbol a b, fun {g} hg hgp ↦ ?_⟩
  have hle := h g hg hgp
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp).2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hgp.eLpNorm_lt_top)), hle⟩

/-- A bound for one nondegenerate interval projection is a bound for every such projection. -/
theorem FourierMultiplierBound.intervalProjection
    {a b c d : ℝ} (h : FourierMultiplierBound p (intervalProjectionSymbol X a b) C)
    (hp : p ≠ 0) (hab : a < b) (hcd : c < d) :
    FourierMultiplierBound p (intervalProjectionSymbol X c d) C := by
  let r := (b - a) / (d - c)
  have hr : 0 < r := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have heq : intervalProjectionSymbol X c d =
      fun ξ ↦ intervalProjectionSymbol X a b (r * (ξ - (c - a / r))) := by
    funext ξ
    rw [intervalProjectionSymbol_apply, intervalProjectionSymbol_apply]
    have hrd : r * (d - c) = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.ne')
    have har : r * (a / r) = a := mul_div_cancel₀ _ hr.ne'
    have hiff : (c < ξ ∧ ξ < d) ↔
        (a < r * (ξ - (c - a / r)) ∧ r * (ξ - (c - a / r)) < b) := by
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
    simp only [hiff]
  apply interval_bound_of_estimate hp
  intro g hg hgp
  rw [heq]
  exact eLpNorm_fourierInv_symbol_comp_sub_const_le
    (fun v hv hvp ↦ eLpNorm_fourierInv_symbol_comp_smul_le
      (fun w hw hwp ↦ (h.memLp_and_eLpNorm_le hw hwp).2) hr.ne' hv hvp)
    (c - a / r) hg hgp

/-- All nondegenerate bounded interval projections have the same optimal multiplier norm. -/
theorem fourierMultiplierNorm_intervalProjectionSymbol_eq {a b c d : ℝ}
    (hp : p ≠ 0) (hab : a < b) (hcd : c < d) :
    fourierMultiplierNorm p (intervalProjectionSymbol X a b) =
      fourierMultiplierNorm p (intervalProjectionSymbol X c d) := by
  apply le_antisymm
  · exact le_fourierMultiplierNorm_iff.mpr fun _ h ↦
      (h.intervalProjection hp hcd hab).norm_le
  · exact le_fourierMultiplierNorm_iff.mpr fun _ h ↦
      (h.intervalProjection hp hab hcd).norm_le

/-- A Hilbert multiplier bound controls every bounded interval projection with the same
constant. No UMD or Hilbert-space hypothesis on the fibre is required. -/
theorem FourierMultiplierBound.intervalProjection_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (a b : ℝ) :
    FourierMultiplierBound p (intervalProjectionSymbol X a b) C := by
  by_cases hab : a < b
  swap
  · simpa only [intervalProjectionSymbol_eq_zero (le_of_not_gt hab)] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := X) (C := C))
  apply interval_bound_of_estimate (zero_lt_one.trans_le hp).ne'
  intro g hg hgp
  let f (t : ℝ) : ℝ → X := fun ξ ↦ rieszSymbol (1 : ℝ) (ξ - t) • g ξ
  have hi (t : ℝ) : Integrable (f t) := by
    exact hg.bdd_smul 1
      (((measurable_rieszSymbol (1 : ℝ)).comp (measurable_id.sub_const t)).aestronglyMeasurable)
      (.of_forall fun ξ ↦ (norm_rieszSymbol_le (1 : ℝ) (ξ - t)).trans_eq (by simp))
  have hb (t : ℝ) : eLpNorm (𝓕⁻ (f t)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume := by
    exact eLpNorm_fourierInv_symbol_comp_sub_const_le
      (fun v hv hvp ↦ (h.memLp_and_eLpNorm_le hv hvp).2) t hg hgp
  have heq : 𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X a b ξ (g ξ)) =
      (Complex.I / 2) • (𝓕⁻ (f a) - 𝓕⁻ (f b)) := by
    calc
      _ = 𝓕⁻ ((Complex.I / 2) • (f a - f b)) := by
        apply funext
        apply Real.fourierInv_congr_ae
        filter_upwards [intervalProjectionSymbol_eq_hilbert_ae (X := X) hab.le] with ξ hξ
        rw [hξ]
        simp [f]
      _ = _ := by rw [Real.fourierInv_const_smul, (hi a).fourierInv_sub (hi b)]
  rw [heq, eLpNorm_const_smul]
  calc
    _ ≤ ‖Complex.I / 2‖ₑ *
        (eLpNorm (𝓕⁻ (f a)) p volume + eLpNorm (𝓕⁻ (f b)) p volume) := by
      gcongr
      exact eLpNorm_sub_le hp
    _ ≤ ‖Complex.I / 2‖ₑ * (C * eLpNorm (𝓕⁻ g) p volume +
        C * eLpNorm (𝓕⁻ g) p volume) := by
      gcongr
      · exact hb a
      · exact hb b
    _ = _ := by
      norm_num [eNorm_eq_nnNorm, nnNorm_div, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel]

/-- A bound for one nondegenerate interval projection controls the Hilbert transform with
twice that constant. Expanding positive and negative intervals recover the Hilbert symbol. -/
theorem FourierMultiplierBound.hilbert_of_intervalProjection {a b : ℝ}
    (h : FourierMultiplierBound p (intervalProjectionSymbol X a b) C)
    (hp : 1 ≤ p) (hab : a < b) :
    FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) (C + C) := by
  let M (n : ℕ) : ℝ → X →L[ℂ] X :=
    -Complex.I • (intervalProjectionSymbol X 0 (n + 1) -
      intervalProjectionSymbol X (-(n + 1)) 0)
  have hM (n : ℕ) : FourierMultiplierBound p (M n) (C + C) := by
    have hpos := h.intervalProjection (zero_lt_one.trans_le hp).ne' hab
      (show (0 : ℝ) < n + 1 by positivity)
    have hneg := h.intervalProjection (zero_lt_one.trans_le hp).ne' hab
      (show -(n + 1 : ℝ) < 0 from neg_neg_of_pos (by positivity))
    simpa [M] using (hpos.sub hneg hp).smul (-Complex.I)
  refine FourierMultiplierBound.of_ae_tendsto (zero_lt_one.trans_le hp).ne'
    (M := M) (fun n ↦ ?_) hM ?_
  · exact ((stronglyMeasurable_intervalProjectionSymbol 0 (n + 1)).sub
      (stronglyMeasurable_intervalProjectionSymbol (-(n + 1)) 0)).const_smul
        (-Complex.I) |>.aestronglyMeasurable
  · apply ae_of_all
    intro ξ x
    apply tendsto_const_nhds.congr'
    filter_upwards [((tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)).eventually (eventually_gt_atTop |ξ|)]
      with n hn
    have hleft : -(n + 1 : ℝ) < ξ := by linarith [neg_abs_le ξ]
    have hright : ξ < n + 1 := by linarith [le_abs_self ξ]
    rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
    · simp only [M, Pi.smul_apply, Pi.sub_apply, intervalProjectionSymbol_apply,
        hleft, hright, hξ, hξ.not_gt, and_true, ite_true, ite_false,
        rieszSymbol_real, Real.sign_of_neg hξ]
      simp
    · simp [M, intervalProjectionSymbol_apply]
    · simp only [M, Pi.smul_apply, Pi.sub_apply, intervalProjectionSymbol_apply,
        hright, hξ, hξ.not_gt, rieszSymbol_real, Real.sign_of_pos hξ]
      simp

/-- The optimal norm of an interval projection is at most the Hilbert multiplier norm,
including when the latter is infinite. -/
theorem fourierMultiplierNorm_intervalProjectionSymbol_le_hilbert
    (hp : 1 ≤ p) (a b : ℝ) :
    fourierMultiplierNorm p (intervalProjectionSymbol X a b) ≤
      fourierMultiplierNorm p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) :=
  le_fourierMultiplierNorm_iff.mpr fun _ h ↦ (h.intervalProjection_of_hilbert hp a b).norm_le

/-- Every nondegenerate interval projection has norm at least half the Hilbert multiplier
norm. Thus a finite bound on any such projection forces a bounded Hilbert multiplier. -/
theorem half_fourierMultiplierNorm_hilbert_le_intervalProjectionSymbol
    (hp : 1 ≤ p) {a b : ℝ} (hab : a < b) :
    fourierMultiplierNorm p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) / 2 ≤
      fourierMultiplierNorm p (intervalProjectionSymbol X a b) := by
  rw [ENNReal.div_le_iff' (by norm_num) (by norm_num),
    fourierMultiplierNorm_def (m := intervalProjectionSymbol X a b),
    ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  exact le_iInf fun C ↦ by
    simpa only [two_mul, ENNReal.coe_add] using
      (C.property.hilbert_of_intervalProjection hp hab).norm_le

end TauCeti
