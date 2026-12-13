/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Opial's inequality

If `g` is absolutely continuous on `[0, a]` with `g 0 = 0`, then

`∫₀^a |g g'| ≤ (a / 2) ∫₀^a g'²`,

and if `f` is absolutely continuous on `[0, h]` with `f 0 = f h = 0`, then

`∫₀^h |f f'| ≤ (h / 4) ∫₀^h f'²`.

The integrals are lower Lebesgue integrals over `(0, a]` and `(0, h]`, so no integrability
hypothesis on `g'²` is needed; for `a ≤ 0` or `h ≤ 0` both sides vanish. Equality holds in the
first inequality exactly when `g x = c x` on `[0, a]` for some real `c`, and in the second exactly
when `f x = c min(x, h - x)` on `[0, h]`. Equality forces `∫₀^a g'²` to be finite, since the left
sides are always finite; for `a ≤ 0` or `h ≤ 0` both sides of each equivalence hold.

## Main results

* `TauCeti.opial_half`: Opial's inequality for a function vanishing at `0`.
* `TauCeti.opial_half_eq_iff`: its equality case, the linear functions.
* `TauCeti.opial`: Opial's inequality for a function vanishing at both endpoints.
* `TauCeti.opial_eq_iff`: its equality case, the multiples of the tent function `min x (h - x)`.

## Proof route

Mallows' proof. With `H x = ∫₀ˣ |g'|`, `|g| ≤ H` on `[0, a]`
(`AbsolutelyContinuousOnInterval.norm_sub_le_integral_norm_deriv_sub`), so
`∫₀^a |g g'| ≤ ∫₀^a H |g'| = H(a)² / 2` (`IntervalIntegrable.integral_mul_pow_integral`), and
`H(a)² ≤ a ∫₀^a g'²` by the Cauchy–Schwarz inequality (`MeasureTheory.sq_lintegral_le`).
Opial's inequality applies the one-endpoint form on `[0, h / 2]` to `f` and to `y ↦ f (h - y)`,
which is absolutely continuous (`AbsolutelyContinuousOnInterval.comp_affine`); the reflection
`y ↦ h - y`, which preserves Lebesgue measure
(`MeasureTheory.Measure.measurePreserving_sub_left`), moves the second half of `(0, h]` onto
`(0, h / 2]`
(`MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`).

For the equality case, equality in the Cauchy–Schwarz step makes `a ∫₀^a (|g'| - H(a) / a)²`
vanish, so `|g'| = k` a.e. with `k = H(a) / a` and `H x = k x`; equality in the first step then
gives `|g| = H` a.e., hence everywhere on `[0, a]` by continuity, and `g = ± k x` because `g` is
continuous and `k x ≠ 0` on `(0, a]` (`IsPreconnected.eq_or_eq_neg_of_sq_eq`). For Opial's
inequality, equality forces equality on both halves, and the two linear pieces agree at `h / 2`.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Grundlehren 165, Springer, Berlin, 1970, §2.23.2,
  Theorems 1, 2 and 2′, p. 154; Mallows' proof, p. 155.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {g : ℝ → ℝ} {a : ℝ}

/- Mallows' majorant: `|g x| ≤ ∫₀ˣ |g'|` on `[0, a]` for `g` absolutely continuous on `[0, a]`
with `g 0 = 0`. -/
private theorem abs_le_integral_abs_deriv (hg : AbsolutelyContinuousOnInterval g 0 a)
    (hg0 : g 0 = 0) {x : ℝ} (hx : x ∈ Icc 0 a) : |g x| ≤ ∫ t in 0..x, |deriv g t| := by
  have h := (hg.mono (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx))).norm_sub_le_integral_norm_deriv_sub
      (γ := fun _ ↦ 0) (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      hg0 ⟨hx.1, le_rfl⟩
  simpa only [Real.norm_eq_abs, deriv_const', sub_zero] using h

/- The first step of Mallows' proof, pointwise: `|g g'| ≤ H |g'|` on `[0, a]`. -/
private theorem enorm_mul_deriv_le (hg : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0)
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖g x * deriv g x‖ₑ ≤ ENNReal.ofReal ((∫ t in 0..x, |deriv g t|) * |deriv g x|) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (abs_le_integral_abs_deriv hg hg0 hx) (abs_nonneg _))

/- The second step of Mallows' proof: `∫₀^a H |g'| = H(a)² / 2`. -/
private theorem lintegral_ofReal_integral_mul_abs_deriv (ha : 0 ≤ a)
    (hg : IntervalIntegrable (deriv g) volume 0 a) :
    ∫⁻ x in Ioc 0 a, ENNReal.ofReal ((∫ t in 0..x, |deriv g t|) * |deriv g x|) =
      ENNReal.ofReal ((∫ t in 0..a, |deriv g t|) ^ 2 / 2) := by
  have hint : IntervalIntegrable (fun t ↦ |deriv g t|) volume 0 a := hg.abs
  have hHH : ∫ x in 0..a, (∫ t in 0..x, |deriv g t|) * |deriv g x| =
      (∫ t in 0..a, |deriv g t|) ^ 2 / 2 := by
    have h := hint.integral_mul_pow_integral 1
    norm_num only [pow_one] at h
    simp_rw [mul_comm _ |deriv g _|, h]
  have hHi : IntervalIntegrable (fun x ↦ (∫ t in 0..x, |deriv g t|) * |deriv g x|) volume 0 a :=
    hint.continuousOn_mul (hint.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).continuousOn
  rw [← hHH, intervalIntegral.integral_of_le ha, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 hHi)]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
  exact mul_nonneg (intervalIntegral.integral_nonneg hx.1.le fun t _ ↦ abs_nonneg _)
    (abs_nonneg _)

/- The first two steps of Mallows' proof: `∫₀^a |g g'| ≤ H(a)² / 2`. -/
private theorem lintegral_enorm_mul_deriv_le (hg : AbsolutelyContinuousOnInterval g 0 a)
    (hg0 : g 0 = 0) :
    ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ ≤
      ENNReal.ofReal ((∫ t in 0..a, |deriv g t|) ^ 2 / 2) := by
  rcases lt_or_ge a 0 with ha | ha
  · simp [Ioc_eq_empty (not_lt.2 ha.le)]
  exact (setLIntegral_mono' measurableSet_Ioc fun _ hx ↦
    enorm_mul_deriv_le hg hg0 (Ioc_subset_Icc_self hx)).trans_eq
      (lintegral_ofReal_integral_mul_abs_deriv ha hg.intervalIntegrable_deriv)

/- The last step of Mallows' proof: `H(a)² / 2 ≤ (a / 2) ∫₀^a g'²`, by Cauchy–Schwarz. -/
private theorem ofReal_sq_integral_abs_deriv_div_two_le (ha : 0 ≤ a) :
    ENNReal.ofReal ((∫ t in 0..a, |deriv g t|) ^ 2 / 2) ≤
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 := by
  by_cases hint : IntervalIntegrable (fun t ↦ |deriv g t|) volume 0 a
  swap
  · simp [intervalIntegral.integral_undef hint]
  have hHa : ENNReal.ofReal (∫ t in 0..a, |deriv g t|) = ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ := by
    rw [intervalIntegral.integral_of_le ha, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 hint)
      (Eventually.of_forall fun x ↦ abs_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs]
  have hcs : (∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ) ^ 2 ≤
      (∫⁻ _ in Ioc 0 a, (1 : ℝ≥0∞)) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 :=
    sq_lintegral_le aemeasurable_const ((measurable_deriv g).eNorm.pow_const 2).aemeasurable
      (Eventually.of_forall fun x ↦ by rw [one_mul])
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul] at hcs
  calc ENNReal.ofReal ((∫ t in 0..a, |deriv g t|) ^ 2 / 2)
      = ENNReal.ofReal (1 / 2) * (∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ) ^ 2 := by
        rw [← hHa, ← ENNReal.ofReal_pow (intervalIntegral.integral_nonneg ha fun t _ ↦
          abs_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf
    _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal a * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

/-- **Opial's inequality with one endpoint.** If `g` is absolutely continuous on `[0, a]` and
`g 0 = 0`, then `∫₀^a |g g'| ≤ (a / 2) ∫₀^a g'²`, the integrals being lower integrals over
`(0, a]`. -/
theorem opial_half (hg : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0) :
    ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ ≤
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 := by
  rcases le_or_gt a 0 with ha | ha
  · simp [Ioc_eq_empty (not_lt.2 ha)]
  exact (lintegral_enorm_mul_deriv_le hg hg0).trans (ofReal_sq_integral_abs_deriv_div_two_le ha.le)

/- Equality in the Cauchy–Schwarz step: if `H(a)² / 2 = (a / 2) ∫₀^a g'²`, then `∫₀^a g'²` is
finite and `|g'| = H(a) / a` almost everywhere on `(0, a]`. -/
private theorem ae_abs_deriv_eq_of_eq
    (heq : ENNReal.ofReal ((∫ t in 0..a, |deriv g t|) ^ 2 / 2) =
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 a), |deriv g x| = (∫ t in 0..a, |deriv g t|) / a := by
  rcases le_or_gt a 0 with ha | ha
  · simp [Ioc_eq_empty (not_lt.2 ha)]
  have hfin : ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 ≠ ⊤ := fun htop ↦ ENNReal.ofReal_ne_top <| by
    rwa [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (half_pos ha)).ne'] at heq
  set H := ∫ t in 0..a, |deriv g t|
  set k := H / a with hk
  have hmeas : AEMeasurable (fun x ↦ ‖deriv g x‖ₑ ^ 2) (volume.restrict (Ioc 0 a)) :=
    ((measurable_deriv g).eNorm.pow_const 2).aemeasurable
  have hsq (x : ℝ) : (‖deriv g x‖ₑ ^ 2).toReal = |deriv g x| ^ 2 := by
    rw [ENNReal.toReal_pow, toReal_eNorm, Real.norm_eq_abs]
  have hu2 : IntegrableOn (fun x ↦ |deriv g x| ^ 2) (Ioc 0 a) :=
    (integrable_toReal_of_lintegral_ne_top hmeas hfin).congr (Eventually.of_forall hsq)
  -- `|g'|` is square integrable on `(0, a]`, hence integrable: `|u| ≤ (1 + u²) / 2`.
  have hu : IntegrableOn (fun x ↦ |deriv g x|) (Ioc 0 a) :=
    (((integrableOn_const (C := (1 : ℝ)) (by simp)).add hu2).div_const 2).mono'
      (continuous_abs.measurable.comp (measurable_deriv g)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
        nlinarith [sq_nonneg (|deriv g x| - 1)])
  have hI : ∫ x in Ioc 0 a, |deriv g x| ^ 2 = (∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2).toReal := by
    simp_rw [← hsq]
    exact integral_toReal hmeas (Eventually.of_forall fun x ↦ by finiteness)
  -- `H(a)² = a ∫₀^a g'²` in `ℝ`.
  have hHI : H ^ 2 = a * ∫ x in Ioc 0 a, |deriv g x| ^ 2 := by
    rw [← ENNReal.ofReal_toReal hfin, ← hI, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_eq_ofReal_iff (by positivity)
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))] at heq
    linarith
  -- The variance `∫₀^a (|g'| - k)²` vanishes.
  have h1 : IntegrableOn (fun x ↦ |deriv g x| ^ 2 - 2 * k * |deriv g x|) (Ioc 0 a) :=
    hu2.sub (hu.const_mul (2 * k))
  have hexp : (fun x ↦ (|deriv g x| - k) ^ 2) =
      fun x ↦ (|deriv g x| ^ 2 - 2 * k * |deriv g x|) + k ^ 2 := funext fun x ↦ by ring
  have hv : IntegrableOn (fun x ↦ (|deriv g x| - k) ^ 2) (Ioc 0 a) :=
    hexp ▸ h1.add (integrableOn_const (by simp))
  have hvar : ∫ x in Ioc 0 a, (|deriv g x| - k) ^ 2 = 0 := by
    rw [hexp, integral_add h1 (integrableOn_const (by simp)), integral_sub hu2 (hu.const_mul _),
      integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le ha.le, smul_eq_mul,
      show ∫ x in Ioc 0 a, |deriv g x| ^ 2 = H ^ 2 / a by rw [hHI]; field_simp,
      ← intervalIntegral.integral_of_le ha.le, hk]
    field_simp
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hv).1 hvar] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/- A function continuous on `[0, a]` with `|g x| = k x` there is `c x` there, with `c = k` or
`c = -k`. -/
private theorem exists_eq_mul_of_abs_eq (hg : ContinuousOn g (Icc 0 a)) {k : ℝ}
    (habs : ∀ x ∈ Icc 0 a, |g x| = k * x) : ∃ c : ℝ, ∀ x ∈ Icc 0 a, g x = c * x := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨0, fun x hx ↦ by simpa using habs x hx⟩
  have hsq : EqOn (g ^ 2) ((fun x ↦ k * x) ^ 2) (Ioc 0 a) := fun x hx ↦ by
    simp only [Pi.pow_apply, ← habs x (Ioc_subset_Icc_self hx), sq_abs]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, EqOn g (fun x ↦ c * x) (Ioc 0 a) := by
    rcases isPreconnected_Ioc.eq_or_eq_neg_of_sq_eq (hg.mono Ioc_subset_Icc_self)
      (continuousOn_const.mul continuousOn_id) hsq (fun hx ↦ mul_ne_zero hk hx.1.ne') with h | h
    · exact ⟨k, h⟩
    · exact ⟨-k, fun x hx ↦ by simpa [neg_mul] using h hx⟩
  refine ⟨c, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · simpa using habs 0 hx
  · exact hc ⟨hx0, hx.2⟩

/- Equality in `opial_half` forces `|g x| = k x` on `[0, a]` for some `k`: equality in the
Cauchy–Schwarz step makes `|g'|` a.e. equal to `k`, and equality in the first step then gives
`|g| = ∫₀ˣ |g'| = k x` a.e., hence everywhere by continuity. -/
private theorem exists_abs_eq_mul_of_opial_half_eq (hg : AbsolutelyContinuousOnInterval g 0 a)
    (hg0 : g 0 = 0)
    (heq : ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ =
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2) :
    ∃ k : ℝ, ∀ x ∈ Icc 0 a, |g x| = k * x := by
  rcases le_or_gt a 0 with ha | ha
  · exact ⟨0, fun x hx ↦ by rw [le_antisymm (hx.2.trans ha) hx.1, hg0, abs_zero, mul_zero]⟩
  have hLM := lintegral_enorm_mul_deriv_le hg hg0
  have hMR := le_antisymm (ofReal_sq_integral_abs_deriv_div_two_le ha.le) (heq ▸ hLM)
  have hRtop : ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 ≠ ⊤ :=
    hMR ▸ ENNReal.ofReal_ne_top
  have hu := ae_abs_deriv_eq_of_eq hMR
  set k := (∫ t in 0..a, |deriv g t|) / a
  -- `H x = ∫₀ˣ |g'| = k x` on `[0, a]`.
  have hH (x : ℝ) (hx : x ∈ Icc 0 a) : ∫ t in 0..x, |deriv g t| = k * x := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ k) ?_, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hu] with t ht htx
    rw [uIoc_of_le hx.1] at htx
    exact ht ⟨htx.1, htx.2.trans hx.2⟩
  refine ⟨k, fun x hx ↦ ?_⟩
  rcases eq_or_ne k 0 with hk0 | hk0
  · have h := (abs_le_integral_abs_deriv hg hg0 hx).trans_eq (hH x hx)
    rw [hk0, zero_mul] at h ⊢
    exact le_antisymm h (abs_nonneg _)
  have hk : 0 < k := lt_of_le_of_ne (div_nonneg
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _) ha.le) hk0.symm
  -- Equality in the first step: `|g g'| = H |g'|` a.e., so `|g| = k x` a.e., then everywhere.
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal ((∫ t in 0..x, |deriv g t|) * |deriv g x|))
      (volume.restrict (Ioc 0 a)) := by
    refine (((measurable_id'.const_mul k).mul
      (continuous_abs.measurable.comp (measurable_deriv g))).ennreal_ofReal
      |>.aemeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [Pi.mul_apply, Function.comp_apply, hH x (Ioc_subset_Icc_self hx)]
  have hae := ae_eq_of_ae_le_of_lintegral_le ((ae_restrict_mem measurableSet_Ioc).mono
    fun x hx ↦ enorm_mul_deriv_le hg hg0 (Ioc_subset_Icc_self hx)) (heq ▸ hRtop) hmeas
    (by rw [lintegral_ofReal_integral_mul_abs_deriv ha.le hg.intervalIntegrable_deriv, hMR, heq])
  have habs : (fun x ↦ |g x|) =ᵐ[volume.restrict (Icc 0 a)] fun x ↦ k * x := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hae, hu, ae_restrict_mem measurableSet_Ioc] with x h1 h2 hx
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, hH x (Ioc_subset_Icc_self hx), h2,
      ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (abs_nonneg _) hk.le)
        (mul_nonneg (mul_nonneg hk.le hx.1.le) hk.le)] at h1
    exact mul_right_cancel₀ hk0 h1
  have hgc : ContinuousOn g (Icc 0 a) := hg.continuousOn.mono Icc_subset_uIcc
  refine Measure.eqOn_of_ae_eq habs hgc.abs (continuousOn_const.mul continuousOn_id) ?_ hx
  rw [interior_Icc, closure_Ioo ha.ne]

/- For `g x = c x` on `[0, a]`, both sides of `opial_half` equal `c² a² / 2`. -/
private theorem opial_half_eq_of_eq_mul {c : ℝ} (hgc : ∀ x ∈ Icc 0 a, g x = c * x) :
    ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ =
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 := by
  rcases lt_or_ge a 0 with ha | ha
  · simp [Ioc_eq_empty (not_lt.2 ha.le)]
  have hd (x : ℝ) (hx : x ∈ Ioo 0 a) : deriv g x = c := by
    have h : g =ᶠ[𝓝 x] fun y ↦ c * y := Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2) hgc
    rw [h.deriv_eq, ((hasDerivAt_id' x).const_mul c).deriv, mul_one]
  have hL (x : ℝ) (hx : x ∈ Ioo 0 a) :
      ‖g x * deriv g x‖ₑ = ‖c‖ₑ ^ 2 * ENNReal.ofReal x := by
    rw [hgc x (Ioo_subset_Icc_self hx), hd x hx, mul_comm c x, mul_assoc, eNorm_mul,
      Real.eNorm_of_nonneg hx.1.le, eNorm_mul, sq, mul_comm]
  have hx2 : ∫⁻ x in Ioo 0 a, ENNReal.ofReal x = ENNReal.ofReal (a / 2) * ENNReal.ofReal a := by
    have hid : ∫ x in 0..a, x = a ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ x * x / 2)
        (fun x _ ↦ ?_) (continuous_id'.intervalIntegrable 0 a)]
      · ring
      · convert ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2 using 1
        ring
    rw [← ofReal_integral_eq_lintegral_ofReal ((continuous_id'.intervalIntegrable 0 a).1.mono_set
        Ioo_subset_Ioc_self) ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hx.1.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha, hid,
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc,
    setLIntegral_congr_fun measurableSet_Ioo hL, lintegral_const_mul _ ENNReal.measurable_ofReal,
    setLIntegral_congr_fun (f := fun x ↦ ‖deriv g x‖ₑ ^ 2) (g := fun _ ↦ ‖c‖ₑ ^ 2)
      measurableSet_Ioo fun x hx ↦ by simp only [hd x hx], setLIntegral_const,
    Real.volume_Ioo, sub_zero, hx2]
  ring

/-- **The equality case of Opial's inequality with one endpoint.** If `g` is absolutely
continuous on `[0, a]` and `g 0 = 0`, then `∫₀^a |g g'| = (a / 2) ∫₀^a g'²` if and only if
`g x = c x` on `[0, a]` for some real `c`. For `a ≤ 0` both sides hold. -/
theorem opial_half_eq_iff (hg : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0) :
    ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ =
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 ↔
      ∃ c : ℝ, ∀ x ∈ Icc 0 a, g x = c * x :=
  ⟨fun heq ↦ (exists_abs_eq_mul_of_opial_half_eq hg hg0 heq).elim fun _ hk ↦
      exists_eq_mul_of_abs_eq (hg.continuousOn.mono Icc_subset_uIcc) hk,
    fun ⟨_, hc⟩ ↦ opial_half_eq_of_eq_mul hc⟩

variable {f : ℝ → ℝ} {h : ℝ}

/- The reflection `y ↦ f (h - y)` of a function absolutely continuous on `[0, h]` is absolutely
continuous on `[0, h / 2]`. -/
private theorem absolutelyContinuousOnInterval_sub_half
    (hf : AbsolutelyContinuousOnInterval f 0 h) :
    AbsolutelyContinuousOnInterval (fun y ↦ f (h - y)) 0 (h / 2) := by
  have := hf.comp_affine (-1) h (a := 0) (b := h / 2) fun y hy ↦ by
    rcases mem_uIcc.1 hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
  simpa [Function.comp_def, neg_one_mul, neg_add_eq_sub] using this

/- Both sides of Opial's inequality on `(0, h]` are the sums of the two sides of `opial_half` on
`(0, h / 2]` for `f` and for its reflection `y ↦ f (h - y)`. -/
private theorem opial_split :
    ∫⁻ x in Ioc 0 h, ‖f x * deriv f x‖ₑ = (∫⁻ x in Ioc 0 (h / 2), ‖f x * deriv f x‖ₑ) +
      ∫⁻ y in Ioc 0 (h / 2), ‖f (h - y) * deriv (fun y ↦ f (h - y)) y‖ₑ ∧
    ENNReal.ofReal (h / 4) * ∫⁻ x in Ioc 0 h, ‖deriv f x‖ₑ ^ 2 =
      ENNReal.ofReal (h / 2 / 2) * (∫⁻ x in Ioc 0 (h / 2), ‖deriv f x‖ₑ ^ 2) +
      ENNReal.ofReal (h / 2 / 2) * ∫⁻ y in Ioc 0 (h / 2), ‖deriv (fun y ↦ f (h - y)) y‖ₑ ^ 2 := by
  rcases lt_or_ge h 0 with hh | hh
  · simp [Ioc_eq_empty (not_lt.2 hh.le), Ioc_eq_empty (not_lt.2 (by linarith : h / 2 ≤ 0))]
  have hh2 : 0 ≤ h / 2 := by positivity
  have hsplit : Ioc 0 h = Ioc 0 (h / 2) ∪ Ioc (h / 2) h :=
    (Ioc_union_Ioc_eq_Ioc hh2 (by linarith)).symm
  have hdisj : Disjoint (Ioc 0 (h / 2)) (Ioc (h / 2) h) := Ioc_disjoint_Ioc_of_le le_rfl
  -- Reflect `(0, h / 2]` onto `[h / 2, h)`, which differs from `(h / 2, h]` by a null set.
  have hST : (fun y ↦ h - y) ⁻¹' Ico (h / 2) h = Ioc 0 (h / 2) := by
    ext y
    simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> intro hy <;> constructor <;> linarith [hy.1, hy.2]
  have hpres := Measure.measurePreserving_sub_left (volume : Measure ℝ) h
  have hemb := (MeasurableEquiv.subLeft h).measurableEmbedding
  have hrefl := hpres.setLIntegral_comp_preimage_emb hemb (fun x ↦ ‖f x * deriv f x‖ₑ)
    (Ico (h / 2) h)
  have hrefl' := hpres.setLIntegral_comp_preimage_emb hemb (fun x ↦ ‖deriv f x‖ₑ ^ 2)
    (Ico (h / 2) h)
  rw [hST, setLIntegral_congr Ico_ae_eq_Ioc] at hrefl hrefl'
  simp only [deriv_comp_const_sub, mul_neg, eNorm_neg]
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj, lintegral_union measurableSet_Ioc hdisj,
    hrefl, hrefl', show h / 2 / 2 = h / 4 by ring, mul_add]
  exact ⟨rfl, rfl⟩

/-- **Opial's inequality.** If `f` is absolutely continuous on `[0, h]` and `f 0 = f h = 0`, then
`∫₀^h |f f'| ≤ (h / 4) ∫₀^h f'²`, the integrals being lower integrals over `(0, h]`. -/
theorem opial (hf : AbsolutelyContinuousOnInterval f 0 h) (hf0 : f 0 = 0) (hfh : f h = 0) :
    ∫⁻ x in Ioc 0 h, ‖f x * deriv f x‖ₑ ≤
      ENNReal.ofReal (h / 4) * ∫⁻ x in Ioc 0 h, ‖deriv f x‖ₑ ^ 2 := by
  rcases le_or_gt h 0 with hh | hh
  · simp [Ioc_eq_empty (not_lt.2 hh)]
  obtain ⟨hL, hR⟩ := opial_split (f := f)
  rw [hL, hR]
  exact add_le_add (opial_half (hf.mono (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le hh.le]; exact ⟨by linarith, by linarith⟩))) hf0)
    (opial_half (absolutelyContinuousOnInterval_sub_half hf) (by simpa using hfh))

/-- **The equality case of Opial's inequality.** If `f` is absolutely continuous on `[0, h]` and
`f 0 = f h = 0`, then `∫₀^h |f f'| = (h / 4) ∫₀^h f'²` if and only if `f x = c min(x, h - x)` on
`[0, h]` for some real `c`. For `h ≤ 0` both sides hold. -/
theorem opial_eq_iff (hf : AbsolutelyContinuousOnInterval f 0 h) (hf0 : f 0 = 0)
    (hfh : f h = 0) :
    ∫⁻ x in Ioc 0 h, ‖f x * deriv f x‖ₑ =
      ENNReal.ofReal (h / 4) * ∫⁻ x in Ioc 0 h, ‖deriv f x‖ₑ ^ 2 ↔
      ∃ c : ℝ, ∀ x ∈ Icc 0 h, f x = c * min x (h - x) := by
  rcases le_or_gt h 0 with hh | hh
  · refine iff_of_true (by simp [Ioc_eq_empty (not_lt.2 hh)]) ⟨0, fun x hx ↦ ?_⟩
    rw [le_antisymm (hx.2.trans hh) hx.1, hf0, zero_mul]
  have hh2 : 0 < h / 2 := by positivity
  have hl : AbsolutelyContinuousOnInterval f 0 (h / 2) := hf.mono (uIcc_subset_uIcc
    left_mem_uIcc (by rw [uIcc_of_le hh.le]; exact ⟨hh2.le, by linarith⟩))
  have hr := absolutelyContinuousOnInterval_sub_half hf
  have hr0 : f (h - 0) = 0 := by simpa using hfh
  obtain ⟨hL, hR⟩ := opial_split (f := f)
  rw [hL, hR]
  constructor
  · intro heq
    -- Equality holds on both halves, since both left sides are finite.
    have h1 := opial_half hl hf0
    have h2 := opial_half hr hr0
    have hfin1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (lintegral_enorm_mul_deriv_le hl hf0)
    have hfin2 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (lintegral_enorm_mul_deriv_le hr hr0)
    have e1 := le_antisymm h1 (not_lt.1 fun hlt ↦
      (ENNReal.add_lt_add_of_lt_of_le hfin2 hlt h2).ne heq)
    have e2 := le_antisymm h2 (not_lt.1 fun hlt ↦
      (ENNReal.add_lt_add_of_le_of_lt hfin1 h1 hlt).ne heq)
    obtain ⟨c₁, hc₁⟩ := (opial_half_eq_iff hl hf0).1 e1
    obtain ⟨c₂, hc₂⟩ := (opial_half_eq_iff hr hr0).1 e2
    -- The two linear pieces agree at `h / 2`.
    have hmid : c₂ = c₁ := by
      have := hc₂ (h / 2) (right_mem_Icc.2 hh2.le)
      rw [show h - h / 2 = h / 2 by ring, hc₁ (h / 2) (right_mem_Icc.2 hh2.le)] at this
      exact (mul_right_cancel₀ hh2.ne' this).symm
    refine ⟨c₁, fun x hx ↦ ?_⟩
    rcases le_total x (h / 2) with hx2 | hx2
    · rw [min_eq_left (by linarith), hc₁ x ⟨hx.1, hx2⟩]
    · have := hc₂ (h - x) ⟨by linarith [hx.2], by linarith⟩
      rw [sub_sub_cancel] at this
      rw [min_eq_right (by linarith), this, hmid]
  · rintro ⟨c, hc⟩
    rw [opial_half_eq_of_eq_mul (g := f) (c := c) fun x hx ↦ by
        rw [hc x ⟨hx.1, by linarith [hx.2]⟩, min_eq_left (by linarith [hx.2])],
      opial_half_eq_of_eq_mul (g := fun y ↦ f (h - y)) (c := c) fun y hy ↦ by
        rw [hc (h - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩, sub_sub_cancel,
          min_eq_right (by linarith [hy.2])]]

end TauCeti
