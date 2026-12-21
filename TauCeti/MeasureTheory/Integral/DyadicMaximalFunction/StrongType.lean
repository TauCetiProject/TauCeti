/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction
import TauCeti.MeasureTheory.Integral.Lebesgue.Superlevel

/-!
# Strong type bounds for the dyadic maximal function

This file extends `TauCeti.MeasureTheory.Integral.DyadicMaximalFunction` with strong type bounds.

On `ℝⁿ = ι → ℝ` with Lebesgue measure, `TauCeti.dyadicMaximalFunction` satisfies the sharp
superlevel inequality `t * volume {t < M_d f} ≤ ∫⁻ x in {t < M_d f}, ‖f x‖ₑ` and Doob's strong
type `(p, p)` bound `∫⁻ M_d f ^ p ≤ (p / (p - 1)) ^ p * ∫⁻ ‖f‖ₑ ^ p` for `1 < p < ∞` (constant
`4` for `p = 2`).

## Main declarations

* `TauCeti.mul_volume_lt_dyadicMaximalFunction_le_setLIntegral`: localized weak type `(1, 1)`.
* `TauCeti.volume_setOf_lt_dyadicMaximalFunction_ne_top`: finiteness of positive superlevel sets.
* `TauCeti.exists_measurable_le_dyadicMaximalFunction_eq`: measurable minorant preserving `M_d`.
* `TauCeti.lintegral_dyadicMaximalFunction_rpow_le`: strong type `(p, p)` bound for `1 < p`.
* `TauCeti.lintegral_dyadicMaximalFunction_sq_le`: strong type `(2, 2)` bound with constant `4`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press, 1993, Chapter I and Chapter IV.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {F : Type*} [ENorm F]

/-- **Weak type `(1, 1)` on the superlevel set.** For every `f : (ι → ℝ) → F` and `t : ℝ≥0∞`,
`t * volume {t < M_d f} ≤ ∫⁻ x in {t < M_d f}, ‖f x‖ₑ`. -/
theorem mul_volume_lt_dyadicMaximalFunction_le_setLIntegral (f : (ι → ℝ) → F) (t : ℝ≥0∞) :
    t * volume {x | t < dyadicMaximalFunction f x} ≤
      ∫⁻ x in {x | t < dyadicMaximalFunction f x}, ‖f x‖ₑ := by
  set U : Set (ι → ℝ) := {x | t < dyadicMaximalFunction f x}
  let g : (ι → ℝ) → ℝ≥0∞ := U.indicator fun x ↦ ‖f x‖ₑ
  have hsub : U ⊆ {x | t < dyadicMaximalFunction g x} := fun x hx ↦ by
    obtain ⟨k, m, hxQ, hlt⟩ := lt_dyadicMaximalFunction_iff.1 hx
    have hQU : dyadicCube k m ⊆ U := fun y hy ↦
      hlt.trans_le (setLAverage_le_dyadicMaximalFunction f hy)
    refine lt_dyadicMaximalFunction_iff.2 ⟨k, m, hxQ, ?_⟩
    have havg : ⨍⁻ y in dyadicCube k m, ‖g y‖ₑ ∂volume =
        ⨍⁻ y in dyadicCube k m, ‖f y‖ₑ ∂volume := by
      simp only [laverage_eq, eNorm_eq_self]; congr 1
      exact setLIntegral_congr_fun (measurableSet_dyadicCube k m) fun y hy ↦
        indicator_of_mem (hQU hy) _
    rwa [havg]
  calc t * volume U
      ≤ t * volume {x | t < dyadicMaximalFunction g x} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ ≤ ∫⁻ x, ‖g x‖ₑ := mul_volume_lt_dyadicMaximalFunction_le g t
    _ = ∫⁻ x in U, ‖f x‖ₑ := by
        simp only [eNorm_eq_self, g]
        exact lintegral_indicator
          (measurableSet_lt measurable_const (measurable_dyadicMaximalFunction f)) _

/-- If `∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞` for some `p ≥ 1`, then every positive strict superlevel set of
`dyadicMaximalFunction f` has finite Lebesgue measure. -/
theorem volume_setOf_lt_dyadicMaximalFunction_ne_top {f : (ι → ℝ) → F} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞) {t : ℝ≥0∞} (ht : t ≠ 0) :
    volume {x | t < dyadicMaximalFunction f x} ≠ ∞ := by
  by_cases ht_top : t = ∞
  · simp [ht_top]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsub : {x | t < dyadicMaximalFunction f x} ⊆
      {x | t ^ p < dyadicMaximalFunction (fun y ↦ ‖f y‖ₑ ^ p) x} := fun x hx ↦ by
    obtain ⟨k, m, hxm, hlt⟩ := lt_dyadicMaximalFunction_iff.1 hx
    refine lt_dyadicMaximalFunction_iff.2 ⟨k, m, hxm, ?_⟩
    simpa only [eNorm_eq_self] using
      (ENNReal.rpow_lt_rpow hlt hp0).trans_le (rpow_laverage_le_laverage_rpow hp)
  have hbound : t ^ p * volume {x | t < dyadicMaximalFunction f x} ≤ ∫⁻ x, ‖f x‖ₑ ^ p :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (by simpa only [eNorm_eq_self] using
        mul_volume_lt_dyadicMaximalFunction_le (fun y ↦ ‖f y‖ₑ ^ p) (t ^ p))
  have htp0 : t ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ht) ht_top).ne'
  intro htop
  rw [htop, ENNReal.mul_top htp0] at hbound
  exact hf (top_unique hbound)

/-- Every `f : (ι → ℝ) → F` admits a measurable minorant `v ≤ ‖f ·‖ₑ` with `M_d v = M_d f`. -/
theorem exists_measurable_le_dyadicMaximalFunction_eq (f : (ι → ℝ) → F) :
    ∃ v : (ι → ℝ) → ℝ≥0∞, Measurable v ∧ (∀ x, v x ≤ ‖f x‖ₑ) ∧
      dyadicMaximalFunction v = dyadicMaximalFunction f := by
  choose u hum hule hueq using fun q : ℤ × (ι → ℤ) ↦
    exists_measurable_le_lintegral_eq (volume.restrict (dyadicCube q.1 q.2)) (fun x ↦ ‖f x‖ₑ)
  refine ⟨fun x ↦ ⨆ q, u q x, Measurable.iSup hum, fun x ↦ iSup_le fun q ↦ hule q x, ?_⟩
  funext x; simp only [dyadicMaximalFunction_def, eNorm_eq_self, laverage_eq]; congr 1; ext k
  congr 1; exact le_antisymm (lintegral_mono fun y ↦ iSup_le fun q ↦ hule q y)
    ((hueq (k, dyadicIndex k x)).le.trans
      (lintegral_mono fun y ↦ le_iSup (fun q ↦ u q y) (k, dyadicIndex k x)))

/-- **Strong type `(p, p)` of the dyadic maximal function.** For `1 < p < ∞` and `f : (ι → ℝ) → F`,
`∫⁻ x, dyadicMaximalFunction f x ^ p ≤ ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p`. -/
theorem lintegral_dyadicMaximalFunction_rpow_le (f : (ι → ℝ) → F) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, dyadicMaximalFunction f x ^ p ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases htop : ∫⁻ x, ‖f x‖ₑ ^ p = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (div_pos hp0 (sub_pos.2 hp)))
      ENNReal.ofReal_ne_top).ne']; exact le_top
  obtain ⟨v, hvm, hvle, hvM⟩ := exists_measurable_le_dyadicMaximalFunction_eq f
  have hv_rpow : ∫⁻ x, v x ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p :=
    lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hvle x) hp0.le
  rw [← hvM]
  refine (lintegral_rpow_le_of_mul_meas_ofReal_lt_le_setLIntegral hp
    (measurable_dyadicMaximalFunction v).aemeasurable hvm.aemeasurable
    (fun t ht ↦ volume_setOf_lt_dyadicMaximalFunction_ne_top hp.le
      (by simpa only [eNorm_eq_self] using ne_top_of_le_ne_top htop hv_rpow)
      (ENNReal.ofReal_pos.2 ht).ne')
    (fun t _ ↦ by simpa only [eNorm_eq_self] using
      mul_volume_lt_dyadicMaximalFunction_le_setLIntegral v (ENNReal.ofReal t))).trans
    (mul_le_mul_of_nonneg_left hv_rpow zero_le)

/-- **Strong type `(2, 2)` of the dyadic maximal function.** For every `f : (ι → ℝ) → F`,
`∫⁻ x, dyadicMaximalFunction f x ^ 2 ≤ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem lintegral_dyadicMaximalFunction_sq_le (f : (ι → ℝ) → F) :
    ∫⁻ x, dyadicMaximalFunction f x ^ 2 ≤ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := lintegral_dyadicMaximalFunction_rpow_le f (p := 2) (by norm_num)
  have hc : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by rw [ENNReal.rpow_two]; norm_num
  simpa only [hc, ENNReal.rpow_two] using h

end TauCeti

