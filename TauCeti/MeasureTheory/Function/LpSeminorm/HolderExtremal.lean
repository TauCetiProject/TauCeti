/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.ENNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Extremal weights in Hölder's inequality, also for exponents below one

Let `f` be a function with `N = ‖f‖_p` finite, `0 < p < ∞`. The function `(‖f‖ₑ / N) ^ (p - 1)`
satisfies `∫ ‖f‖ₑ (‖f‖ₑ / N) ^ (p - 1) = N` when `N ≠ 0`
(`MeasureTheory.lintegral_enorm_mul_rpow_enorm_div_eLpNorm`). It is extremal in both ranges of `p`.

* For `1 ≤ p < ∞` and the conjugate exponent `q` it has `L^q` seminorm one. So `‖f‖_p` is attained
  as `∫ ‖f‖ₑ v` for some `v` in the unit ball of `L^q`
  (`MeasureTheory.exists_eLpNorm_le_one_lintegral_enorm_mul_eq`). This attains equality in Hölder's
  inequality `∫ ‖f‖ₑ v ≤ ‖f‖_p ‖v‖_q` (`MeasureTheory.lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm`).
* For `0 < p ≤ 1` and `1 / p = 1 + 1 / q` its reciprocal has `L^q` seminorm one. So `‖f‖_p` is
  attained as `∫ ‖f‖ₑ w⁻¹` for some `w` in the unit ball of `L^q`
  (`MeasureTheory.exists_eLpNorm_le_one_lintegral_enorm_mul_inv_eq`). This attains equality in the
  inequality `‖f‖_p ≤ (∫ ‖f‖ₑ w⁻¹) ‖w‖_q`
  (`MeasureTheory.eLpNorm_le_lintegral_enorm_mul_inv_mul`), which is Hölder's inequality for the
  exponents `1` and `q`.

No σ-finiteness is assumed. The functions `v` and `w` have values in `ℝ≥0∞`, and products and
inverses follow the conventions `0 * ∞ = 0`, `0⁻¹ = ∞` and `∞⁻¹ = 0`.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 2nd edition, Cambridge University
  Press, 1952, Theorem 189, p. 140.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II.
  Probabilistic Methods and Operator Theory*, Springer, 2017, §8.2.b, pp. 187–191.
-/

public section

open ENNReal

namespace MeasureTheory

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε]
  [ContinuousENorm ε] {f : α → ε} {p q : ℝ≥0∞}

/-- **Hölder's inequality** for the integral of a function against a weight with values in `ℝ≥0∞`:
`∫ ‖f‖ₑ v ≤ ‖f‖_p ‖v‖_q` for conjugate exponents `p` and `q`. For two functions with values in
normed groups see `TauCeti.lintegral_enorm_mul_enorm_le`. -/
theorem lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm [p.HolderConjugate q] {v : α → ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hv : AEMeasurable v μ) :
    ∫⁻ x, ‖f x‖ₑ * v x ∂μ ≤ eLpNorm f p μ * eLpNorm v q μ := by
  have hfv : AEStronglyMeasurable (fun x ↦ ‖f x‖ₑ * v x) μ :=
    (hf.eNorm.mul hv).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (p := p) (q := q) (r := 1) (μ := μ)
    (fun x y : ℝ≥0∞ ↦ x * y) 1 (fun _ _ ↦ hfv) hf.eNorm.aestronglyMeasurable
    hv.aestronglyMeasurable (.of_forall fun x ↦ by simp)
  simpa only [eLpNorm_one_eq_lintegral_eNorm hfv, eNorm_eq_self, one_mul, eLpNorm_eNorm _ hf]
    using h

/-- For `0 < p < ∞` and `N = ‖f‖_p` finite and nonzero, the function `(‖f‖ₑ / N) ^ (p - 1)`
integrates against `‖f‖ₑ` to `N`. The exponent `p - 1` may be negative. -/
theorem lintegral_enorm_mul_rpow_enorm_div_eLpNorm (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf0 : eLpNorm f p μ ≠ 0) (hf : eLpNorm f p μ ≠ ∞) :
    ∫⁻ x, ‖f x‖ₑ * (‖f x‖ₑ / eLpNorm f p μ) ^ (p.toReal - 1) ∂μ = eLpNorm f p μ := by
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hf
  have ht : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set N := eLpNorm f p μ
  have hNt : N ^ p.toReal ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hf0, hf]
  have hfin : ∀ᵐ x ∂μ, ‖f x‖ₑ < ∞ :=
    ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hf.lt_top).ae_enorm_lt_top hp0
  calc ∫⁻ x, ‖f x‖ₑ * (‖f x‖ₑ / N) ^ (p.toReal - 1) ∂μ
      = ∫⁻ x, N * (‖f x‖ₑ ^ p.toReal * (N ^ p.toReal)⁻¹) ∂μ := by
        refine lintegral_congr_ae (hfin.mono fun x hx ↦ ?_)
        have hu : ‖f x‖ₑ / N ≠ ∞ := ENNReal.div_ne_top hx.ne hf0
        have hpow : ‖f x‖ₑ / N * (‖f x‖ₑ / N) ^ (p.toReal - 1) = (‖f x‖ₑ / N) ^ p.toReal := by
          conv_lhs => rw [← ENNReal.rpow_one (‖f x‖ₑ / N), ← ENNReal.rpow_mul, one_mul]
          rw [← ENNReal.rpow_add_of_add_pos hu 1 (p.toReal - 1) (by simpa using ht),
            add_sub_cancel]
        calc ‖f x‖ₑ * (‖f x‖ₑ / N) ^ (p.toReal - 1)
            = N * (‖f x‖ₑ / N * (‖f x‖ₑ / N) ^ (p.toReal - 1)) := by
              rw [← mul_assoc, ENNReal.mul_div_cancel hf0 hf]
          _ = N * (‖f x‖ₑ ^ p.toReal * (N ^ p.toReal)⁻¹) := by
              rw [hpow, ENNReal.div_rpow_of_nonneg _ _ ht.le, div_eq_mul_inv]
    _ = N * (N ^ p.toReal * (N ^ p.toReal)⁻¹) := by
        rw [lintegral_const_mul' _ _ hf, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hNt),
          lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hfm]
    _ = N := by
        rw [ENNReal.mul_inv_cancel hNt (ENNReal.rpow_ne_top_of_nonneg ht.le hf), mul_one]

private theorem eLpNorm_one_top_le (μ : Measure α) : eLpNorm (fun _ : α ↦ (1 : ℝ≥0∞)) ∞ μ ≤ 1 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ hμ, eNorm_eq_self]

/-- The power `(‖f‖ₑ / ‖f‖_p) ^ r`, `0 < r`, has `L^q` seminorm one if `q r = p`. -/
private theorem eLpNorm_rpow_enorm_div_eLpNorm (hp0 : p ≠ 0) (hf0 : eLpNorm f p μ ≠ 0)
    (hf : eLpNorm f p μ ≠ ∞) {r : ℝ} (hr : 0 < r) (hqr : q * ENNReal.ofReal r = p) :
    eLpNorm (fun x ↦ (‖f x‖ₑ / eLpNorm f p μ) ^ r) q μ = 1 := by
  rw [eLpNorm_ennreal_rpow _ hr, hqr, eLpNorm_enorm_div_const hp0
    (aestronglyMeasurable_of_eLpNorm_ne_top hf), ENNReal.div_self hf0 hf, ENNReal.one_rpow]

/-- **Attainment in Hölder's inequality.** For `1 ≤ p < ∞` with conjugate exponent `q` and `‖f‖_p`
finite, some `v ≥ 0` in the unit ball of `L^q` has `∫ ‖f‖ₑ v = ‖f‖_p`. -/
theorem exists_eLpNorm_le_one_lintegral_enorm_mul_eq [hpq : p.HolderConjugate q] (hp : p ≠ ∞)
    (hf : eLpNorm f p μ ≠ ∞) :
    ∃ v : α → ℝ≥0∞, eLpNorm v q μ ≤ 1 ∧ ∫⁻ x, ‖f x‖ₑ * v x ∂μ = eLpNorm f p μ := by
  have hp0 : p ≠ 0 := HolderConjugate.ne_zero p q
  rcases eq_or_ne (eLpNorm f p μ) 0 with hf0 | hf0
  · exact ⟨0, by simp, by simp [hf0]⟩
  refine ⟨fun x ↦ (‖f x‖ₑ / eLpNorm f p μ) ^ (p.toReal - 1), ?_,
    lintegral_enorm_mul_rpow_enorm_div_eLpNorm hp0 hp hf0 hf⟩
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ∞ := (HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    simpa using eLpNorm_one_top_le μ
  have hp1' : 1 < p := (HolderConjugate.one_le p q).lt_of_ne' hp1
  have hr : 0 < p.toReal - 1 := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1'
  refine (eLpNorm_rpow_enorm_div_eLpNorm hp0 hf0 hf hr ?_).le
  have hq0 : q ≠ 0 := HolderConjugate.ne_zero q p
  have hq : q ≠ ∞ := (HolderConjugate.ne_top_iff_ne_one q p).2 hp1
  have hsub : p - 1 = q⁻¹ * p := by
    rw [← HolderConjugate.sub_one_mul_inv p q hp, mul_assoc, ENNReal.inv_mul_cancel hp0 hp, mul_one]
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_toReal hp, ENNReal.ofReal_one, hsub,
    ← mul_assoc, ENNReal.mul_inv_cancel hq0 hq, one_mul]

/-- **Attainment in Hölder's inequality below one.** For `0 < p ≤ 1`, `1 / p = 1 + 1 / q` and
`‖f‖_p` finite, some `w ≥ 0` in the unit ball of `L^q` has `∫ ‖f‖ₑ w⁻¹ = ‖f‖_p`. Here `p ≤ 1`
follows from the relation between the exponents. -/
theorem exists_eLpNorm_le_one_lintegral_enorm_mul_inv_eq [hpq : HolderTriple 1 q p] (hp0 : p ≠ 0)
    (hf : eLpNorm f p μ ≠ ∞) :
    ∃ w : α → ℝ≥0∞, eLpNorm w q μ ≤ 1 ∧ ∫⁻ x, ‖f x‖ₑ * (w x)⁻¹ ∂μ = eLpNorm f p μ := by
  have hp1 : p ≤ 1 := HolderTriple.le 1 q p
  have hp : p ≠ ∞ := (hp1.trans_lt ENNReal.one_lt_top).ne
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hf
  rcases eq_or_ne (eLpNorm f p μ) 0 with hf0 | hf0
  · -- Here `f = 0` almost everywhere and `0 * 0⁻¹ = 0`.
    refine ⟨0, by simp, ?_⟩
    have h : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = 0 := by
      rw [lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hfm, hf0,
        ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp)]
    rw [hf0]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(lintegral_eq_zero_iff' (hfm.eNorm.pow_const _)).1 h] with x hx
    have hx' : ‖f x‖ₑ = 0 := (ENNReal.rpow_eq_zero_iff_of_pos (ENNReal.toReal_pos hp0 hp)).1 hx
    simp [hx']
  refine ⟨fun x ↦ (‖f x‖ₑ / eLpNorm f p μ) ^ (1 - p.toReal), ?_, ?_⟩
  · rcases eq_or_ne p 1 with rfl | hp1'
    · obtain rfl : q = ∞ := (HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
      simpa using eLpNorm_one_top_le μ
    have hr : 0 < 1 - p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal hp ENNReal.one_ne_top).2 (hp1.lt_of_ne hp1')
    refine (eLpNorm_rpow_enorm_div_eLpNorm hp0 hf0 hf hr ?_).le
    have hinv : p⁻¹ = 1 + q⁻¹ := by simpa using HolderTriple.inv_eq 1 q p
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hp0 (by simpa using hinv)
    have hq : q ≠ ∞ := by
      rintro rfl
      exact hp1' (by simpa using hinv)
    have hsub : 1 - p = p * q⁻¹ := ENNReal.sub_eq_of_eq_add hp <| by
      rw [← ENNReal.mul_inv_cancel hp0 hp, hinv]
      ring
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp, ENNReal.ofReal_one,
      hsub, mul_left_comm, ENNReal.mul_inv_cancel hq0 hq, mul_one]
  · simp only [← ENNReal.rpow_neg, neg_sub]
    exact lintegral_enorm_mul_rpow_enorm_div_eLpNorm hp0 hp hf0 hf

/-- **Hölder's inequality below one.** For `1 / p = 1 + 1 / q` and a weight `w` in `L^q` with
`∫ ‖f‖ₑ w⁻¹` finite, `‖f‖_p ≤ (∫ ‖f‖ₑ w⁻¹) ‖w‖_q`. Finiteness of the integral makes `f` vanish
almost everywhere on the zero set of `w`. -/
theorem eLpNorm_le_lintegral_enorm_mul_inv_mul [hpq : HolderTriple 1 q p] {w : α → ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hw : eLpNorm w q μ ≠ ∞)
    (hfw : ∫⁻ x, ‖f x‖ₑ * (w x)⁻¹ ∂μ ≠ ∞) :
    eLpNorm f p μ ≤ (∫⁻ x, ‖f x‖ₑ * (w x)⁻¹ ∂μ) * eLpNorm w q μ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · obtain rfl : p = 0 := HolderTriple.unique 1 0 p 0
    simp [hf]
  have hwm : AEMeasurable w μ := (aestronglyMeasurable_of_eLpNorm_ne_top hw).aemeasurable
  have hm : AEMeasurable (fun x ↦ ‖f x‖ₑ * (w x)⁻¹) μ := hf.eNorm.mul hwm.inv
  -- Almost everywhere, `‖f‖ₑ = (‖f‖ₑ w⁻¹) w`.
  have hfac : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖f x‖ₑ * (w x)⁻¹ * w x := by
    filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top hq0 hw, ae_lt_top' hm hfw] with x hx hfx
    rcases eq_or_ne (w x) 0 with h0 | h0
    · have : ‖f x‖ₑ = 0 := by
        by_contra hne
        simp [h0, ENNReal.mul_top hne] at hfx
      simp [this]
    · rw [mul_assoc, ENNReal.inv_mul_cancel h0 hx.ne, mul_one]
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (p := 1) (q := q) (r := p) (μ := μ)
    (fun x y : ℝ≥0∞ ↦ x * y) 1 (fun _ _ ↦ (hm.mul hwm).aestronglyMeasurable)
    hm.aestronglyMeasurable hwm.aestronglyMeasurable (.of_forall fun x ↦ by simp)
  rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable, one_mul] at h
  refine le_trans (eLpNorm_mono_eNorm_ae hf (hfac.mono fun x hx ↦ ?_)) h
  rw [eNorm_eq_self]
  exact hx.le

end MeasureTheory
