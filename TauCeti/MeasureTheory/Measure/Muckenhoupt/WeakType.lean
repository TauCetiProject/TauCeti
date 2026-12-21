/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic

/-!
# Weak-type maximal inequalities and necessity of `A_p`

This file proves the weighted weak-type `(p, p)` and `(1, 1)` maximal inequalities for
Muckenhoupt `A_p` and `A₁` weights, together with the necessity of the `A_p` condition from
weak-type or strong-type `(p, p)` boundedness of the uncentred Hardy–Littlewood maximal
operator `M_u`.

## Main results

* `TauCeti.IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le`: the weighted
  weak-type `(p, p)` bound for `M_u` with `A_p` weights, with constant `D^{2p} [w]_{A_p}`.
* `TauCeti.IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le`: the weighted
  weak-type `(1, 1)` bound for `M_u` with `A₁` weights, with constant `D² [w]_{A₁}`.
* `TauCeti.muckenhouptApConst_le_of_weakType`: if `M_u` is weak-type `(p, p)` with constant
  `C` for `μ.withDensity w`, then `[w]_{A_p} ≤ C`.
* `TauCeti.muckenhouptApConst_le_of_strongType`: if `M_u` is strong-type `(p, p)` with
  constant `C` for `μ.withDensity w`, then `[w]_{A_p} ≤ C`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
* J. Duoandikoetxea, *Fourier Analysis*, AMS GSM 29, 2001, Chapter 7.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section WeakType

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm F] {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}

/-- Helper: integrating an indicator supported on `B(x, r)` over a larger ball `B(x, r')`
reduces to integrating over `B(x, r)`. -/
private lemma setLIntegral_ball_indicator_of_le {x : X} {r r' : ℝ} (hrr' : r ≤ r')
    (g : X → ℝ≥0∞) :
    ∫⁻ z in ball x r', (ball x r).indicator g z ∂μ = ∫⁻ z in ball x r, g z ∂μ := by
  rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.2 (ball_subset_ball hrr')]

/-- Helper: transferring a lower bound `t ≤ ⨍_B ‖f‖ₑ` to `4B` for a doubling measure. -/
private lemma le_mul_setLAverage_four_mul [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    (f : X → F) {x : X} {r : ℝ} {t : ℝ≥0∞} (ht : t < ⨍⁻ z in ball x r, ‖f z‖ₑ ∂μ) :
    t ≤ (D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball x (4 * r), (ball x r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ := by
  have hpos_b : 0 < μ (ball x r) := measure_pos_of_lt_setLAverage ht
  have hr : 0 < r := radius_pos_of_measure_ball_pos hpos_b
  have hfin4 : μ (ball x (4 * r)) ≠ ∞ := hD.measure_ball_ne_top x (4 * r)
  have hdoub4 : μ (ball x (4 * r)) ≤ (D : ℝ≥0∞) ^ 2 * μ (ball x r) := by
    rw [show (4 : ℝ) * r = 2 ^ 2 * r by ring]
    exact_mod_cast hD.measure_ball_two_pow_mul_le x r 2
  have hpos4 : μ (ball x (4 * r)) ≠ 0 :=
    (hpos_b.trans_le (measure_mono (ball_subset_ball (by linarith)))).ne'
  have hinv : (μ (ball x r))⁻¹ ≤ (D : ℝ≥0∞) ^ 2 * (μ (ball x (4 * r)))⁻¹ := by
    rw [mul_comm, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hpos4) (.inl hfin4),
      ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff_le_mul (.inl hpos_b.ne')
        (.inl (ne_top_of_le_ne_top hfin4 (measure_mono (ball_subset_ball (by linarith)))))]
    exact hdoub4
  have h1 := ht.le
  rw [setLAverage_eq] at h1 ⊢
  rw [setLIntegral_ball_indicator_of_le (by linarith)]
  refine h1.trans ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
  exact mul_le_mul_left hinv _

/-- **Weighted weak-type `(p, p)` inequality for `M_u` with `A_p` weights:** if `μ` is locally
finite and doubling with constant `D`, and `w ∈ A_p` (`1 < p`), then for every `f` with
`AEMeasurable (fun x ↦ ‖f x‖ₑ) μ` and every `t : ℝ≥0∞`,
`t ^ p * w({M_u f > t}) ≤ D ^ (2 * p) * [w]_{A_p} * ∫ ‖f‖ₑ ^ p * w dμ`. -/
theorem IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w)
    {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ (2 * p) * muckenhouptApConst μ p w * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  rcases eq_or_ne t 0 with rfl | _ht0
  · simp [ENNReal.zero_rpow_of_pos hp0]
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound (μ := μ) f t
    (fun y r ht ↦ ?_) (fun y r ht ↦ ?_)
  · have hr : 0 < r := radius_pos_of_measure_ball_pos (measure_pos_of_lt_setLAverage ht)
    have havg4 := le_mul_setLAverage_four_mul hD f ht
    have hAp4 := hw.measure_mul_rpow_setLAverage_le
      (f := (ball y r).indicator fun z ↦ ‖f z‖ₑ) (hf.indicator measurableSet_ball) y
      (mul_pos (by norm_num) hr) (hD.measure_ball_ne_top y (4 * r))
    have hrhs4 : ∫⁻ z in ball y (4 * r), ((ball y r).indicator (fun z ↦ ‖f z‖ₑ) z) ^ p * w z ∂μ =
        ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by
      have hfun : (fun z ↦ ((ball y r).indicator (fun z ↦ ‖f z‖ₑ) z) ^ p * w z) =
          (ball y r).indicator (fun z ↦ ‖f z‖ₑ ^ p * w z) := by
        ext z; by_cases hz : z ∈ ball y r <;> simp [hz, ENNReal.zero_rpow_of_pos hp0]
      rw [hfun, setLIntegral_ball_indicator_of_le (by linarith)]
    rw [hrhs4] at hAp4
    have hpow := ENNReal.rpow_le_rpow havg4 hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      Nat.cast_ofNat] at hpow
    calc t ^ p * (μ.withDensity w) (ball y (4 * r))
        ≤ ((D : ℝ≥0∞) ^ (2 * p) *
            (⨍⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) ^ p) *
            (μ.withDensity w) (ball y (4 * r)) := by gcongr
      _ = (D : ℝ≥0∞) ^ (2 * p) * ((μ.withDensity w) (ball y (4 * r)) *
            (⨍⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) ^ p) := by ring
      _ ≤ (D : ℝ≥0∞) ^ (2 * p) *
            (muckenhouptApConst μ p w * ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ) := by gcongr
      _ = (D : ℝ≥0∞) ^ (2 * p) * muckenhouptApConst μ p w *
            ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by ring
  · have hpos := measure_pos_of_lt_setLAverage ht
    have hr : 0 < r := radius_pos_of_measure_ball_pos hpos
    exact (hw.withDensity_ball_pos y hpos.ne').trans_le
      (measure_mono (ball_subset_ball (by linarith)))

/-- **Weighted weak-type `(1, 1)` inequality for `M_u` with `A₁` weights:** if `μ` is locally
finite and doubling with constant `D`, and `w ∈ A₁`, then for every `f` and every `t`,
`t * w({M_u f > t}) ≤ D ^ 2 * [w]_{A₁} * ∫ ‖f‖ₑ * w dμ`. -/
theorem IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptA1 μ w) (f : X → F) (t : ℝ≥0∞) :
    t * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ 2 * muckenhouptA1Const μ w * ∫⁻ x, ‖f x‖ₑ * w x ∂μ := by
  rcases eq_or_ne t 0 with rfl | _ht0
  · simp
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound (μ := μ) f t
    (fun y r ht ↦ ?_) (fun y r ht ↦ ?_)
  · have hr : 0 < r := radius_pos_of_measure_ball_pos (measure_pos_of_lt_setLAverage ht)
    have havg4 := le_mul_setLAverage_four_mul hD f ht
    have hA1 := hw.measure_mul_setLAverage_le ((ball y r).indicator fun z ↦ ‖f z‖ₑ) y
      (hD.measure_ball_ne_top y (4 * r))
    have hrhs4 : ∫⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z ∂μ =
        ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by
      have hfun : (fun z ↦ (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z) =
          (ball y r).indicator (fun z ↦ ‖f z‖ₑ * w z) := by
        ext z; by_cases hz : z ∈ ball y r <;> simp [hz]
      rw [hfun, setLIntegral_ball_indicator_of_le (by linarith)]
    rw [hrhs4] at hA1
    calc t * (μ.withDensity w) (ball y (4 * r))
        ≤ ((D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball y (4 * r),
            (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) *
            (μ.withDensity w) (ball y (4 * r)) := by gcongr
      _ = (D : ℝ≥0∞) ^ 2 * ((μ.withDensity w) (ball y (4 * r)) *
            ⨍⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) := by ring
      _ ≤ (D : ℝ≥0∞) ^ 2 * (muckenhouptA1Const μ w * ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ) := by
          gcongr
      _ = (D : ℝ≥0∞) ^ 2 * muckenhouptA1Const μ w * ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by ring
  · have hpos := measure_pos_of_lt_setLAverage ht
    have hr : 0 < r := radius_pos_of_measure_ball_pos hpos
    exact ((hw.isMuckenhouptAp one_lt_two).withDensity_ball_pos y hpos.ne').trans_le
      (measure_mono (ball_subset_ball (by linarith)))

/-- Helper: `((w + ε) ^ (-(p - 1)⁻¹)) ^ p * w ≤ (w + ε) ^ (-(p - 1)⁻¹)` for `1 < p` and `ε ≠ 0`. -/
private lemma rpow_add_mul_le {p : ℝ} (hp : 1 < p) {a ε : ℝ≥0∞} (hε0 : ε ≠ 0) :
    ((a + ε) ^ (-(p - 1)⁻¹)) ^ p * a ≤ (a + ε) ^ (-(p - 1)⁻¹) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hneg : -(p - 1)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hp1)
  calc ((a + ε) ^ (-(p - 1)⁻¹)) ^ p * a
      ≤ ((a + ε) ^ (-(p - 1)⁻¹)) ^ p * (a + ε) := by gcongr; exact le_self_add
    _ = (a + ε) ^ (-(p - 1)⁻¹ * p) * (a + ε) ^ (1 : ℝ) := by
        rw [← ENNReal.rpow_mul, ENNReal.rpow_one]
    _ = (a + ε) ^ (-(p - 1)⁻¹) := by
        rcases eq_or_ne (a + ε) ∞ with htop | htop
        · have hpos_exp : (0 : ℝ) < (p - 1)⁻¹ * p := by positivity
          simp [htop, ENNReal.top_rpow_of_neg hneg, hpos_exp]
        · rw [← ENNReal.rpow_add _ _ (by simp [hε0]) htop]
          congr 1; field_simp [hp1.ne']; ring

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
/-- Helper: the average of `(w + ε) ^ (-r)` on any set is finite when `ε ≠ 0` and `0 ≤ r`. -/
private lemma setLAverage_add_rpow_ne_top {s : Set X} {ε : ℝ≥0∞} (hε0 : ε ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) : (⨍⁻ z in s, (w z + ε) ^ (-r) ∂μ) ≠ ∞ := by
  have hε_pow : ε ^ (-r) ≠ ∞ := by
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos_of_nonneg hε0.bot_lt hr).ne'
  refine ne_top_of_le_ne_top hε_pow ?_
  exact (laverage_mono_ae (.of_forall fun _ ↦
    ENNReal.rpow_le_rpow_of_nonpos le_add_self (neg_nonpos.2 hr))).trans (laverage_const_le _)

/-- Perturbed single-ball step for `TauCeti.muckenhouptApConst_le_of_weakType`: testing weak
type `(p, p)` on `1_B * (w + ε)^{-(p - 1)⁻¹}` bounds the `ε`-regularized `A_p` product by `C`. -/
private lemma ball_add_le_of_weakType (hp : 1 < p) (hw : AEMeasurable w μ)
    {x : X} {r : ℝ} (hB0 : μ (ball x r) ≠ 0) (hBfin : μ (ball x r) ≠ ∞) {C ε : ℝ≥0∞}
    (hε0 : ε ≠ 0)
    (hweak : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ → ∀ t : ℝ≥0∞,
      t ^ p * (μ.withDensity w) {z | t < uncenteredMaximalFunction μ f z} ≤
        C * ∫⁻ z, f z ^ p * w z ∂μ) :
    (⨍⁻ z in ball x r, w z ∂μ) *
      (⨍⁻ z in ball x r, (w z + ε) ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≤ C := by
  have hp0 : 0 < p := one_pos.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  set B := ball x r
  set g : X → ℝ≥0∞ := fun z ↦ (w z + ε) ^ (-(p - 1)⁻¹)
  set f : X → ℝ≥0∞ := B.indicator g
  have hf : AEMeasurable f μ :=
    ((hw.add aemeasurable_const).pow_const _).indicator measurableSet_ball
  set a := ⨍⁻ z in B, g z ∂μ
  have ha_eq : ⨍⁻ z in B, f z ∂μ = a :=
    laverage_congr (ae_restrict_mem measurableSet_ball |>.mono fun z hz ↦ indicator_of_mem hz g)
  -- For every `t < a`, `B ⊆ {t < M_u f}`, so weak type gives `t ^ p * w(B) ≤ C * ∫_B g`.
  have hweak_t (t : ℝ≥0∞) (ht : t < a) :
      t ^ p * (μ.withDensity w) B ≤ C * ∫⁻ z in B, g z ∂μ := by
    have hsub : B ⊆ {y | t < uncenteredMaximalFunction μ f y} := fun y hy ↦ by
      refine ht.trans_le ?_
      rw [← ha_eq]
      simpa only [eNorm_eq_self] using setLAverage_le_uncenteredMaximalFunction μ f hy
    calc t ^ p * (μ.withDensity w) B
        ≤ t ^ p * (μ.withDensity w) {y | t < uncenteredMaximalFunction μ f y} := by gcongr
      _ ≤ C * ∫⁻ y, f y ^ p * w y ∂μ := hweak f hf t
      _ = C * ∫⁻ y in B, g y ^ p * w y ∂μ := by
          congr 1
          have hfun : (fun y ↦ f y ^ p * w y) = B.indicator (fun y ↦ g y ^ p * w y) := by
            ext y; by_cases hy : y ∈ B <;> simp [f, hy, ENNReal.zero_rpow_of_pos hp0]
          rw [hfun, lintegral_indicator measurableSet_ball]
      _ ≤ C * ∫⁻ y in B, g y ∂μ := by gcongr with y; exact rpow_add_mul_le hp hε0
  -- Take `iSup_{t < a}` to get `a ^ p * w(B) ≤ C * ∫_B g`, then cancel `μ(B) * a`.
  have hweak_a : a ^ p * (μ.withDensity w) B ≤ C * ∫⁻ z in B, g z ∂μ := by
    rw [ENNReal.rpow_eq_iSup_lt a hp0, ENNReal.iSup_mul]
    exact iSup_le fun t ↦ by rw [ENNReal.iSup_mul]; exact iSup_le fun ht ↦ hweak_t t ht
  rcases eq_or_ne a 0 with ha0 | ha0
  · simp [ha0, ENNReal.zero_rpow_of_pos hp1]
  have ha_ne_top : a ≠ ∞ := setLAverage_add_rpow_ne_top hε0 hinv.le
  rw [withDensity_apply w measurableSet_ball, ← measure_mul_setLAverage _ hBfin,
    ← measure_mul_setLAverage _ hBfin, ENNReal.rpow_eq_mul_rpow_sub_one a hp] at hweak_a
  have h_lhs : (μ B * a) * ((⨍⁻ z in B, w z ∂μ) * a ^ (p - 1)) ≤ (μ B * a) * C := by
    calc (μ B * a) * ((⨍⁻ z in B, w z ∂μ) * a ^ (p - 1))
        = a * a ^ (p - 1) * (μ B * ⨍⁻ z in B, w z ∂μ) := by ring
      _ ≤ C * (μ B * a) := hweak_a
      _ = (μ B * a) * C := by ring
  exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero hB0 ha0)
    (ENNReal.mul_ne_top hBfin ha_ne_top)).1 h_lhs

/-- **Necessity of `A_p` for weak type `(p, p)`:** if `M_u` satisfies the weighted weak-type
`(p, p)` inequality with constant `C` for all a.e. measurable nonnegative functions, then
`[w]_{A_p} ≤ C`. -/
theorem muckenhouptApConst_le_of_weakType (hp : 1 < p) (hw : AEMeasurable w μ) {C : ℝ≥0∞}
    (hweak : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ → ∀ t : ℝ≥0∞,
      t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
        C * ∫⁻ x, f x ^ p * w x ∂μ) :
    muckenhouptApConst μ p w ≤ C := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  refine muckenhouptApConst_le fun x r _ ↦ ?_
  set B := ball x r
  rcases eq_or_ne (μ B) ∞ with hBfin | hBfin
  · simp [setLAverage_eq, hBfin]
  rcases eq_or_ne (μ B) 0 with hB0 | hB0
  · simp [Measure.restrict_eq_zero.2 hB0, ENNReal.zero_rpow_of_pos hp1]
  have hmono : Monotone fun n : ℕ ↦ fun z ↦ (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹) :=
    fun _ _ hmn z ↦ ENNReal.rpow_le_rpow_of_nonpos
      (add_le_add_right (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)) _)
      (neg_nonpos.2 hinv.le)
  have hsup_pt (z : X) :
      (⨆ n : ℕ, (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹)) = w z ^ (-(p - 1)⁻¹) := by
    refine le_antisymm (iSup_le fun _ ↦
      ENNReal.rpow_le_rpow_of_nonpos le_self_add (neg_nonpos.2 hinv.le)) ?_
    have hinv0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.inv_top] using
        (continuous_inv.tendsto (∞ : ℝ≥0∞)).comp
          (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1))
    have h1 : Tendsto (fun n : ℕ ↦ w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 (w z)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv0
    exact le_of_tendsto ((ENNReal.continuous_rpow_const.tendsto _).comp h1)
      (Eventually.of_forall fun n ↦ le_iSup
        (fun k : ℕ ↦ (w z + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹)) n)
  have havg_sup : ⨍⁻ z in B, w z ^ (-(p - 1)⁻¹) ∂μ =
      ⨆ n : ℕ, ⨍⁻ z in B, (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹) ∂μ := by
    simp only [setLAverage_eq]
    rw [← ENNReal.iSup_div]
    congr 1
    rw [show (fun z ↦ w z ^ (-(p - 1)⁻¹)) =
        fun z ↦ ⨆ n : ℕ, (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹) from
      funext fun z ↦ (hsup_pt z).symm]
    exact lintegral_iSup' (f := fun n z ↦ (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹))
      (fun n ↦ (hw.restrict.add aemeasurable_const).pow_const _)
      (.of_forall fun z m n hmn ↦ hmono hmn z)
  rw [havg_sup, ENNReal.iSup_rpow_of_pos hp1, ENNReal.mul_iSup]
  exact iSup_le fun _ ↦ ball_add_le_of_weakType hp hw hB0 hBfin
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) hweak

/-- **Muckenhoupt's theorem (necessity):** if `M_u` satisfies the weighted strong-type `(p, p)`
bound with constant `C` for all a.e. measurable nonnegative functions, then `[w]_{A_p} ≤ C`. -/
theorem muckenhouptApConst_le_of_strongType (hp : 1 < p) (hw : AEMeasurable w μ) {C : ℝ≥0∞}
    (hstrong : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
        C * ∫⁻ x, f x ^ p * w x ∂μ) :
    muckenhouptApConst μ p w ≤ C := by
  have hp0 : 0 < p := one_pos.trans hp
  refine muckenhouptApConst_le_of_weakType hp hw fun f hf t ↦ ?_
  calc t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x}
      ≤ t ^ p * (μ.withDensity w) {x | t ^ p ≤ uncenteredMaximalFunction μ f x ^ p} := by
        gcongr
        exact fun hx ↦ ENNReal.rpow_le_rpow hx.le hp0.le
    _ ≤ ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) :=
        mul_meas_ge_le_lintegral₀
          ((measurable_uncenteredMaximalFunction μ f).pow_const p).aemeasurable _
    _ ≤ C * ∫⁻ x, f x ^ p * w x ∂μ := hstrong f hf

end WeakType

end TauCeti
