/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weak-type maximal inequalities for Muckenhoupt weights

This file proves the weighted weak-type `(p, p)` and `(1, 1)` maximal inequalities for
Muckenhoupt `A_p` and `A₁` weights, together with the necessity of the `A_p` condition from
weak-type `(p, p)` boundedness of the uncentred Hardy–Littlewood maximal operator `M_u`.

## Main results

* `TauCeti.IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le`: the weighted
  weak-type `(p, p)` bound for `M_u` with `A_p` weights, with constant `D^{2p} [w]_{A_p}`.
* `TauCeti.IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le`: the weighted
  weak-type `(1, 1)` bound for `M_u` with `A₁` weights, with constant `D² [w]_{A₁}`.
* `TauCeti.muckenhouptApConst_le_of_weakType`: if `M_u` is weak-type `(p, p)` with constant
  `C` for `μ.withDensity w`, then `[w]_{A_p} ≤ C`.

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

omit [OpensMeasurableSpace X] in
/-- Helper: a ball with positive measure has positive radius. -/
private lemma radius_pos_of_measure_ball_pos {x : X} {r : ℝ} (h : 0 < μ (ball x r)) : 0 < r := by
  by_contra hle
  simp only [not_lt] at hle
  simp [ball_eq_empty.2 hle] at h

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
  rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.2 (ball_subset_ball (by linarith))]
  refine h1.trans ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
  exact mul_le_mul_left hinv _

/-- Shared Vitali covering engine for weighted weak-type bounds: if every ball `B = B(y, r)`
where `t < ⨍_B ‖f‖ₑ` satisfies `s * ν(4B) ≤ K * ∫_B g` and `ν(4B) > 0`, then
`s * ν({M_u f > t}) ≤ K * ∫ g`. -/
private lemma mul_meas_ball_radius_le_of_ball_bound
    {ν : Measure X} {g : X → ℝ≥0∞} {f : X → F} {s t K : ℝ≥0∞} (hs0 : s ≠ 0) (R : ℝ)
    (hball : ∀ y r, t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ →
      s * ν (ball y (4 * r)) ≤ K * ∫⁻ z in ball y r, g z ∂μ)
    (hνpos : ∀ y r, 0 < μ (ball y r) → 0 < ν (ball y (4 * r))) :
    s * ν {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} ≤
      K * ∫⁻ x, g x ∂μ := by
  set B : X × ℝ → Set X := fun p ↦ ball p.1 p.2
  set T : Set (X × ℝ) := {p | p.2 ≤ R ∧ t < ⨍⁻ z in ball p.1 p.2, ‖f z‖ₑ ∂μ}
  have hne (p : X × ℝ) (hp : p ∈ T) : (B p).Nonempty :=
    nonempty_of_measure_ne_zero (measure_pos_of_lt_setLAverage hp.2).ne'
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B T
    (fun p ↦ p.2) (3 / 2) (by norm_num) (fun p hp ↦ (nonempty_ball.1 (hne p hp)).le) R
    (fun p hp ↦ hp.1) hne
  have hsub : {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} ⊆
      ⋃ b ∈ u, ball b.1 (4 * b.2) := by
    rintro x ⟨y, r, hr, hx, ht⟩
    obtain ⟨b, hb, ⟨z, hz₁, hz₂⟩, hδ⟩ := hcov (y, r) ⟨hr, ht⟩
    refine mem_biUnion hb (mem_ball.2 ?_)
    simp only [B, mem_ball] at hx hz₁ hz₂ hδ
    linarith [dist_triangle4 x y z b.1, dist_comm y z]
  have hsum : s * ∑' b : u, ν (ball b.val.1 (4 * b.val.2)) ≤ K * ∫⁻ x, g x ∂μ := by
    rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
    refine iSup_le fun S ↦ ?_
    rw [Finset.mul_sum]
    calc ∑ b ∈ S, s * ν (ball b.val.1 (4 * b.val.2))
        ≤ ∑ b ∈ S, K * ∫⁻ z in B b, g z ∂μ :=
          Finset.sum_le_sum fun b _ ↦ hball b.val.1 b.val.2 (huT b.property).2
      _ = K * ∫⁻ z in ⋃ b ∈ S, B b, g z ∂μ := by
          rw [← Finset.mul_sum, lintegral_biUnion_finset (t := fun b : u ↦ B b)
            (fun b _ c _ hbc ↦ hdisj b.property c.property (Subtype.coe_injective.ne hbc))
            (fun _ _ ↦ measurableSet_ball)]
      _ ≤ K * ∫⁻ x, g x ∂μ := by gcongr; exact Measure.restrict_le_self
  rcases eq_or_ne (K * ∫⁻ x, g x ∂μ) ∞ with htop | hfin
  · rw [htop]; exact le_top
  have hfin_sum : ∑' b : u, ν (ball b.val.1 (4 * b.val.2)) ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.mul_top hs0] at hsum; exact hfin (top_unique hsum)
  have hu_count : u.Countable := by
    have hc := Summable.countable_support_ennreal hfin_sum
    have hsupp : Function.support (fun b : u ↦ ν (ball b.val.1 (4 * b.val.2))) = univ := by
      ext ⟨b, hb⟩
      simpa [Function.mem_support] using
        (hνpos b.1 b.2 (measure_pos_of_lt_setLAverage (huT hb).2)).ne'
    rw [hsupp] at hc
    exact countable_coe_iff.1 (countable_univ_iff.1 hc)
  exact ((mul_le_mul_right ((measure_mono hsub).trans (measure_biUnion_le _ hu_count _)) s)).trans
    hsum

private lemma mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound
    {ν : Measure X} {g : X → ℝ≥0∞} {f : X → F} {s t K : ℝ≥0∞} (hs0 : s ≠ 0)
    (hball : ∀ y r, t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ →
      s * ν (ball y (4 * r)) ≤ K * ∫⁻ z in ball y r, g z ∂μ)
    (hνpos : ∀ y r, 0 < μ (ball y r) → 0 < ν (ball y (4 * r))) :
    s * ν {x | t < uncenteredMaximalFunction μ f x} ≤ K * ∫⁻ x, g x ∂μ := by
  have hU : {x | t < uncenteredMaximalFunction μ f x} =
      ⋃ n : ℕ, {x | ∃ y, ∃ r : ℝ, r ≤ n ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, r, hx, ht⟩ := lt_uncenteredMaximalFunction_iff.1 hx
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact mem_iUnion.2 ⟨n, y, r, hn, hx, ht⟩
    · obtain ⟨-, y, r, -, hx, ht⟩ := mem_iUnion.1 hx
      exact lt_uncenteredMaximalFunction_iff.2 ⟨y, r, hx, ht⟩
  have hmono : Monotone fun n : ℕ ↦
      {x | ∃ y, ∃ r : ℝ, r ≤ n ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} :=
    fun m n hmn x ⟨y, r, hr, hx, ht⟩ ↦ ⟨y, r, hr.trans (by exact_mod_cast hmn), hx, ht⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ mul_meas_ball_radius_le_of_ball_bound hs0 n hball hνpos

/-- **Weighted weak-type `(p, p)` inequality for `M_u`:** if `μ` is locally finite and doubling
with constant `D`, and `w ∈ A_p`, then for every `f` with `‖f‖ₑ` a.e. measurable and every
`t : ℝ≥0∞`,
`t ^ p * w({M_u f > t}) ≤ D ^ (2 * p) * [w]_{A_p} * ∫ ‖f‖ₑ ^ p * w dμ`. -/
theorem IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w)
    {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ (2 * p) * muckenhouptApConst μ p w * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [ENNReal.zero_rpow_of_pos hp0]
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound (μ := μ)
    (ENNReal.rpow_pos_of_nonneg ht0.bot_lt hp0.le).ne'
    (fun y r ht ↦ ?_) (fun y r hpos ↦ ?_)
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
      rw [hfun, lintegral_indicator measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.2 (ball_subset_ball (by linarith))]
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
  · have hr : 0 < r := radius_pos_of_measure_ball_pos hpos
    exact (hw.withDensity_ball_pos y hpos.ne').trans_le
      (measure_mono (ball_subset_ball (by linarith)))

/-- **Weighted weak-type `(1, 1)` inequality for `M_u` with `A₁` weights:** if `μ` is locally
finite and doubling with constant `D`, and `w ∈ A₁`, then for every `f` and every `t`,
`t * w({M_u f > t}) ≤ D ^ 2 * [w]_{A₁} * ∫ ‖f‖ₑ * w dμ`. -/
theorem IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptA1 μ w) (f : X → F) (t : ℝ≥0∞) :
    t * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ 2 * muckenhouptA1Const μ w * ∫⁻ x, ‖f x‖ₑ * w x ∂μ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound (μ := μ) ht0
    (fun y r ht ↦ ?_) (fun y r hpos ↦ ?_)
  · have hr : 0 < r := radius_pos_of_measure_ball_pos (measure_pos_of_lt_setLAverage ht)
    have havg4 := le_mul_setLAverage_four_mul hD f ht
    have hA1 := hw.measure_mul_setLAverage_le ((ball y r).indicator fun z ↦ ‖f z‖ₑ) y
      (hD.measure_ball_ne_top y (4 * r))
    have hrhs4 : ∫⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z ∂μ =
        ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by
      have hfun : (fun z ↦ (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z) =
          (ball y r).indicator (fun z ↦ ‖f z‖ₑ * w z) := by
        ext z; by_cases hz : z ∈ ball y r <;> simp [hz]
      rw [hfun, lintegral_indicator measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.2 (ball_subset_ball (by linarith))]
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
  · have hr : 0 < r := radius_pos_of_measure_ball_pos hpos
    exact ((hw.isMuckenhouptAp one_lt_two).withDensity_ball_pos y hpos.ne').trans_le
      (measure_mono (ball_subset_ball (by linarith)))

/-- Helper: `a ^ p = ⨆ t < a, t ^ p` in `ℝ≥0∞` for `p > 0`. -/
private lemma rpow_eq_iSup_lt (a : ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) :
    a ^ p = ⨆ (t : ℝ≥0∞) (_ : t < a), t ^ p := by
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦ ENNReal.rpow_le_rpow ht.le hp0.le)
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hlt : b ^ p⁻¹ < a := by
    have := ENNReal.rpow_lt_rpow hb (inv_pos.2 hp0)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one] at this
  have heq : (b ^ p⁻¹) ^ p = b := by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  exact heq.ge.trans (le_iSup₂ (f := fun t (_ : t < a) ↦ t ^ p) (b ^ p⁻¹) hlt)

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
  calc ⨍⁻ z in s, (w z + ε) ^ (-r) ∂μ ≤ ⨍⁻ _ in s, ε ^ (-r) ∂μ :=
        laverage_mono_ae (.of_forall fun z ↦ by
          dsimp only
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow le_add_self hr))
    _ ≤ ε ^ (-r) := by
        rw [laverage_eq, lintegral_const, mul_comm, mul_div_assoc]; exact ENNReal.mul_div_le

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
    rw [rpow_eq_iSup_lt a hp0, ENNReal.iSup_mul]
    exact iSup_le fun t ↦ by rw [ENNReal.iSup_mul]; exact iSup_le fun ht ↦ hweak_t t ht
  rcases eq_or_ne a 0 with ha0 | ha0
  · simp [ha0, ENNReal.zero_rpow_of_pos hp1]
  have ha_ne_top : a ≠ ∞ := setLAverage_add_rpow_ne_top hε0 hinv.le
  have ha_rpow : a ^ p = a * a ^ (p - 1) := by
    have h1 : p = 1 + (p - 1) := by ring
    conv_lhs => rw [h1, ENNReal.rpow_add_of_nonneg (x := a) (y := 1) (z := p - 1)
      zero_le_one hp1.le, ENNReal.rpow_one]
  rw [withDensity_apply w measurableSet_ball, ← measure_mul_setLAverage _ hBfin,
    ← measure_mul_setLAverage _ hBfin, ha_rpow] at hweak_a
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
theorem muckenhouptApConst_le_of_weakType (hp : 1 < p) (hw : AEMeasurable w μ)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ ∞) {C : ℝ≥0∞}
    (hweak : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ → ∀ t : ℝ≥0∞,
      t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
        C * ∫⁻ x, f x ^ p * w x ∂μ) :
    muckenhouptApConst μ p w ≤ C := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  refine muckenhouptApConst_le fun x r hr ↦ ?_
  set B := ball x r
  have hBfin : μ B ≠ ∞ := hfin x r hr
  rcases eq_or_ne (μ B) 0 with hB0 | hB0
  · have hres : μ.restrict B = 0 := by simp [hB0]
    simp [hres]
  -- Pass `ε = (n + 1)⁻¹ → 0` by monotone convergence.
  have hmono : Monotone fun n : ℕ ↦ fun z : X ↦ (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹) :=
    fun m n hmn z ↦ by
      dsimp only
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
        (add_le_add_right (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)) _)
        hinv.le)
  have hsup_pt (z : X) :
      (⨆ n : ℕ, (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹)) = w z ^ (-(p - 1)⁻¹) := by
    refine le_antisymm (iSup_le fun n ↦ by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow le_self_add hinv.le)) ?_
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
  exact iSup_le fun n ↦ ball_add_le_of_weakType hp hw hB0 hBfin
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) hweak

end WeakType

end TauCeti

