/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Choosing a mesh away from the orbit

Move a scalar grid by a real parameter. For each observation time and
each grid level, remove a small interval around each forbidden shift.
The sum of their lengths is finite. Almost every shift leaves a positive
margin at all times and levels for almost every point.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem measure_shift_ball {f : X → ℝ} (hf : Measurable f) (a r : ℝ) :
    (volume.prod μ) {p : ℝ × X | |f p.2 + p.1 - a| < r} =
      ENNReal.ofReal (2 * r) * μ univ := by
  have hm : MeasurableSet {p : ℝ × X | |f p.2 + p.1 - a| < r} :=
    measurableSet_lt (continuous_abs.measurable.comp
      (((hf.comp measurable_snd).add measurable_fst).sub measurable_const)) measurable_const
  rw [Measure.prod_apply_symm hm]
  have he (x : X) : (fun t ↦ (t, x)) ⁻¹' {p : ℝ × X | |f p.2 + p.1 - a| < r} =
      Metric.ball (a - f x) r := by
    ext t
    simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq]
    rw [show f x + t - a = t - (a - f x) by ring]
  simp_rw [he, Real.volume_ball]
  rw [lintegral_const]

private theorem mesh_series_ne_top {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) :
    (∑' r : ℕ, ∑' j : ℕ, ∑' n : ℕ, ∑' _i : Fin (q ^ (n + 2)),
      ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ r * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n))) ≠ ∞ := by
  have he (r j n : ℕ) :
      (∑' _i : Fin (q ^ (n + 2)),
        ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ r * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n))) =
      2 * (q : ℝ≥0∞) ^ 2 * (2⁻¹ ^ r * (ENNReal.ofReal b ^ j * 2⁻¹ ^ n)) := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    have hc : (q : ℝ≥0∞) ^ n * (q : ℝ≥0∞)⁻¹ ^ n = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by positivity) (by simp), one_pow]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity)]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_pow, pow_add]
    calc
      _ = 2 * (q : ℝ≥0∞) ^ 2 * (2⁻¹ ^ r * (ENNReal.ofReal b ^ j * 2⁻¹ ^ n)) *
          ((q : ℝ≥0∞) ^ n * (q : ℝ≥0∞)⁻¹ ^ n) := by ring
      _ = _ := by rw [hc, mul_one]
  simp_rw [he, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric_two, ENNReal.tsum_geometric]
  have ht : (1 - ENNReal.ofReal b)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by simpa using hb1)).ne'
  finiteness

/-- Almost every shift gives an exponential margin from all grid boundaries
simultaneously. The margin constant may depend on the point. -/
theorem ae_mesh_shift {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
    {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j)) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ (j n : ℕ) (i : Fin (q ^ (n + 2))),
        c * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n ≤
          |f j x + t - i.val / (q : ℝ) ^ n| := by
  let u (r j n : ℕ) (i : Fin (q ^ (n + 2))) :=
    {p : ℝ × X | |f j p.2 + p.1 - i.val / (q : ℝ) ^ n| <
      (2 : ℝ)⁻¹ ^ r * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n}
  let s (r : ℕ) := ⋃ j, ⋃ n, ⋃ i, u r j n i
  have hsum : (∑' r, (volume.prod μ) (s r)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (mesh_series_ne_top hq hb hb1)
      (measure_ne_top μ univ))
    simp_rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun r ↦ (measure_iUnion_le _).trans (tsum_le_tsum fun j ↦ ?_)
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ ?_)
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ ?_)
    exact (measure_shift_ball (μ := μ) (hf j) _ _).le
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_eventually_notMem hsum)] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨r, hr⟩ := hx.exists
  refine ⟨2⁻¹ ^ r, by positivity, fun j n i ↦ le_of_not_gt fun h ↦ hr ?_⟩
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i, h⟩⟩⟩

/-- A shift with the required property can be chosen in any open interval. -/
theorem exists_mesh_shift {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
    {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j))
    {l u : ℝ} (hlu : l < u) :
    ∃ t ∈ Ioo l u, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ (j n : ℕ) (i : Fin (q ^ (n + 2))),
        c * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n ≤
          |f j x + t - i.val / (q : ℝ) ^ n| := by
  by_contra h
  have hzero : volume (Ioo l u) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (ae_mesh_shift (μ := μ) hq hb hb1 hf))
    intro t ht hgood
    exact h ⟨t, ht, hgood⟩
  exact (Real.volume_Ioo.trans_ne (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)).ne') hzero

end MeasureTheory
