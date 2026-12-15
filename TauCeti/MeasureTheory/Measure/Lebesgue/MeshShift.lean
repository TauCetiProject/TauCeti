/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Measure.Prod.ShiftBall

/-!
# Choosing a mesh away from a sequence of observations

Move a scalar grid by a real parameter. For each observation time and
each grid level, remove a small interval around each forbidden shift.
The sum of their lengths is finite. For `0 < b < 1`, almost every shift gives a
positive margin at all times and levels for almost every point. For `b = 0`,
only the time-zero bound is positive.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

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
    simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_inv_of_pos]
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

private theorem ae_mesh_shift_of_finite [IsFiniteMeasure μ]
    {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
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

variable [SFinite μ]

/-- For `0 < b < 1`, almost every shift gives a positive exponential margin from all grid
boundaries at all observation times for almost every point. The constant may depend on the
point. For `b = 0`, the bound is positive only at time zero. -/
theorem ae_mesh_shift {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
    {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j)) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ (j n : ℕ) (i : Fin (q ^ (n + 2))),
        c * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n ≤
          |f j x + t - i.val / (q : ℝ) ^ n| := by
  simpa only [ae_toFinite] using ae_mesh_shift_of_finite (μ := μ.toFinite) hq hb hb1 hf

/-- A shift with the required property can be chosen in any open interval. -/
theorem exists_mesh_shift {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
    {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j))
    {l u : ℝ} (hlu : l < u) :
    ∃ t ∈ Ioo l u, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ (j n : ℕ) (i : Fin (q ^ (n + 2))),
        c * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n ≤
          |f j x + t - i.val / (q : ℝ) ^ n| := by
  exact Measure.exists_mem_of_measure_ne_zero_of_ae ((Measure.measure_Ioo_pos volume).2 hlu).ne'
    (ae_restrict_of_ae (ae_mesh_shift (μ := μ) hq hb hb1 hf))

end MeasureTheory
