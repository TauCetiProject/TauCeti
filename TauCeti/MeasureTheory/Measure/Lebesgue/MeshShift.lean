/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Measure.Prod.ShiftBall

/-!
# Choosing a mesh away from a sequence of observations

For a countable family of measurable functions and summable margins, almost
every common shift separates all values from zero up to a positive factor
that can depend on the point. This gives a shifted q-adic grid for refining
partitions. Its boundaries stay a controlled distance from the observations.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [Countable ι]
  {g : ι → X → ℝ} {ε : ι → ℝ}

private theorem ae_shift_away_of_finite [IsFiniteMeasure μ]
    (hg : ∀ k, Measurable (g k)) (hε : Summable ε) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ k, c * ε k ≤ |g k x + t| := by
  let u (r : ℕ) (k : ι) := {p : ℝ × X | |g k p.2 + p.1| < (2 : ℝ)⁻¹ ^ r * ε k}
  let s (r : ℕ) := ⋃ k, u r k
  have hsum : (∑' r, (volume.prod μ) (s r)) ≠ ∞ := by
    have hb : (∑' r : ℕ, ∑' k, ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ r * ε k))) ≠ ∞ := by
      have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := by
        simpa only [one_div] using summable_geometric_two
      have hprod := (summable_mul_of_summable_norm hgeom.norm hε.norm).mul_left (2 : ℝ)
      simpa only [tsum_prod'] using hprod.tsum_ofReal_ne_top
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hb (measure_ne_top μ univ))
    simp_rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun r ↦ (measure_iUnion_le _).trans (tsum_le_tsum fun k ↦ ?_)
    simpa only [u, sub_zero] using
      (volume_prod_setOf_abs_add_sub_lt (μ := μ) (hg k) 0 ((2 : ℝ)⁻¹ ^ r * ε k)).le
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_eventually_notMem hsum)] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨r, hr⟩ := hx.exists
  exact ⟨2⁻¹ ^ r, by positivity, fun k ↦ le_of_not_gt fun h ↦ hr (mem_iUnion.mpr ⟨k, h⟩)⟩

variable [SFinite μ]

/-- For almost every shift and almost every point, one positive factor works for
all indices `k` in the lower bound on the absolute value of the shifted observation.
The factor may depend on the point. -/
theorem ae_ae_exists_pos_mul_le_abs_add
    (hg : ∀ k, Measurable (g k)) (hε : Summable ε) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ k, c * ε k ≤ |g k x + t| := by
  simpa only [ae_toFinite] using ae_shift_away_of_finite (μ := μ.toFinite) hg hε

/-- Each nonempty open interval contains a shift for which almost every point admits
a positive factor in the lower bound. The factor works for every index `k` at that point. -/
theorem exists_mem_Ioo_ae_exists_pos_mul_le_abs_add
    (hg : ∀ k, Measurable (g k)) (hε : Summable ε)
    {l u : ℝ} (hlu : l < u) :
    ∃ t ∈ Ioo l u, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ k, c * ε k ≤ |g k x + t| :=
  Measure.exists_mem_of_measure_ne_zero_of_ae ((Measure.measure_Ioo_pos volume).2 hlu).ne'
    (ae_restrict_of_ae (ae_ae_exists_pos_mul_le_abs_add (μ := μ) hg hε))

private theorem summable_mesh {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) :
    Summable fun p : ℕ × (Σ n : ℕ, Fin (q ^ (n + 2))) ↦
      b ^ p.1 * ((q : ℝ)⁻¹ * 2⁻¹) ^ p.2.1 := by
  suffices hs : (∑' p : ℕ × (Σ n : ℕ, Fin (q ^ (n + 2))),
      ENNReal.ofReal (b ^ p.1 * ((q : ℝ)⁻¹ * 2⁻¹) ^ p.2.1)) ≠ ∞ by
    simpa (disch := positivity) only [ENNReal.toReal_ofReal] using ENNReal.summable_toReal hs
  rw [tsum_prod']
  simp_rw [tsum_sigma']
  have he (j n : ℕ) :
      (∑' _i : Fin (q ^ (n + 2)),
        ENNReal.ofReal (b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n)) =
      (q : ℝ≥0∞) ^ 2 * (ENNReal.ofReal b ^ j * 2⁻¹ ^ n) := by
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    have hc : (q : ℝ≥0∞) ^ n * (q : ℝ≥0∞)⁻¹ ^ n = 1 := by
      simp [← mul_pow, ENNReal.mul_inv_cancel (by positivity : (q : ℝ≥0∞) ≠ 0) (by simp)]
    simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_inv_of_pos]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_pow, pow_add]
    calc
      _ = (q : ℝ≥0∞) ^ 2 * (ENNReal.ofReal b ^ j * 2⁻¹ ^ n) *
          ((q : ℝ≥0∞) ^ n * (q : ℝ≥0∞)⁻¹ ^ n) := by ring
      _ = _ := by rw [hc, mul_one]
  simp_rw [he, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric]
  have ht : (1 - ENNReal.ofReal b)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by simpa using hb1)).ne'
  finiteness

/-- For `0 < b < 1`, almost every shift gives a positive exponential margin from the grid
points `i / q^n` with `0 ≤ i < q^(n+2)` in `[0, q²)` at all times for almost every point.
The constant may depend on the point. For `b = 0`, the bound is positive only at time zero. -/
theorem ae_ae_exists_pos_mul_pow_le_abs_add_sub_div_pow
    {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
    {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j)) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ (j n : ℕ) (i : Fin (q ^ (n + 2))),
        c * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n ≤
          |f j x + t - i.val / (q : ℝ) ^ n| := by
  let g (p : ℕ × (Σ n : ℕ, Fin (q ^ (n + 2)))) (x : X) :=
    f p.1 x - p.2.2.val / (q : ℝ) ^ p.2.1
  have hg (p) : Measurable (g p) := (hf _).sub measurable_const
  filter_upwards [ae_ae_exists_pos_mul_le_abs_add (μ := μ) hg (summable_mesh hq hb hb1)]
    with t ht
  filter_upwards [ht] with x hx
  obtain ⟨c, hc, he⟩ := hx
  refine ⟨c, hc, fun j n i ↦ ?_⟩
  simpa only [g, mul_assoc, sub_add_eq_add_sub] using he (j, ⟨n, i⟩)

/-- In any nonempty open interval one can choose a shift so that almost every point
has a common positive multiple of `b^j * (1/(2q))^n` as a margin at time `j` from the
grid points `i / q^n` in `[0, q²)`. The factor may depend on the point and is uniform
in `j`, `n` and `i`. -/
theorem exists_mem_Ioo_ae_exists_pos_mul_pow_le_abs_add_sub_div_pow
    {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1)
    {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j))
    {l u : ℝ} (hlu : l < u) :
    ∃ t ∈ Ioo l u, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ (j n : ℕ) (i : Fin (q ^ (n + 2))),
        c * b ^ j * ((q : ℝ)⁻¹ * 2⁻¹) ^ n ≤
          |f j x + t - i.val / (q : ℝ) ^ n| := by
  exact Measure.exists_mem_of_measure_ne_zero_of_ae ((Measure.measure_Ioo_pos volume).2 hlu).ne'
    (ae_restrict_of_ae
      (ae_ae_exists_pos_mul_pow_le_abs_add_sub_div_pow (μ := μ) hq hb hb1 hf))

end MeasureTheory
