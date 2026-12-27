/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Lattice tail bounds for powers

For `d` nonempty finite coordinates and `c > 0`, the simplex of natural tuples
`c * ∑ i, n i < y` contains the box with every coordinate below `y / (c * d)`.
Counting that box and integrating gives a bound for the `d`-th moment by a lattice sum
of tail measures. Measurable supersets suffice, even for an arbitrary real function.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Counting the natural tuples in a simplex by an inscribed box. Each summand on the
simplex need only be at least one. -/
theorem ENNReal.ofReal_pow_le_mul_tsum_of_sum_lt {c y : ℝ} (hc : 0 < c)
    (w : (ι → ℕ) → ℝ≥0∞) (hw : ∀ n, c * ∑ i, (n i : ℝ) < y → 1 ≤ w n) :
    ENNReal.ofReal y ^ Fintype.card ι ≤
      ENNReal.ofReal (c * Fintype.card ι) ^ Fintype.card ι * ∑' n, w n := by
  classical
  set d := Fintype.card ι
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set r := y / (c * d)
  let S : Finset (ι → ℕ) := Fintype.piFinset fun _ : ι ↦ Finset.range ⌈r⌉₊
  have hS (n : ι → ℕ) (hn : n ∈ S) : 1 ≤ w n := by
    apply hw
    have hsum : ∑ i, (n i : ℝ) < d * r := by
      simpa [d, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι)) fun i _ ↦
          Nat.lt_ceil.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn i))
    calc c * ∑ i, (n i : ℝ) < c * (d * r) := mul_lt_mul_of_pos_left hsum hc
      _ = y := by rw [← mul_assoc, mul_div_cancel₀ _ (_root_.mul_pos hc hd).ne']
  have hy : y ≤ (c * d) * ⌈r⌉₊ := (div_le_iff₀' (_root_.mul_pos hc hd)).mp (Nat.le_ceil r)
  calc ENNReal.ofReal y ^ d ≤ ENNReal.ofReal (c * d * ⌈r⌉₊) ^ d :=
          pow_le_pow_left (ENNReal.ofReal_le_ofReal hy) _
    _ = ENNReal.ofReal (c * d) ^ d * ∑ _n ∈ S, (1 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (_root_.mul_pos hc hd).le, ENNReal.ofReal_natCast, mul_pow]
          simp [S, d]
    _ ≤ _ := mul_le_mul_right ((Finset.sum_le_sum hS).trans (_root_.sum_le_tsum S)) _

/-- A bound for the lower integral of a power by a lattice sum of tails. Neither measurability
of `f` nor finiteness of the measure is required. -/
theorem MeasureTheory.lintegral_pow_le_mul_tsum_measure_sum_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (f x) ^ Fintype.card ι ∂μ ≤
      ENNReal.ofReal (c * Fintype.card ι) ^ Fintype.card ι *
        ∑' n : ι → ℕ, μ {x | c * ∑ i, (n i : ℝ) < f x} := by
  let A (n : ι → ℕ) := {x | c * ∑ i, (n i : ℝ) < f x}
  let B (n : ι → ℕ) := toMeasurable μ (A n)
  have hB (n : ι → ℕ) : MeasurableSet (B n) := measurableSet_toMeasurable _ _
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (c * Fintype.card ι) ^ Fintype.card ι *
        ∑' n : ι → ℕ, (B n).indicator (1 : Ω → ℝ≥0∞) x ∂μ := by
          refine lintegral_mono fun x ↦ ENNReal.ofReal_pow_le_mul_tsum_of_sum_lt hc _ ?_
          intro n hn
          rw [Set.indicator_of_mem (show x ∈ B n from subset_toMeasurable μ (A n) hn)]
          exact le_rfl
    _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
            lintegral_tsum fun n ↦ (measurable_one.indicator (hB n)).aemeasurable]
          simp_rw [lintegral_indicator_one (hB _)]
          simp only [B, A, measure_toMeasurable]
