/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.MeasureTheory.Group.Convolution.IntervalBound
import TauCeti.Probability.Renewal.Equation
import TauCeti.Probability.Renewal.LargeDeviation

/-!
# Large indices in the strong renewal theorem

For a gap law with regularly varying tail of index `-α`, `0 < α < 1`, the contribution
of indices beyond `1 / tailFn F (x / δ)` to the renewal mass of `[x, x + h]`, normalized
by `x * tailFn F x`, is at most `C δ` for large `x`. This includes the singleton window
`h = 0` needed in the arithmetic case.

The key is to split off the same block of `N` gaps in every term. The uniform window
estimate `MeasureTheory.Measure.exists_mul_measureReal_convolutionPower_Icc_le` applies
to that block. Summing over the remaining gaps costs only the renewal mass up to
`x + h`, controlled by `MeasureTheory.Measure.lintegral_tail_renewalMeasure`. Thus
we need no comparison of normings over the infinite range of indices.
-/

public section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- A uniform window bound for the sum of `N` gaps controls the entire renewal series
starting at `N`, after multiplication by the gap tail at the right endpoint. -/
theorem measureReal_Ioi_mul_tsum_convolutionPower_real_Icc_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {N : ℕ} {h : ℝ≥0} {B : ℝ}
    (hB : ∀ z, (F.convolutionPower N).real (Icc z (z + h)) ≤ B) (x : ℝ≥0) :
    F.real (Ioi (x + h)) *
      (∑' n, (F.convolutionPower (n + N)).real (Icc x (x + h))) ≤ B := by
  have hB₀ : 0 ≤ B := measureReal_nonneg.trans (hB 0)
  have hU : F (Ioi (x + h)) * F.renewalMeasure (Iic (x + h)) ≤ 1 := by
    by_cases hz : F {0} < 1
    · rw [← F.lintegral_tail_renewalMeasure hz (x + h), ← setLIntegral_const]
      exact lintegral_mono fun s ↦ measure_mono (Ioi_subset_Ioi tsub_le_self)
    · have hzero : F (Ioi (x + h)) = 0 := by
        apply measure_mono_null (t := ({0} : Set ℝ≥0)ᶜ)
        · exact fun p hp ↦ (lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ x + h) hp).ne'
        rw [prob_compl_eq_one_sub (measurableSet_singleton _), tsub_eq_zero_of_le (not_lt.mp hz)]
      simp [hzero]
  have hW (z : ℝ≥0) : F.convolutionPower N (Icc z (z + h)) ≤ ENNReal.ofReal B := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hB z)
  have hsum : (∑' n, F.convolutionPower (n + N) (Icc x (x + h))) ≤
      F.renewalMeasure (Iic (x + h)) * ENNReal.ofReal B := by
    rw [renewalMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun n ↦ ?_
    rw [convolutionPower_add]
    exact conv_Icc_le_Iic_mul_of_forall_measure_Icc_le _ _ hW x
  have hle : F (Ioi (x + h)) * (∑' n, F.convolutionPower (n + N) (Icc x (x + h))) ≤
      ENNReal.ofReal B := (mul_le_mul_right hsum (F (Ioi (x + h)))).trans <| by
    rw [← mul_assoc]
    exact (mul_le_mul_left hU (ENNReal.ofReal B)).trans_eq (one_mul _)
  simpa only [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _),
    ENNReal.toReal_ofReal hB₀, Measure.real] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- For large `y`, once `N` reaches the reciprocal gap tail at `y`, the concentration of the sum of
`N` gaps in any fixed-length window is at most a constant times `1 / y`. -/
theorem exists_mul_convolutionPower_real_Icc_le_of_inv_tailFn_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) :
    ∃ C > 0, ∀ᶠ y : ℝ in atTop, ∀ N : ℕ, (tailFn F y)⁻¹ ≤ N →
      ∀ z, y * (F.convolutionPower N).real (Icc z (z + h)) ≤ C := by
  obtain ⟨a, _, ha⟩ := hF.exists_tendsto_mul_comp (antitone_tailFn F) (neg_lt_zero.mpr hα.1)
  have han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1) :=
    ha.comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := F.exists_mul_measureReal_convolutionPower_Icc_le hα hF han h
  -- If a N < y / 2, then N G(a N) ≥ G(y / 2) / G(y), eventually separated from 1.
  obtain ⟨b, hb, hb'⟩ := exists_between
    (Real.one_lt_rpow_of_pos_of_lt_one_of_neg one_half_pos one_half_lt_one (neg_lt_zero.mpr hα.1))
  obtain ⟨k, hk⟩ := eventually_atTop.1 (han.eventually_lt_const hb)
  have ht := (tendsto_tailFn_atTop F).const_mul (k : ℝ)
  refine ⟨max 1 (2 * C), lt_max_of_lt_left zero_lt_one, ?_⟩
  filter_upwards [ht.eventually_lt_const (by simp : (k : ℝ) * 0 < 1),
    (hF.tendsto_div _ one_half_pos).eventually_const_lt hb'] with y hy hratio
  intro N hN z
  have hp := hF.pos_of_antitone (antitone_tailFn F) y
  have hNy : 1 ≤ (N : ℝ) * tailFn F y := (div_le_iff₀ hp).mp (by simpa using hN)
  have hkN : k ≤ N := by
    by_contra! hlt
    exact hy.not_ge (hNy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hp.le))
  have hcomp : y * (1 / 2) ≤ a N := by
    by_contra! hlt
    have hu := (lt_div_iff₀ hp).mp hratio
    have hv := hu.le.trans (antitone_tailFn F hlt.le)
    exact (hk N hkN).not_ge <| calc
      b ≤ b * (N * tailFn F y) := le_mul_of_one_le_right (zero_le_one.trans hb.le) hNy
      _ = N * (b * tailFn F y) := mul_left_comm _ _ _
      _ ≤ N * tailFn F (a N) := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg N)
  apply le_max_of_le_right
  have hmul := mul_le_mul_of_nonneg_right hcomp
    (measureReal_nonneg (μ := F.convolutionPower N) (s := Icc z (z + h)))
  linarith [hC N z]

/-- **Large indices in the strong renewal theorem.** For every fixed window length,
the normalized mass of all terms strictly beyond `⌊1 / tailFn F (x / δ)⌋` is eventually
at most `C δ`, with the same constant for every `δ > 0`. The summation starts at the
successor of the cutoff so it is disjoint from the middle range. -/
theorem exists_mul_tsum_convolutionPower_real_Icc_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ≥0 in atTop,
      (x : ℝ) * tailFn F x * (∑' n : ℕ,
        (F.convolutionPower (n + (⌊(tailFn F (x / δ))⁻¹⌋₊ + 1))).real (Icc x (x + h))) ≤
          C * δ := by
  obtain ⟨C, hC, hW⟩ := F.exists_mul_convolutionPower_real_Icc_le_of_inv_tailFn_le hα hF h
  obtain ⟨K, hK, htail⟩ := exists_tailFn_mul_le_mul_tailFn F hF one_half_pos
  refine ⟨K * C, by positivity, fun δ hδ ↦ ?_⟩
  have ht : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  filter_upwards [eventually_ge_atTop h, eventually_gt_atTop 0,
    (ht.atTop_div_const hδ).eventually hW] with x hx hx₀ hbound
  let N := ⌊(tailFn F (x / δ))⁻¹⌋₊ + 1
  have hy : 0 < (x : ℝ) / δ := by positivity
  have hB (z : ℝ≥0) : (F.convolutionPower N).real (Icc z (z + h)) ≤ C / (x / δ) :=
    (le_div_iff₀' hy).mpr (hbound N (by
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le) z)
  have hsum := F.measureReal_Ioi_mul_tsum_convolutionPower_real_Icc_le hB x
  have hcomp : tailFn F x ≤ K * F.real (Ioi (x + h)) := by
    rw [← tailFn_coe]
    refine (antitone_tailFn F ?_).trans (htail (x + h : ℝ≥0))
    rw [NNReal.coe_add]
    linarith [NNReal.coe_le_coe.mpr hx]
  let S := ∑' n, (F.convolutionPower (n + N)).real (Icc x (x + h))
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ measureReal_nonneg
  calc
    _ ≤ (x : ℝ) * (K * F.real (Ioi (x + h))) * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp hx₀.le) hS
    _ = (x : ℝ) * K * (F.real (Ioi (x + h)) * S) := by ring
    _ ≤ (x : ℝ) * K * (C / (x / δ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = K * C * δ := by field_simp

end MeasureTheory.Measure
