/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mean increments of the zero counting function

Write `N(T)` for the number of zeros up to height `T`, counted with multiplicity.
Averaging `N(t + h) - N(t)` over `0 ≤ t ≤ T` only involves two endpoint integrals.
Consequently, if `N(T)/(T log T) → c` then the same density `c` occurs in the mean
number of zeros per unit length in windows of any nonzero width `h = o(T)`.
This works for shrinking windows as well as for a fixed width. Counts at the
endpoints need no convention beyond the one used by `zeroCountingFunction`.

This is a statement about an average. It says nothing about the individual
increments at a given height.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.LFunctions.AnalyticLFunctionData

variable (d : AnalyticLFunctionData)

/-- Integrating the change in a zero count leaves just the difference of the two
endpoint integrals, also for signed shifts and at ordinates of zeros. -/
theorem integral_zeroCountingFunction_sub_eq (T h : ℝ) :
    (∫ t in (0 : ℝ)..T, ((d.zeroCountingFunction (t + h) : ℝ) - d.zeroCountingFunction t)) =
      (∫ u in T..T + h, (d.zeroCountingFunction u : ℝ)) -
        ∫ u in (0 : ℝ)..h, (d.zeroCountingFunction u : ℝ) := by
  let N (t : ℝ) : ℝ := d.zeroCountingFunction t
  have hm : Monotone N := fun _ _ hu ↦ Nat.cast_le.mpr (d.monotone_zeroCountingFunction hu)
  have hm' : Monotone fun t ↦ N (t + h) := fun _ _ hu ↦ hm (add_le_add_left hu h)
  have hi (a b : ℝ) : IntervalIntegrable N volume a b := hm.intervalIntegrable
  rw [intervalIntegral.integral_sub hm'.intervalIntegrable (hi 0 T),
    intervalIntegral.integral_comp_add_right N, zero_add]
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h _)]
    symm
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T _)])

private theorem integral_zeroCountingFunction_div_mem_Icc (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∫ u in a..a + h, (d.zeroCountingFunction u : ℝ)) / h ∈
      Icc (d.zeroCountingFunction (a - |h|) : ℝ) (d.zeroCountingFunction (a + |h|) : ℝ) := by
  let N (t : ℝ) : ℝ := d.zeroCountingFunction t
  have hm : Monotone N := fun _ _ hu ↦ Nat.cast_le.mpr (d.monotone_zeroCountingFunction hu)
  have hi : IntervalIntegrable (fun u ↦ N (a + h * u)) volume 0 1 := by
    rcases le_total 0 h with h₀ | h₀
    · apply Monotone.intervalIntegrable
      exact fun _ _ hu ↦ hm (by gcongr)
    · apply Antitone.intervalIntegrable
      exact fun _ _ hu ↦ hm (add_le_add_right (mul_le_mul_of_nonpos_left hu h₀) _)
  have hr (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |h * u| ≤ |h| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hu.2
  have hl := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := N (a - |h|))) hi fun u hu ↦
      hm (by linarith [(abs_le.mp (hr u hu)).1])
  have hu := intervalIntegral.integral_mono_on zero_le_one hi
    (intervalIntegrable_const (c := N (a + |h|))) fun u hu ↦
      hm (add_le_add_right (abs_le.mp (hr u hu)).2 _)
  simpa only [mem_Icc, intervalIntegral.integral_const, intervalIntegral.integral_comp_add_mul N hh,
    sub_zero, one_mul, mul_zero, mul_one, add_zero, smul_eq_mul, div_eq_inv_mul] using
    And.intro hl hu

/-- The averaged increment per unit width is bounded by counts near the top,
with a correction for the bottom of the strip. -/
theorem integral_zeroCountingFunction_sub_div_mem_Icc (T : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∫ t in (0 : ℝ)..T, ((d.zeroCountingFunction (t + h) : ℝ) - d.zeroCountingFunction t)) / h ∈
      Icc ((d.zeroCountingFunction (T - |h|) : ℝ) - d.zeroCountingFunction |h|)
        (d.zeroCountingFunction (T + |h|) : ℝ) := by
  rw [d.integral_zeroCountingFunction_sub_eq, sub_div]
  have ha := d.integral_zeroCountingFunction_div_mem_Icc T hh
  have hb := d.integral_zeroCountingFunction_div_mem_Icc 0 hh
  simp only [zero_add] at hb
  exact ⟨sub_le_sub ha.1 hb.2, (sub_le_self _ ((Nat.cast_nonneg _).trans hb.1)).trans ha.2⟩

variable {d} {c : ℝ}

/-- A positive rescaling of the height rescales the leading term of a zero count by
the same factor. The rescaled height need only be asymptotic to a positive multiple of `T`. -/
private theorem tendsto_zeroCountingFunction_div_mul_log_of_pos
    (hN : Tendsto (fun T : ℝ ↦ (d.zeroCountingFunction T : ℝ) / (T * Real.log T)) atTop (𝓝 c))
    {u : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hu : Tendsto (fun T ↦ u T / T) atTop (𝓝 a)) :
    Tendsto (fun T ↦ (d.zeroCountingFunction (u T) : ℝ) / (T * Real.log T)) atTop (𝓝 (c * a)) := by
  have htop : Tendsto u atTop atTop := by
    refine (hu.pos_mul_atTop ha tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_mul_cancel₀ _ hT.ne'
  have hl : Tendsto (fun T ↦ Real.log (u T) / Real.log T) atTop (𝓝 1) := by
    have h := (hu.log ha.ne').div_atTop Real.tendsto_log_atTop
    refine (show Tendsto (fun T ↦ 1 + Real.log (u T / T) / Real.log T) atTop (𝓝 1) from
      by simpa using h.const_add 1).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), htop.eventually (eventually_gt_atTop 0)]
      with T hT hut
    have ht := Real.log_pos hT
    rw [Real.log_div hut.ne' (by linarith : T ≠ 0)]
    field_simp
    ring
  have h := ((hN.comp htop).mul hu).mul hl
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop 1), eventually_gt_atTop (1 : ℝ)]
    with T hut ht
  have hlu := Real.log_pos hut
  have hlt := Real.log_pos ht
  simp only [Function.comp_apply]
  field_simp

/-- **Rescaling the height of a zero count.** If the ratio of the new height to `T`
tends to `r`, the leading constant on the `T log T` scale is multiplied by `max r 0`.
This includes sublinear and negative heights, even if the new height stays bounded. -/
theorem tendsto_zeroCountingFunction_div_mul_log_of_tendsto_div
    (hN : Tendsto (fun T : ℝ ↦ (d.zeroCountingFunction T : ℝ) / (T * Real.log T)) atTop (𝓝 c))
    {u : ℝ → ℝ} {r : ℝ} (hu : Tendsto (fun T ↦ u T / T) atTop (𝓝 r)) :
    Tendsto (fun T ↦ (d.zeroCountingFunction (u T) : ℝ) / (T * Real.log T)) atTop
      (𝓝 (c * max r 0)) := by
  rcases lt_or_ge 0 r with hr | hr
  · rw [max_eq_left hr.le]
    exact tendsto_zeroCountingFunction_div_mul_log_of_pos hN hr hu
  rw [max_eq_right hr, mul_zero]
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact hb.trans_le (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by linarith) (Real.log_pos hT).le))
  · obtain ⟨a, ha, hab⟩ : ∃ a : ℝ, 0 < a ∧ c * a < b := by
      have h : Tendsto (fun a : ℝ ↦ c * a) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_id : Tendsto (fun a : ℝ ↦ a) (𝓝 0) (𝓝 0)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul c
      have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
      exact (hp.and (h.eventually_lt_const hb)).exists
    have hv : Tendsto (fun T : ℝ ↦ a * T / T) atTop (𝓝 a) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (mul_div_cancel_right₀ _ hT.ne').symm
    have h := tendsto_zeroCountingFunction_div_mul_log_of_pos hN (u := fun T ↦ a * T) ha hv
    filter_upwards [eventually_gt_atTop (1 : ℝ), hu.eventually_lt_const (hr.trans_lt ha),
      h.eventually_lt_const hab] with T hT huT hbT
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ ?_) hbT
    · exact Nat.cast_le.mpr (d.monotone_zeroCountingFunction
        ((div_lt_iff₀ (one_pos.trans hT)).mp huT).le)
    · exact mul_nonneg (by linarith) (Real.log_pos hT).le

/-- **Mean zero density in windows of sublinear width.** If `N(T)/(T log T) → c`,
the mean increment of `N` over a nonzero window of width `h(T) = o(T)`, divided by
the width and by `log T`, tends to `c`. The width may shrink to zero or have either sign. -/
theorem tendsto_integral_zeroCountingFunction_sub_div
    (hN : Tendsto (fun T : ℝ ↦ (d.zeroCountingFunction T : ℝ) / (T * Real.log T)) atTop (𝓝 c))
    {h : ℝ → ℝ} (hh : Tendsto (fun T ↦ h T / T) atTop (𝓝 0))
    (hne : ∀ᶠ T in atTop, h T ≠ 0) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T,
      ((d.zeroCountingFunction (t + h T) : ℝ) - d.zeroCountingFunction t)) / h T /
        (T * Real.log T)) atTop (𝓝 c) := by
  have habs : Tendsto (fun T ↦ |h T| / T) atTop (𝓝 0) := by
    refine (show Tendsto (fun T ↦ |h T / T|) atTop (𝓝 0) by simpa using hh.abs).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    rw [abs_div, abs_of_pos ht]
  have hone : Tendsto (fun T : ℝ ↦ T / T) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    exact (div_self ht.ne').symm
  have hu := tendsto_zeroCountingFunction_div_mul_log_of_tendsto_div hN
    (u := fun T ↦ T + |h T|) (r := 1) (by simpa only [add_div, add_zero] using hone.add habs)
  have hl := tendsto_zeroCountingFunction_div_mul_log_of_tendsto_div hN
    (u := fun T ↦ T - |h T|) (r := 1) (by simpa only [sub_div, sub_zero] using hone.sub habs)
  have hb := tendsto_zeroCountingFunction_div_mul_log_of_tendsto_div hN
    (u := fun T ↦ |h T|) habs
  rw [max_eq_left zero_le_one, mul_one] at hu hl
  rw [max_self, mul_zero] at hb
  have hlow := hl.sub hb
  rw [sub_zero] at hlow
  have hbounds : ∀ᶠ T : ℝ in atTop, h T ≠ 0 ∧ 0 < T * Real.log T := by
    filter_upwards [hne, eventually_gt_atTop (1 : ℝ)] with T hn ht
    exact ⟨hn, mul_pos (one_pos.trans ht) (Real.log_pos ht)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu ?_ ?_
  · filter_upwards [hbounds] with T ht
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (d.integral_zeroCountingFunction_sub_div_mem_Icc T ht.1).1 ht.2.le
  · filter_upwards [hbounds] with T ht
    exact div_le_div_of_nonneg_right
      (d.integral_zeroCountingFunction_sub_div_mem_Icc T ht.1).2 ht.2.le

end TauCeti.LFunctions.AnalyticLFunctionData
