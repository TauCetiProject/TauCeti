/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics

/-!
# Mean increments of counting functions

For any monotone function, the integral of a translated difference reduces to
two endpoint integrals. This works for positive and negative shifts, without
continuity or a choice of convention at jumps.

For a monotone function bounded below with `N(T)/(T log T) → c`, the mean
increment per unit length in windows of nonzero width `h = o(T)` is asymptotic
to `c log T` when `c ≠ 0`. We apply the limit to both definitions of zero count.
There is no pointwise assertion about individual gaps.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Monotone

variable {N : ℝ → ℝ}

/-- Integrating a translated difference leaves two endpoint integrals, even for
negative shifts or functions with jumps. -/
theorem integral_comp_add_sub_eq (hm : Monotone N) (T h : ℝ) :
    (∫ t in (0 : ℝ)..T, (N (t + h) - N t)) =
      (∫ u in T..T + h, N u) -
        ∫ u in (0 : ℝ)..h, N u := by
  have hm' : Monotone fun t ↦ N (t + h) := fun _ _ hu ↦ hm (add_le_add_left hu h)
  have hi (a b : ℝ) : IntervalIntegrable N volume a b := hm.intervalIntegrable
  rw [intervalIntegral.integral_sub hm'.intervalIntegrable (hi 0 T),
    intervalIntegral.integral_comp_add_right N, zero_add]
  exact intervalIntegral.integral_interval_sub_interval_comm' (hi h (T + h)) (hi 0 T) (hi h 0)

private theorem integral_div_mem_Icc (hm : Monotone N) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∫ u in a..a + h, N u) / h ∈
      Icc (N (a - |h|)) (N (a + |h|)) := by
  have hint : IntervalIntegrable N volume a (a + h) := hm.intervalIntegrable
  have hi : IntervalIntegrable (fun u ↦ N (a + h * u)) volume 0 1 := by
    simpa [hh] using (hint.comp_add_left a).comp_mul_left (c := h)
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

/-- The mean increment per unit width lies between two differences of endpoint values.
Both corrections at the lower endpoint are retained, so `N` can have either sign. -/
theorem integral_comp_add_sub_div_mem_Icc (hm : Monotone N) (T : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∫ t in (0 : ℝ)..T, (N (t + h) - N t)) / h ∈
      Icc (N (T - |h|) - N |h|) (N (T + |h|) - N (-|h|)) := by
  rw [hm.integral_comp_add_sub_eq, sub_div]
  have ha := hm.integral_div_mem_Icc T hh
  have hb := hm.integral_div_mem_Icc 0 hh
  simp only [zero_add, zero_sub] at hb
  exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

variable {c : ℝ}

/-- Rescaling the argument by an asymptotically positive factor multiplies the limit
by that factor. No monotonicity is needed at positive scale. -/
private theorem tendsto_div_mul_log_of_pos
    (hN : Tendsto (fun T : ℝ ↦ N T / (T * Real.log T)) atTop (𝓝 c))
    {u : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hu : Tendsto (fun T ↦ u T / T) atTop (𝓝 a)) :
    Tendsto (fun T ↦ N (u T) / (T * Real.log T)) atTop (𝓝 (c * a)) := by
  have htop : Tendsto u atTop atTop := by
    refine (hu.pos_mul_atTop ha tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_mul_cancel₀ _ hT.ne'
  have hl : Tendsto (fun T ↦ Real.log (u T) / Real.log T) atTop (𝓝 1) := by
    exact (Asymptotics.isEquivalent_iff_tendsto_one
      (Real.tendsto_log_atTop.eventually_ne_atTop 0)).mp
        (TauCeti.Real.isEquivalent_log_of_tendsto_div ha hu tendsto_id)
  have h := ((hN.comp htop).mul hu).mul hl
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop 1), eventually_gt_atTop (1 : ℝ)]
    with T hut ht
  have hlu := Real.log_pos hut
  have hlt := Real.log_pos ht
  simp only [Function.comp_apply]
  field_simp

/-- If the new argument divided by `T` tends to `r`, the leading constant on the
`T log T` scale is multiplied by `max r 0`. This includes sublinear and negative arguments. -/
theorem tendsto_div_mul_log_of_tendsto_div (hm : Monotone N) (hn : BddBelow (range N))
    (hN : Tendsto (fun T : ℝ ↦ N T / (T * Real.log T)) atTop (𝓝 c))
    {u : ℝ → ℝ} {r : ℝ} (hu : Tendsto (fun T ↦ u T / T) atTop (𝓝 r)) :
    Tendsto (fun T ↦ N (u T) / (T * Real.log T)) atTop
      (𝓝 (c * max r 0)) := by
  rcases lt_or_ge 0 r with hr | hr
  · rw [max_eq_left hr.le]
    exact tendsto_div_mul_log_of_pos hN hr hu
  rw [max_eq_right hr, mul_zero]
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hn
    have h : Tendsto (fun T : ℝ ↦ d / (T * Real.log T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
    filter_upwards [h.eventually_const_lt hb, eventually_gt_atTop (1 : ℝ)] with T hT ht
    exact hT.trans_le (div_le_div_of_nonneg_right (hd (mem_range_self (u T)))
      (mul_nonneg (by linarith) (Real.log_pos ht).le))
  · obtain ⟨a, ha, hab⟩ := exists_pos_mul_lt hb c
    have hv : Tendsto (fun T : ℝ ↦ a * T / T) atTop (𝓝 a) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (mul_div_cancel_right₀ _ hT.ne').symm
    have h := tendsto_div_mul_log_of_pos hN (u := fun T ↦ a * T) ha hv
    filter_upwards [eventually_gt_atTop (1 : ℝ), hu.eventually_lt_const (hr.trans_lt ha),
      h.eventually_lt_const hab] with T hT huT hbT
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ ?_) hbT
    · exact hm ((div_lt_iff₀ (one_pos.trans hT)).mp huT).le
    · exact mul_nonneg (by linarith) (Real.log_pos hT).le

/-- **Mean increments in sublinear windows.** If `N(T)/(T log T) → c`, the mean
increment divided by the signed width and by `log T` tends to `c`. The width can
shrink to zero, grow sublinearly, or change sign. -/
theorem tendsto_integral_comp_add_sub_div (hm : Monotone N) (hn : BddBelow (range N))
    (hN : Tendsto (fun T : ℝ ↦ N T / (T * Real.log T)) atTop (𝓝 c))
    {h : ℝ → ℝ} (hh : Tendsto (fun T ↦ h T / T) atTop (𝓝 0))
    (hne : ∀ᶠ T in atTop, h T ≠ 0) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T,
      (N (t + h T) - N t)) / h T /
        (T * Real.log T)) atTop (𝓝 c) := by
  have habs : Tendsto (fun T ↦ |h T| / T) atTop (𝓝 0) := by
    refine (show Tendsto (fun T ↦ |h T / T|) atTop (𝓝 0) by simpa using hh.abs).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    rw [abs_div, abs_of_pos ht]
  have hone : Tendsto (fun T : ℝ ↦ T / T) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    exact (div_self ht.ne').symm
  have hu := hm.tendsto_div_mul_log_of_tendsto_div hn hN
    (u := fun T ↦ T + |h T|) (r := 1) (by simpa only [add_div, add_zero] using hone.add habs)
  have hl := hm.tendsto_div_mul_log_of_tendsto_div hn hN
    (u := fun T ↦ T - |h T|) (r := 1) (by simpa only [sub_div, sub_zero] using hone.sub habs)
  have hb := hm.tendsto_div_mul_log_of_tendsto_div hn hN
    (u := fun T ↦ |h T|) habs
  have hb' := hm.tendsto_div_mul_log_of_tendsto_div hn hN
    (u := fun T ↦ -|h T|) (r := 0) (by simpa only [neg_div, neg_zero] using habs.neg)
  rw [max_eq_left zero_le_one, mul_one] at hu hl
  rw [max_self, mul_zero] at hb hb'
  have hlow := hl.sub hb
  have hupp := hu.sub hb'
  rw [sub_zero] at hlow hupp
  have hbounds : ∀ᶠ T : ℝ in atTop, h T ≠ 0 ∧ 0 < T * Real.log T := by
    filter_upwards [hne, eventually_gt_atTop (1 : ℝ)] with T hn ht
    exact ⟨hn, mul_pos (one_pos.trans ht) (Real.log_pos ht)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hbounds] with T ht
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (hm.integral_comp_add_sub_div_mem_Icc T ht.1).1 ht.2.le
  · filter_upwards [hbounds] with T ht
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (hm.integral_comp_add_sub_div_mem_Icc T ht.1).2 ht.2.le

end Monotone

namespace TauCeti.LFunctions.AnalyticLFunctionData

variable {d : AnalyticLFunctionData} {c : ℝ}

/-- **Mean zero density in windows of sublinear width.** If `N(T)/(T log T) → c`,
the mean increment of `N` over a nonzero window of width `h(T) = o(T)`, divided by
the width and by `log T`, tends to `c`. The width may shrink to zero or have either sign. -/
theorem tendsto_integral_zeroCountingFunction_sub_div
    (hN : Tendsto (fun T : ℝ ↦ (d.zeroCountingFunction T : ℝ) / (T * Real.log T)) atTop (𝓝 c))
    {h : ℝ → ℝ} (hh : Tendsto (fun T ↦ h T / T) atTop (𝓝 0))
    (hne : ∀ᶠ T in atTop, h T ≠ 0) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T,
      ((d.zeroCountingFunction (t + h T) : ℝ) - d.zeroCountingFunction t)) / h T /
        (T * Real.log T)) atTop (𝓝 c) :=
  Monotone.tendsto_integral_comp_add_sub_div
    (N := fun t ↦ (d.zeroCountingFunction t : ℝ))
    (fun _ _ ht ↦ Nat.cast_le.mpr (d.monotone_zeroCountingFunction ht))
    ⟨0, by rintro _ ⟨t, rfl⟩; exact Nat.cast_nonneg _⟩ hN hh hne

/-- The same transfer for zeros counted at absolute height at most `T`. -/
theorem tendsto_integral_symmetricZeroCountingFunction_sub_div
    (hN : Tendsto (fun T : ℝ ↦ (d.symmetricZeroCountingFunction T : ℝ) / (T * Real.log T))
      atTop (𝓝 c))
    {h : ℝ → ℝ} (hh : Tendsto (fun T ↦ h T / T) atTop (𝓝 0))
    (hne : ∀ᶠ T in atTop, h T ≠ 0) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T,
      ((d.symmetricZeroCountingFunction (t + h T) : ℝ) - d.symmetricZeroCountingFunction t)) / h T /
        (T * Real.log T)) atTop (𝓝 c) :=
  Monotone.tendsto_integral_comp_add_sub_div
    (N := fun t ↦ (d.symmetricZeroCountingFunction t : ℝ))
    (fun _ _ ht ↦ Nat.cast_le.mpr (d.monotone_symmetricZeroCountingFunction ht))
    ⟨0, by rintro _ ⟨t, rfl⟩; exact Nat.cast_nonneg _⟩ hN hh hne

end TauCeti.LFunctions.AnalyticLFunctionData
