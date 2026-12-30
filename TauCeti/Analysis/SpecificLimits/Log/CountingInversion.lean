/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Inverting a counting function of order `x (log x) ^ r`

Let `F` be a real function, for instance the function counting the values `≤ x` of a family of real
numbers, and let `T m` be a point at which `F` passes `m`: `F x ≤ m` for `x < T m` and `m ≤ F x`
for `x > T m`. For a counting function and the family arranged in increasing order, the value with
the index `m` is such a point. If `F x / (x (log x) ^ r) → c`, then `m / (T m (log m) ^ r) → c`
(`tendsto_natCast_div_mul_log_pow_of_tendsto`); for `c > 0` this says that
`T m ∼ m / (c (log m) ^ r)`.

For the proof, the values of `F` at `T m ± 1` give `m / (T m (log (T m)) ^ r) → c`, and if `c > 0`,
then `log m ∼ log (T m)`.

## Main results

* `Asymptotics.IsEquivalent.mul_log_pow`: if `u ∼ v → ∞`, then `u (log u) ^ r ∼ v (log v) ^ r`.
* `tendsto_natCast_div_mul_log_pow_of_tendsto`: the inversion.
-/

public section

open Filter Real Topology
open scoped Asymptotics

/-- If `u ∼ v` and `v` tends to infinity, then `u (log u) ^ r ∼ v (log v) ^ r`. -/
theorem Asymptotics.IsEquivalent.mul_log_pow {α : Type*} {l : Filter α} {u v : α → ℝ}
    (h : u ~[l] v) (hv : Tendsto v l atTop) (r : ℕ) :
    (fun a ↦ u a * log (u a) ^ r) ~[l] fun a ↦ v a * log (v a) ^ r :=
  h.mul ((h.log hv).pow r)

/-- If `m / (T m (log (T m)) ^ r) → c > 0` and `T m → ∞`, then `log (T m) / log m → 1`. -/
private theorem tendsto_log_div_log_natCast {T : ℕ → ℝ} {c : ℝ} {r : ℕ} (hc : 0 < c)
    (hT : Tendsto T atTop atTop)
    (h : Tendsto (fun m : ℕ ↦ (m : ℝ) / (T m * log (T m) ^ r)) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ log (T m) / log m) atTop (𝓝 1) := by
  have hL : Tendsto (fun m ↦ log (T m)) atTop atTop := tendsto_log_atTop.comp hT
  have h1 : Tendsto (fun m : ℕ ↦ log ((m : ℝ) / (T m * log (T m) ^ r)) / log (T m)) atTop (𝓝 0) :=
    (h.log hc.ne').div_atTop hL
  have h2 : Tendsto (fun m : ℕ ↦ log (log (T m)) / log (T m)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have h3 : Tendsto (fun m : ℕ ↦ log m / log (T m)) atTop (𝓝 1) := by
    have h4 := (h1.add_const 1).add (h2.const_mul (r : ℝ))
    rw [zero_add, mul_zero, add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hT.eventually_gt_atTop 0, hL.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with m hm hLm hm0
    have hm0' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    rw [log_div hm0' (by positivity), log_mul hm.ne' (by positivity), log_pow]
    field
  simpa using h3.inv₀ one_ne_zero

/-- The case `c = 0` of the inversion: if `m / (T m (log (T m)) ^ r) → 0` and `T m → ∞`, then
`m / (T m (log m) ^ r) → 0`. Where `T m ≤ m²`, `log (T m) ≤ 2 log m`, and elsewhere the quotient is
at most `1 / m`. -/
private theorem tendsto_natCast_div_mul_log_pow_zero {T : ℕ → ℝ} {r : ℕ}
    (hT : Tendsto T atTop atTop)
    (h : Tendsto (fun m : ℕ ↦ (m : ℝ) / (T m * log (T m) ^ r)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) / (T m * log m ^ r)) atTop (𝓝 0) := by
  have hbound := (h.const_mul ((2 : ℝ) ^ r)).add tendsto_inv_atTop_nhds_zero_nat
  rw [mul_zero, add_zero] at hbound
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [hT.eventually_gt_atTop 0] with m hm
    have := log_natCast_nonneg m
    positivity
  · filter_upwards [hT.eventually_gt_atTop 0, (tendsto_log_atTop.comp hT).eventually_gt_atTop 0,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
      eventually_gt_atTop 0] with m hTm (hLm : 0 < log (T m)) (hlm : 1 ≤ log m) hm
    rcases le_or_gt (T m) ((m : ℝ) ^ 2) with hle | hlt
    · have hlog : log (T m) ≤ 2 * log m := by
        simpa using log_le_log hTm hle
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc (m : ℝ) / (T m * log m ^ r) = 2 ^ r * (m / (T m * (2 * log m) ^ r)) := by
            rw [mul_pow]
            field
        _ ≤ 2 ^ r * (m / (T m * log (T m) ^ r)) := by gcongr
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      calc (m : ℝ) / (T m * log m ^ r) ≤ m / ((m : ℝ) ^ 2 * 1) := by
            gcongr
            exact one_le_pow₀ hlm
        _ = (m : ℝ)⁻¹ := by field

/-- **Inverting a counting function of order `x (log x) ^ r`.** Let
`F x / (x (log x) ^ r) → c` as `x → ∞`, and let `F x ≤ m` for `x < T m` and `m ≤ F x` for
`x > T m`. Then `m / (T m (log m) ^ r) → c` as `m → ∞`. -/
theorem tendsto_natCast_div_mul_log_pow_of_tendsto {F : ℝ → ℝ} {T : ℕ → ℝ} {c : ℝ} {r : ℕ}
    (hF : Tendsto (fun x ↦ F x / (x * log x ^ r)) atTop (𝓝 c))
    (hle : ∀ m : ℕ, ∀ x < T m, F x ≤ m) (hge : ∀ m : ℕ, ∀ x, T m < x → m ≤ F x) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) / (T m * log m ^ r)) atTop (𝓝 c) := by
  have hT : Tendsto T atTop atTop := tendsto_atTop.mpr fun B ↦ by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (F B)] with m hm
    exact not_lt.mp fun h ↦ hm.not_ge (hge m B h)
  have hpos : ∀ᶠ m in atTop, 0 < T m * log (T m) ^ r := by
    filter_upwards [hT.eventually_gt_atTop 0, (tendsto_log_atTop.comp hT).eventually_gt_atTop 0]
      with m h1 h2 using mul_pos h1 (pow_pos h2 r)
  -- Moving the argument by a constant does not change the asymptotics.
  have hshift (a : ℝ) :
      Tendsto (fun m ↦ F (T m + a) / (T m * log (T m) ^ r)) atTop (𝓝 c) := by
    have hTa : Tendsto (fun m ↦ T m + a) atTop atTop := tendsto_atTop_add_const_right _ a hT
    have hequiv : (fun m ↦ T m + a) ~[atTop] T :=
      Asymptotics.IsEquivalent.refl.add_isLittleO
        ((Asymptotics.isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hT))))
    have hone := (Asymptotics.isEquivalent_iff_tendsto_one (hpos.mono fun _ h ↦ h.ne')).mp
      (hequiv.mul_log_pow hT r)
    have h := (hF.comp hTa).mul hone
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hTa.eventually_gt_atTop 0, (tendsto_log_atTop.comp hTa).eventually_gt_atTop 0]
      with m h1 h2
    exact div_mul_div_cancel₀ (mul_pos h1 (pow_pos h2 r)).ne'
  have hG : Tendsto (fun m : ℕ ↦ (m : ℝ) / (T m * log (T m) ^ r)) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hshift (-1)) (hshift 1) ?_ ?_
    · filter_upwards [hpos] with m hm
      exact div_le_div_of_nonneg_right (hle m _ (by linarith)) hm.le
    · filter_upwards [hpos] with m hm
      exact div_le_div_of_nonneg_right (hge m _ (by linarith)) hm.le
  have hc0 : 0 ≤ c := ge_of_tendsto hG <| by
    filter_upwards [hpos] with m hm using div_nonneg m.cast_nonneg hm.le
  rcases hc0.eq_or_lt with rfl | hc
  · exact tendsto_natCast_div_mul_log_pow_zero hT hG
  have h := hG.mul ((tendsto_log_div_log_natCast hc hT hG).pow r)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_log_atTop.comp hT).eventually_gt_atTop 0] with m hm
  have hm' : log (T m) ≠ 0 := hm.ne'
  rw [div_pow]
  field
