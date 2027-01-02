/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Field.Basic

/-!
# Monotonicity of ratios

Let `b` be a sequence of positive weights in a linearly ordered field. If a sequence `w` satisfies
`w n ≤ b n / b (n + 1) * w (n + 1)` for every `n`, then the ratios `w n / b n` are nondecreasing,
so `w m ≤ b m / b n * w n` whenever `m ≤ n` (`TauCeti.le_div_mul_of_forall_le_div_mul_succ`).
When the weights lie between `1` and `2` and the terms of `w` are nonnegative, every term is
therefore at most twice any later term.

Mazur's construction of basic subsequences uses this comparison with weights decreasing from a
prescribed basis constant `B > 1` to `1`: the loss `b n / b (n + 1) > 1` allowed at each step of
the selection multiplies to at most `b 0 / b n ≤ B`.

The ratio `x / (c * x - d)^2` is antitone where `|d| < c * x`. This controls a factor in the
bound for a single nonstationary cutoff Fourier mode.

For `b ≥ 0` the sum `t + b ^ 2 / t` is strictly increasing on `[b, ∞)`
(`TauCeti.strictMonoOn_add_sq_div`).
-/

public section

namespace TauCeti

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- If `w n ≤ b n / b (n + 1) * w (n + 1)` for positive weights `b`, then the ratios `w n / b n`
are nondecreasing, so `w m ≤ b m / b n * w n` whenever `m ≤ n`. -/
theorem le_div_mul_of_forall_le_div_mul_succ {b w : ℕ → α} (hb : ∀ n, 0 < b n)
    (hw : ∀ n, w n ≤ b n / b (n + 1) * w (n + 1)) {m n : ℕ} (hmn : m ≤ n) :
    w m ≤ b m / b n * w n := by
  have hmono : Monotone fun n ↦ w n / b n := monotone_nat_of_le_succ fun n ↦ by
    have h := hw n
    rw [div_mul_eq_mul_div, le_div_iff₀ (hb (n + 1))] at h
    rw [div_le_div_iff₀ (hb n) (hb (n + 1))]
    linarith
  calc w m = w m / b m * b m := (div_mul_cancel₀ _ (hb m).ne').symm
    _ ≤ w n / b n * b m := mul_le_mul_of_nonneg_right (hmono hmn) (hb m).le
    _ = b m / b n * w n := by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]

/-- The ratio `x / (c * x - d)^2` decreases where `|d| < c * x`. -/
theorem antitoneOn_div_linear_sq {c d : α} :
    AntitoneOn (fun x : α ↦ x / (c * x - d) ^ 2) {x | |d| < c * x} := by
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  have hxD : 0 < c * x - d := sub_pos.mpr ((le_abs_self d).trans_lt hx)
  have hyD : 0 < c * y - d := sub_pos.mpr ((le_abs_self d).trans_lt hy)
  have habs : d ^ 2 ≤ (c * x) * (c * y) := by
    rw [← sq_abs d, pow_two]
    exact mul_le_mul hx.le hy.le (abs_nonneg _) ((abs_nonneg _).trans hx.le)
  apply (div_le_div_iff₀ (sq_pos_of_pos hyD) (sq_pos_of_pos hxD)).mpr
  calc
    y * (c * x - d) ^ 2 ≤ y * (c * x - d) ^ 2 + (y - x) * ((c * x) * (c * y) - d ^ 2) :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr habs))
    _ = x * (c * y - d) ^ 2 := by ring

/-- For `b ≥ 0` the function `t ↦ t + b ^ 2 / t` is strictly increasing on `[b, ∞)`. For `b > 0`
this is a rescaling of `TauCeti.strictMonoOn_add_inv`. -/
theorem strictMonoOn_add_sq_div {b : α} (hb : 0 ≤ b) :
    StrictMonoOn (fun t ↦ t + b ^ 2 / t) (Set.Ici b) := by
  rcases hb.eq_or_lt with rfl | hb
  · exact fun s _ t _ hst ↦ by simpa using hst
  have hscale {t : α} (ht : b ≤ t) : b * (t / b + (t / b)⁻¹) = t + b ^ 2 / t := by
    have := (hb.trans_le ht).ne'
    field_simp
  intro s hs t ht hst
  simpa only [hscale hs, hscale ht] using mul_lt_mul_of_pos_left
    (strictMonoOn_add_inv ((one_le_div hb).2 hs) ((one_le_div hb).2 ht)
      (div_lt_div_of_pos_right hst hb)) hb

end TauCeti
