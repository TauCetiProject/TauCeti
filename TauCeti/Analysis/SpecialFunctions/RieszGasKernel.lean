/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities.Pow

/-!
# The interaction kernel of Coulomb and Riesz gases

The interaction kernel of a Riesz gas with exponent `s` is `g(x) = ‖x‖ ^ (-s) / s` for `s ≠ 0`
and `g(x) = -log ‖x‖` for `s = 0`. It takes values in `EReal`, with `g(0) = ⊤` for `0 ≤ s`. The
Coulomb case is `s = d - 2` in dimension `d`. For `s < 0` the kernel is real-valued and bounded
above, and for `s = 0` it is the logarithmic kernel.

## Main definitions

* `TauCeti.gasKernel s x`: the kernel `g(x)`, in `EReal`.
* `TauCeti.gasKernel.kappa s`: the constant `κ_s = max 1 (2 ^ (-s - 1))`, which is `1` for
  `-1 ≤ s` and `2 ^ (-s - 1)` for `s ≤ -1`.

## Main statements

* `TauCeti.kappa_mul_gasKernel_add_le_gasKernel_sub`: for `s < 0`,
  `κ_s (g(x) + g(y)) ≤ g(x - y)`.
* `TauCeti.min_gasKernel_sub_log_two_le`: for `s = 0`, `min (g(x)) (g(y)) - log 2 ≤ g(x - y)`.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194. The two lower
  bounds are [Remark 2.3, (2.1.1)], p. 31.
-/

public section

noncomputable section

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddGroup E]

open Classical in
/-- The interaction kernel `g(x) = ‖x‖ ^ (-s) / s` for `s ≠ 0` and `g(x) = -log ‖x‖` for `s = 0`,
with `g(0) = ⊤` when `0 ≤ s`. -/
def gasKernel (s : ℝ) (x : E) : EReal :=
  if 0 ≤ s ∧ x = 0 then ⊤
  else if s = 0 then ((-Real.log ‖x‖ : ℝ) : EReal)
  else ((‖x‖ ^ (-s) / s : ℝ) : EReal)

/-- For `0 ≤ s`, the kernel is `⊤` at `0`. -/
@[simp]
theorem gasKernel_apply_zero_of_nonneg {s : ℝ} (hs : 0 ≤ s) : gasKernel s (0 : E) = ⊤ := by
  rw [gasKernel, ite_eq_left ⟨hs, rfl⟩]

/-- For `x ≠ 0`, the logarithmic kernel is `g(x) = -log ‖x‖`. -/
@[simp]
theorem gasKernel_zero_apply_of_ne_zero {x : E} (hx : x ≠ 0) :
    gasKernel 0 x = ((-Real.log ‖x‖ : ℝ) : EReal) := by
  rw [gasKernel, ite_eq_right fun h => hx h.2, ite_eq_left rfl]

/-- For `s < 0`, the kernel is real-valued: `g(x) = ‖x‖ ^ (-s) / s`. -/
@[simp]
theorem gasKernel_of_neg {s : ℝ} (hs : s < 0) (x : E) :
    gasKernel s x = ((‖x‖ ^ (-s) / s : ℝ) : EReal) := by
  rw [gasKernel, ite_eq_right fun h => hs.not_ge h.1, ite_eq_right hs.ne]

/-- For `s ≠ 0` and `x ≠ 0`, the kernel is `g(x) = ‖x‖ ^ (-s) / s`. -/
@[simp]
theorem gasKernel_of_ne_zero {s : ℝ} (hs : s ≠ 0) {x : E} (hx : x ≠ 0) :
    gasKernel s x = ((‖x‖ ^ (-s) / s : ℝ) : EReal) := by
  rw [gasKernel, ite_eq_right fun h => hx h.2, ite_eq_right hs]

/-- The real representative of the gas kernel, with value zero at a singular pole. -/
theorem gasKernel_toReal (s : ℝ) (x : E) :
    (gasKernel s x).toReal = if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases lt_or_ge s 0 with hs | hs
    · simp [gasKernel_of_neg hs, hs.ne]
    · by_cases h : s = 0
      · simp [h]
      · simp [gasKernel_apply_zero_of_nonneg hs, h, Real.zero_rpow (neg_ne_zero.mpr h)]
  · by_cases hs : s = 0
    · simp [hs, gasKernel_zero_apply_of_ne_zero hx]
    · simp [hs, gasKernel_of_ne_zero hs hx]

/-- Away from the pole the gas kernel is the coercion of its real representative. -/
@[simp]
theorem coe_toReal_gasKernel_of_ne_zero (s : ℝ) {x : E} (hx : x ≠ 0) :
    ((gasKernel s x).toReal : EReal) = gasKernel s x := by
  by_cases hs : s = 0
  · simp [hs, gasKernel_zero_apply_of_ne_zero hx]
  · simp [gasKernel_of_ne_zero hs hx]

namespace gasKernel

/-- The constant `κ_s = max 1 (2 ^ (-s - 1))`: it is `1` for `-1 ≤ s` and `2 ^ (-s - 1)` for
`s ≤ -1`. -/
def kappa (s : ℝ) : ℝ :=
  max 1 ((2 : ℝ) ^ (-s - 1))

/-- The constant `κ_s` is at least `1`. -/
theorem one_le_kappa (s : ℝ) : 1 ≤ kappa s :=
  le_max_left _ _

/-- For `-1 ≤ s`, `κ_s = 1`. -/
@[simp]
theorem kappa_of_neg_one_le {s : ℝ} (hs : -1 ≤ s) : kappa s = 1 :=
  max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))

/-- For `s ≤ -1`, `κ_s = 2 ^ (-s - 1)`. -/
@[simp]
theorem kappa_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : kappa s = (2 : ℝ) ^ (-s - 1) :=
  max_eq_right (Real.one_le_rpow one_le_two (by linarith))

end gasKernel

open gasKernel in
/-- **Lower bound of the kernel for `s < 0`**: `κ_s (g(x) + g(y)) ≤ g(x - y)`. Equivalently,
`‖x - y‖ ^ (-s) ≤ κ_s (‖x‖ ^ (-s) + ‖y‖ ^ (-s))`. -/
theorem kappa_mul_gasKernel_add_le_gasKernel_sub {s : ℝ} (hs : s < 0) (x y : E) :
    (kappa s : EReal) * (gasKernel s x + gasKernel s y) ≤ gasKernel s (x - y) := by
  simp only [gasKernel_of_neg hs]
  norm_cast
  rw [← add_div, ← mul_div_assoc, div_le_div_right_of_neg hs]
  have hsub : ‖x - y‖ ^ (-s) ≤ (‖x‖ + ‖y‖) ^ (-s) :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x y) (by linarith)
  refine hsub.trans ?_
  rcases le_total (-1) s with h | h
  · -- for `-s ≤ 1` the map `t ↦ t ^ (-s)` is subadditive
    exact (Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg y) (by linarith)
      (by linarith)).trans (le_mul_of_one_le_left (by positivity) (one_le_kappa s))
  · -- for `1 ≤ -s` this is the power mean inequality
    rw [kappa_of_le_neg_one h]
    exact Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg x) (norm_nonneg y) (by linarith)

end Seminormed

section Normed

variable {E : Type*} [NormedAddGroup E]

/-- **Lower bound of the logarithmic kernel**: `min (g(x)) (g(y)) - log 2 ≤ g(x - y)` for
`s = 0`. -/
theorem min_gasKernel_sub_log_two_le (x y : E) :
    min (gasKernel 0 x) (gasKernel 0 y) - (Real.log 2 : ℝ) ≤ gasKernel 0 (x - y) := by
  rcases eq_or_ne (x - y) 0 with hxy | hxy
  · rw [hxy, gasKernel_apply_zero_of_nonneg le_rfl]
    exact le_top
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 hxy
  -- if `‖z‖` bounds `‖x‖` and `‖y‖`, then `‖x - y‖ ≤ 2 ‖z‖`, so `g(z) - log 2 ≤ g(x - y)`
  have key : ∀ z : E, ‖x‖ ≤ ‖z‖ → ‖y‖ ≤ ‖z‖ →
      gasKernel 0 z - (Real.log 2 : ℝ) ≤ gasKernel 0 (x - y) := by
    intro z hx hy
    have h2 : ‖x - y‖ ≤ 2 * ‖z‖ := by linarith [norm_sub_le x y]
    have hz : 0 < ‖z‖ := by linarith
    have hlog := Real.log_le_log hpos h2
    rw [Real.log_mul two_ne_zero hz.ne'] at hlog
    rw [gasKernel_zero_apply_of_ne_zero (norm_pos_iff.1 hz),
      gasKernel_zero_apply_of_ne_zero hxy, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact (EReal.sub_le_sub (min_le_right _ _) le_rfl).trans (key y h le_rfl)
  · exact (EReal.sub_le_sub (min_le_left _ _) le_rfl).trans (key x le_rfl h)

end Normed

end TauCeti
