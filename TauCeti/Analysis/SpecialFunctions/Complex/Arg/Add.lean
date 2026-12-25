/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The argument of a sum in the closed upper half-plane

The argument of a sum of two points of the closed upper half-plane is at most the larger of their
arguments. So for every `θ ∈ [0, π]` the points of argument in `[0, θ]` are closed under addition.
That the points of positive argument are closed under addition is `Complex.arg_add_pos`.

## Main results

* `Complex.arg_add_le_max`: `arg (z + w) ≤ max (arg z) (arg w)` when both arguments are nonnegative.
-/

public section

namespace Complex

/-- The argument of a sum of two points of the closed upper half-plane is at most the larger of
their arguments. For points on both sides of the real axis this can fail: the sum of two conjugate
points of negative real part has argument `π`. -/
theorem arg_add_le_max {z w : ℂ} (hz : 0 ≤ arg z) (hw : 0 ≤ arg w) :
    arg (z + w) ≤ max (arg z) (arg w) := by
  wlog h : arg z ≤ arg w generalizing z w
  · rw [add_comm, max_comm]
    exact this hw hz (le_of_not_ge h)
  rw [max_eq_right h]
  rcases eq_or_ne z 0 with rfl | hz₀
  · rw [zero_add]
  rcases eq_or_ne w 0 with rfl | hw₀
  · rwa [add_zero]
  rcases eq_or_ne (z + w) 0 with hzw | hzw
  · rwa [hzw, arg_zero]
  rcases hw.eq_or_lt with hw' | hw'
  · -- both points are nonnegative real numbers
    obtain ⟨hzr, hzi⟩ := arg_eq_zero_iff.1 (hz.antisymm' (h.trans_eq hw'.symm))
    obtain ⟨hwr, hwi⟩ := arg_eq_zero_iff.1 hw'.symm
    rw [← hw', arg_eq_zero_iff.2 ⟨by simpa using add_nonneg hzr hwr, by simp [hzi, hwi]⟩]
  have hzw₀ : 0 ≤ arg (z + w) := arg_nonneg_iff.2 <| by
    simpa using add_nonneg (arg_nonneg_iff.1 hz) (arg_nonneg_iff.1 hw)
  -- the determinants of `z`, `w` and of `z + w`, `w` agree
  rw [arg_le_arg_iff_of_sub_mem_Ioc hz₀ hw₀
    ⟨by linarith [arg_le_pi z], by linarith [arg_le_pi w]⟩] at h
  rw [arg_le_arg_iff_of_sub_mem_Ioc hzw hw₀
    ⟨by linarith [arg_le_pi (z + w)], by linarith [arg_le_pi w]⟩, add_re, add_im]
  linarith

end Complex
