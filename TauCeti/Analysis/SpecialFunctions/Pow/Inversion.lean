/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The slit plane and principal powers under the inversion `z ↦ z⁻¹`

The slit plane `ℂ \ (-∞, 0]` is invariant under `z ↦ z⁻¹`, and for `z ≠ 0` the principal power of
`1 − z⁻¹ = (z − 1) / z` splits as `(z − 1)^p z^{−p}`: off the real axis the arguments of `z − 1`
and `z` have the same sign, so their difference stays in `(−π, π)`, and on the real axis one of
`z` and `(z − 1) / z` is positive.

## Main results

* `Complex.inv_mem_slitPlane_iff`: `z⁻¹ ∈ slitPlane ↔ z ∈ slitPlane`.
* `Complex.one_sub_inv_cpow`: `(1 − z⁻¹)^p = (z − 1)^p z^{−p}` for `z ≠ 0`.

The splitting extends the one proved for `Re z > 1` inside `infinity_wronskian` in B. Braams,
`lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMF/Hypergeometric/Basic/GaussEquation.lean`.
-/

public section

open Real

namespace Complex

/-- The slit plane `ℂ \ (-∞, 0]` is invariant under inversion. -/
theorem inv_mem_slitPlane_iff {z : ℂ} : z⁻¹ ∈ slitPlane ↔ z ∈ slitPlane := by
  simp only [mem_slitPlane_iff, inv_re, inv_im, neg_div, ne_eq, neg_eq_zero, div_eq_zero_iff,
    normSq_eq_zero]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hn : 0 < normSq z := normSq_pos.mpr hz
    simp only [hz, or_false, div_pos_iff_of_pos_right hn]

/-- The principal power of `1 − z⁻¹` splits as `(1 − z⁻¹)^p = (z − 1)^p z^{−p}` for every `z ≠ 0`.
(At `z = 0` the left side is `1` and the right side is `0^{−p}`.) -/
theorem one_sub_inv_cpow {z : ℂ} (hz : z ≠ 0) (p : ℂ) :
    (1 - z⁻¹) ^ p = (z - 1) ^ p * z ^ (-p) := by
  by_cases h₁ : z - 1 ∈ slitPlane
  · have hπ := slitPlane_arg_ne_pi (mem_slitPlane_of_sub_one_mem_slitPlane h₁)
    -- `z − 1` and `z` have the same imaginary part, so their arguments have the same sign.
    have harg : arg (z - 1) + arg z⁻¹ ∈ Set.Ioc (-π) π := by
      simp only [arg_inv, hπ, ite_false]
      rcases le_or_gt 0 z.im with h | h
      · have h₁ : 0 ≤ arg (z - 1) := arg_nonneg_iff.mpr (by simpa using h)
        have h₀ : 0 ≤ arg z := arg_nonneg_iff.mpr h
        constructor <;> linarith [arg_le_pi (z - 1), lt_of_le_of_ne (arg_le_pi z) hπ]
      · have h₁ : arg (z - 1) < 0 := arg_neg_iff.mpr (by simpa using h)
        have h₀ : arg z < 0 := arg_neg_iff.mpr h
        constructor <;> linarith [neg_pi_lt_arg (z - 1), neg_pi_lt_arg z]
    rw [show 1 - z⁻¹ = (z - 1) * z⁻¹ by field_simp, mul_cpow harg, inv_cpow _ _ hπ, cpow_neg]
  · -- otherwise `z` is a nonzero real number `x ≤ 1`, and one of `x`, `(x − 1) / x` is
    -- nonnegative, so the arguments of `(x − 1) / x` and `x` add up to `0` or `π`
    have him : z.im = 0 := by
      by_contra h
      exact h₁ (mem_slitPlane_iff.mpr (Or.inr (by simpa using h)))
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, ext rfl (by simp [him])⟩
    have hx : x ≠ 0 := by exact_mod_cast hz
    rw [show 1 - (x : ℂ)⁻¹ = ((x - 1) / x : ℝ) by push_cast; field_simp]
    have h := TauCeti.div_cpow_of_arg_div_add_arg_mem (x := ((x - 1 : ℝ) : ℂ)) (y := (x : ℂ))
      (w := p)
    push_cast at h ⊢
    refine h ?_
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_div]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [arg_ofReal_of_nonneg (div_nonneg_of_nonpos (by linarith) hneg.le),
        arg_ofReal_of_neg hneg]
      constructor <;> linarith [pi_pos]
    · rw [arg_ofReal_of_nonneg hpos.le]
      constructor <;> linarith [pi_pos, arg_le_pi (((x - 1) / x : ℝ) : ℂ),
        arg_nonneg_iff.mpr (le_of_eq (ofReal_im ((x - 1) / x)).symm)]

end Complex
