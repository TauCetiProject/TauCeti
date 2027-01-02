/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Principal powers under the inversion `z ↦ z⁻¹`

For `z ≠ 0` the principal power of `1 − z⁻¹ = (z − 1) / z` splits as `(z − 1)^p z^{−p}`: off the
real axis the arguments of `z − 1` and `z` have the same sign, so their difference stays in
`(−π, π)`, and on the real axis one of `z` and `(z − 1) / z` is positive. When `-z` lies in the
slit plane, the principal powers of `-z` and `1 - z⁻¹` multiply to that of `1 - z`. On the slit
plane, the derivative of `w ↦ w^s u(w⁻¹)` follows from the chain rule.

## Main results

* `Complex.one_add_ofReal_div_cpow` splits `(1 + x/z)^s` for real `x` and `z` in the slit plane.
* `Complex.one_sub_inv_cpow`: `(1 − z⁻¹)^p = (z − 1)^p z^{−p}` for `z ≠ 0`.
* `Complex.one_add_inv_cpow`: `(1 + z⁻¹)^p = (z + 1)^p z^{-p}` for `z ≠ 0` with `1 + z⁻¹` in the
  slit plane.
* `Complex.neg_cpow_mul_one_sub_inv_cpow`: `(-z)^p (1 - z⁻¹)^p = (1 - z)^p` for `-z` in the slit
  plane.
* `Complex.hasDerivAt_cpow_mul_comp_inv`: the derivative of `w ↦ w^s u(w⁻¹)` on the slit plane,
  `z^{s−1} (s u(z⁻¹) − z⁻¹ u′(z⁻¹))`.

The splitting extends the one proved for `Re z > 1` inside `infinity_wronskian`, and the
derivative follows `iteratedDeriv_two_cpow_mul_recip`, in B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file `DLMF/Hypergeometric/Basic/GaussEquation.lean`.
-/

public section

open Real

namespace Complex

/-- For `z` in the slit plane and real `x`, `arg (x + z) − arg z` lies in `(−π, π]`, so that
`(1 + x/z)^s = (x + z)^s z^{−s}` with principal powers. -/
theorem one_add_ofReal_div_cpow {z : ℂ} (hz : z ∈ slitPlane) (x : ℝ) (s : ℂ) :
    (1 + x / z) ^ s = (x + z) ^ s * z ^ (-s) := by
  have hz0 := slitPlane_ne_zero hz
  have him : ((x : ℂ) + z).im = z.im := by simp
  have hzarg := mem_slitPlane_iff_arg.1 hz
  have harg : arg (x + z) + arg z⁻¹ ∈ Set.Ioc (-π) π := by
    by_cases h : z.im = 0
    · have hzero := arg_eq_zero_iff.mpr ⟨((mem_slitPlane_iff.mp hz).resolve_right
        (not_not.mpr h)).le, h⟩
      rw [arg_inv, ite_eq_right hzarg.1, hzero, neg_zero, add_zero]
      exact arg_mem_Ioc _
    · refine Set.Ioo_subset_Ioc_self (arg_add_arg_mem_Ioo_of_im_mul_nonpos
        (mem_slitPlane_iff.mpr (.inr (him ▸ h))) (inv_mem_slitPlane_iff.mpr hz) ?_)
      rw [him, inv_im, ← mul_div_assoc, mul_neg, ← sq]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (normSq_nonneg _)
  have hbase : 1 + x / z = (x + z) * z⁻¹ := by field_simp; ring
  rw [hbase, mul_cpow harg, inv_cpow _ _ hzarg.1, cpow_neg]

/-- The principal power of `1 − z⁻¹` splits as `(1 − z⁻¹)^p = (z − 1)^p z^{−p}` for every `z ≠ 0`.
(At `z = 0` and `p ≠ 0` the left side is `1` and the right side is `0`.) -/
theorem one_sub_inv_cpow {z : ℂ} (hz : z ≠ 0) (p : ℂ) :
    (1 - z⁻¹) ^ p = (z - 1) ^ p * z ^ (-p) := by
  by_cases h₁ : z - 1 ∈ slitPlane
  · have h := one_add_ofReal_div_cpow (mem_slitPlane_of_sub_one_mem_slitPlane h₁) (-1) p
    simpa only [ofReal_neg, ofReal_one, neg_div, one_div, ← sub_eq_add_neg, neg_add_eq_sub] using h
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

/-- The principal power of `1 + z⁻¹` splits as `(1 + z⁻¹)^p = (z + 1)^p z^{-p}` for `z ≠ 0` with
`1 + z⁻¹` in the slit plane. -/
theorem one_add_inv_cpow {z : ℂ} (hz : z ≠ 0) (h : 1 + z⁻¹ ∈ slitPlane) (p : ℂ) :
    (1 + z⁻¹) ^ p = (z + 1) ^ p * z ^ (-p) := by
  have hz₁ : z + 1 ≠ 0 := by
    intro h₀
    simp [eq_neg_of_add_eq_zero_left h₀] at h
  -- `1 + z⁻¹` is the inverse of `1 - (z + 1)⁻¹ = z / (z + 1)`
  have hinv : 1 + z⁻¹ = (1 - (z + 1)⁻¹)⁻¹ := by
    rw [show 1 - (z + 1)⁻¹ = z / (z + 1) by field_simp; ring, inv_div, add_div,
      div_self hz, one_div]
  rw [hinv] at h ⊢
  rw [inv_cpow _ _ (slitPlane_arg_ne_pi (inv_mem_slitPlane_iff.1 h)), one_sub_inv_cpow hz₁,
    add_sub_cancel_right, mul_inv, ← cpow_neg, ← cpow_neg, neg_neg, mul_comm]

/-- The principal powers of `-z`, `1 - z⁻¹` and `1 - z = -z (1 - z⁻¹)` are compatible when `-z` is
in the slit plane. -/
theorem neg_cpow_mul_one_sub_inv_cpow {z : ℂ} (hz : -z ∈ slitPlane) (p : ℂ) :
    (-z) ^ p * (1 - z⁻¹) ^ p = (1 - z) ^ p := by
  have h := one_add_ofReal_div_cpow hz 1 p
  rw [ofReal_one, one_div, inv_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, cpow_neg] at h
  rw [h, mul_left_comm, mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero hz))),
    mul_one]

/-- The derivative of `w ↦ w^s u(w⁻¹)` at a point `z` of the slit plane where `u` is
differentiable at `z⁻¹`: it is `z^{s−1} (s u(z⁻¹) − z⁻¹ u′(z⁻¹))`. -/
theorem hasDerivAt_cpow_mul_comp_inv {s z : ℂ} {u : ℂ → ℂ} (hz : z ∈ slitPlane)
    (hu : DifferentiableAt ℂ u z⁻¹) :
    HasDerivAt (fun w => w ^ s * u w⁻¹) (z ^ (s - 1) * (s * u z⁻¹ - z⁻¹ * deriv u z⁻¹)) z := by
  have hz₀ := slitPlane_ne_zero hz
  have hp := (hasDerivAt_id z).cpow_const (c := s) hz
  have hi := hu.hasDerivAt.comp z (hasDerivAt_inv hz₀)
  refine (hp.mul hi).congr_deriv ?_
  rw [id, Function.comp_apply, ← mul_cpow_sub_one hz₀ s]
  field_simp
  ring

end Complex
