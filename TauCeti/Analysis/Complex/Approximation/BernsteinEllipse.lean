/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Field
import TauCeti.Algebra.Order.Field.Basic

/-!
# Bernstein ellipses

We define `bernsteinEllipse` by the sum of distances to its foci. Its openness, nesting,
real interval inclusion and Joukowski membership are given by `isOpen_bernsteinEllipse`,
`bernsteinEllipse_mono`, `ofReal_mem_bernsteinEllipse_of_mem_Icc` and
`joukowski_mem_bernsteinEllipse_iff`. The parameter can be inverted by
`bernsteinEllipse_inv`, and the nesting and Joukowski criteria use `strictMonoOn_add_inv`
for the focal-distance threshold. For `1 ≤ ρ`,
`ofReal_mem_bernsteinEllipse_iff` and `ofReal_mul_I_mem_bernsteinEllipse_iff` give exact
membership criteria for real points `α` with `1 ≤ α` and imaginary points `β * Complex.I` with
`0 ≤ β`, respectively. Analyticity on Bernstein ellipses controls the decay of Chebyshev
coefficients and the convergence rate of polynomial approximation (Trefethen, Chapter 8).

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Chapter 8.
-/

public section

namespace TauCeti

/-- The open Bernstein ellipse with foci `1` and `-1` in `ℂ` is the strict sublevel set
of the sum of focal distances at `ρ + ρ⁻¹`.
Use `mem_bernsteinEllipse_iff` to simplify membership without unfolding the set itself. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  {z | ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹}

/-- A point belongs to `bernsteinEllipse ρ` if and only if its distances to the two foci
sum to less than `ρ + ρ⁻¹`. -/
@[simp] theorem mem_bernsteinEllipse_iff {ρ : ℝ} {z : ℂ} :
    z ∈ bernsteinEllipse ρ ↔ ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹ :=
  Iff.rfl

/-- Inverting the parameter of a Bernstein ellipse leaves its focal-distance threshold unchanged. -/
@[simp] theorem bernsteinEllipse_inv (ρ : ℝ) : bernsteinEllipse ρ⁻¹ = bernsteinEllipse ρ := by
  ext z
  simp only [mem_bernsteinEllipse_iff, inv_inv, add_comm ρ⁻¹ ρ]

/-- The strict focal-distance inequality defining `bernsteinEllipse ρ` gives an open set. -/
theorem isOpen_bernsteinEllipse (ρ : ℝ) : IsOpen (bernsteinEllipse ρ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- Bernstein ellipses are nested as their parameter increases from `1`. -/
theorem bernsteinEllipse_mono {ρ σ : ℝ} (hρ : 1 ≤ ρ) (hρσ : ρ ≤ σ) :
    bernsteinEllipse ρ ⊆ bernsteinEllipse σ := by
  intro z hz
  rw [mem_bernsteinEllipse_iff] at hz ⊢
  exact hz.trans_le (strictMonoOn_add_inv.monotoneOn hρ (hρ.trans hρσ) hρσ)

/-- Every real point in `[-1, 1]` lies in the Bernstein ellipse of parameter `ρ > 1`. -/
theorem ofReal_mem_bernsteinEllipse_of_mem_Icc {ρ x : ℝ} (hρ : 1 < ρ)
    (hx : x ∈ Set.Icc (-1) 1) : (x : ℂ) ∈ bernsteinEllipse ρ := by
  have hbound : (1 : ℝ) + 1⁻¹ < ρ + ρ⁻¹ :=
    strictMonoOn_add_inv (Set.mem_Ici.mpr le_rfl) hρ.le hρ
  rw [mem_bernsteinEllipse_iff]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2),
    abs_of_nonneg (by linarith only [hx.1] : 0 ≤ x + 1)]
  rw [inv_one] at hbound
  linarith only [hbound]

/-- For `1 ≤ ρ` and `1 ≤ ‖w‖`, the Joukowski image of `w` is in the Bernstein ellipse
exactly when `‖w‖ < ρ`. -/
@[simp high] theorem joukowski_mem_bernsteinEllipse_iff {ρ : ℝ} {w : ℂ}
    (hρ : 1 ≤ ρ) (hw : 1 ≤ ‖w‖) :
    (w + w⁻¹) / 2 ∈ bernsteinEllipse ρ ↔ ‖w‖ < ρ := by
  have hw₀ : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hne : w ≠ 0 := norm_pos_iff.mp hw₀
  have hsub : (w + w⁻¹) / 2 - 1 = (w - 1) ^ 2 / (2 * w) := by
    field
  have hadd : (w + w⁻¹) / 2 + 1 = (w + 1) ^ 2 / (2 * w) := by
    field
  have hpar : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * (‖w‖ ^ 2 + 1) := by
    simpa only [add_comm (‖w + 1‖ ^ 2), norm_one, one_pow] using
      parallelogram_law_with_norm ℂ w (1 : ℂ)
  rw [mem_bernsteinEllipse_iff, hsub, hadd]
  simp only [norm_div, norm_pow, norm_mul, Complex.norm_two, ← add_div, hpar]
  have hquot : 2 * (‖w‖ ^ 2 + 1) / (2 * ‖w‖) = ‖w‖ + ‖w‖⁻¹ := by
    field_simp [hw₀.ne']
  rw [hquot]
  exact strictMonoOn_add_inv.lt_iff_lt hw hρ

/-- For `1 ≤ α`, the sum of the focal distances at `α` is `2 * α`, so membership in
`bernsteinEllipse ρ` is equivalent to `2 * α < ρ + ρ⁻¹`. -/
theorem ofReal_mem_bernsteinEllipse_iff_two_mul_lt {ρ α : ℝ} (hα : 1 ≤ α) :
    (α : ℂ) ∈ bernsteinEllipse ρ ↔ 2 * α < ρ + ρ⁻¹ := by
  have hα₀ : 0 ≤ α := zero_le_one.trans hα
  have hnorm : ‖(α : ℂ) - 1‖ + ‖(α : ℂ) + 1‖ = 2 * α := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hα),
      abs_of_nonneg (add_nonneg hα₀ zero_le_one)]
    ring
  rw [mem_bernsteinEllipse_iff, hnorm]

/-- For `1 ≤ ρ` and `1 ≤ α`, the real point `α` belongs to `bernsteinEllipse ρ`
exactly when `α + Real.sqrt (α ^ 2 - 1) < ρ`. -/
@[simp high] theorem ofReal_mem_bernsteinEllipse_iff {ρ α : ℝ} (hρ : 1 ≤ ρ) (hα : 1 ≤ α) :
    (α : ℂ) ∈ bernsteinEllipse ρ ↔ α + Real.sqrt (α ^ 2 - 1) < ρ := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hsq : 2 * α < ρ + ρ⁻¹ ↔ α ^ 2 - 1 < (ρ - α) ^ 2 := by
    rw [← mul_lt_mul_iff_left₀ hρ₀, add_mul, inv_mul_cancel₀ hρ₀.ne']
    constructor <;> intro h <;> nlinarith only [h]
  rw [ofReal_mem_bernsteinEllipse_iff_two_mul_lt hα, ← lt_sub_iff_add_lt']
  constructor
  · intro h
    have hinv : ρ⁻¹ ≤ ρ := (inv_le_one_of_one_le₀ hρ).trans hρ
    have hpos : 0 < ρ - α := by linarith only [h, hinv]
    exact (Real.sqrt_lt' hpos).mpr (hsq.mp h)
  · intro h
    have hpos : 0 < ρ - α := (Real.sqrt_nonneg _).trans_lt h
    exact hsq.mpr ((Real.sqrt_lt' hpos).mp h)

/-- For `1 ≤ ρ` and `0 ≤ β`, the imaginary point `β * Complex.I` belongs to
`bernsteinEllipse ρ` exactly when `β + Real.sqrt (β ^ 2 + 1) < ρ`. -/
@[simp high] theorem ofReal_mul_I_mem_bernsteinEllipse_iff {ρ β : ℝ} (hρ : 1 ≤ ρ) (hβ : 0 ≤ β) :
    (β : ℂ) * Complex.I ∈ bernsteinEllipse ρ ↔ β + Real.sqrt (β ^ 2 + 1) < ρ := by
  have hminus : ‖(β : ℂ) * Complex.I - 1‖ = Real.sqrt (β ^ 2 + 1) := by
    rw [sub_eq_add_neg, add_comm, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      Complex.norm_add_mul_I]
    norm_num only [neg_sq, one_pow, add_comm]
  have hplus : ‖(β : ℂ) * Complex.I + 1‖ = Real.sqrt (β ^ 2 + 1) := by
    rw [add_comm, ← Complex.ofReal_one, Complex.norm_add_mul_I]
    norm_num only [one_pow, add_comm]
  set α := Real.sqrt (β ^ 2 + 1) with hαdef
  have hα : 1 ≤ α := by
    rw [hαdef]
    exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg β])
  have hsq : α ^ 2 = β ^ 2 + 1 := by rw [hαdef, Real.sq_sqrt (by positivity)]
  have hroot : Real.sqrt (α ^ 2 - 1) = β := by
    rw [hsq, add_sub_cancel_right, Real.sqrt_sq hβ]
  have hmem : (β : ℂ) * Complex.I ∈ bernsteinEllipse ρ ↔ (α : ℂ) ∈ bernsteinEllipse ρ := by
    rw [mem_bernsteinEllipse_iff, hminus, hplus, ← two_mul,
      ofReal_mem_bernsteinEllipse_iff_two_mul_lt hα]
  rw [hmem, ofReal_mem_bernsteinEllipse_iff hρ hα, hroot, add_comm α β]

end TauCeti
