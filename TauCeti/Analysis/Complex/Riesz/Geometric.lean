/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Complex.DividedDifference

/-!
# A geometric second difference of a scalar Riesz kernel

The scalar identities also apply to finite sums of residues without
any assumption on the order of an entire function.
-/

public section

open Complex

namespace TauCeti

/-- Factor the second difference into the two divided power differences.
At `z = 0` and `z = 1` both sides vanish by the convention for division by zero. -/
theorem riesz_geometric_factorization (x : ℝ) {r : ℝ} (hr : 0 < r)
    (z : ℂ) (m : ℕ) :
    let g (y : ℝ) := (m : ℂ) / (z * (1 - z)) * (y : ℂ) ^ z
    g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x =
      -(m : ℂ) * (x : ℂ) ^ z * r * (((r : ℂ) ^ z - 1) / z) *
        (((r : ℂ) ^ (z - 1) - 1) / (z - 1)) := by
  intro g
  have hd : (m : ℂ) / (z * (1 - z)) = -(m : ℂ) * z⁻¹ * (z - 1)⁻¹ := by
    rw [show 1 - z = -(z - 1) by ring]
    simp only [div_eq_mul_inv, mul_inv, inv_neg]
    ring
  simp only [g, hd, div_eq_mul_inv]
  linear_combination -(m : ℂ) * z⁻¹ * (z - 1)⁻¹ * cpow_geometricSecondDiff_eq_mul x hr z

/-- For `Re z ≤ min 1 σ`, a single term contributes at most
`32 x^σ m / (T + |Im z|)²` to the norm of the geometric second difference. -/
theorem norm_riesz_geometric_term_le {x r σ T : ℝ} {z : ℂ} (m : ℕ)
    (hx : 1 ≤ x) (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T)
    (hstep : T * (r - 1) ≤ 1) (hz : z.re ≤ 1) (hs : z.re ≤ σ) :
    let g (y : ℝ) := (m : ℂ) / (z * (1 - z)) * (y : ℂ) ^ z
    ‖g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x‖ ≤
      32 * x ^ σ * (m / (T + |z.im|) ^ 2) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hr₀ := zero_lt_one.trans_le hr
  have h₁ := norm_cpow_sub_one_div_le_of_mul_sub_le_one hr hr₂ hT hstep hz
  have h₂ := norm_cpow_sub_one_div_le_of_mul_sub_le_one (z := z - 1) hr hr₂ hT hstep
    (by rw [sub_re, one_re]; linarith)
  rw [sub_im, one_im, sub_zero] at h₂
  intro g
  rw [riesz_geometric_factorization x hr₀ z m]
  simp only [norm_mul, norm_neg, norm_natCast, norm_cpow_eq_rpow_re_of_pos hx₀,
    norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
  calc
    _ ≤ m * x ^ σ * 2 * (4 / (T + |z.im|)) * (4 / (T + |z.im|)) := by
      gcongr
    _ = _ := by rw [sq (T + |z.im|), div_mul_eq_div_div]; ring

end TauCeti
