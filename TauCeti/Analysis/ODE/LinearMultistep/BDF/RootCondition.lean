/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.BDF.Basic
public import TauCeti.Analysis.ODE.LinearMultistep.ZeroStability
import TauCeti.Analysis.Complex.AbsMax

/-!
# The root condition for the backward differentiation formulas

The `k`-step backward differentiation formula `TauCeti.bdf k` satisfies the root condition for
`1 ≤ k ≤ 6` (`TauCeti.bdf_rootCondition_of_le_six`), so it is zero-stable. This fails for `k ≥ 7`
by a theorem of Cryer (1972), which is not proved here.

For `z ≠ 0` the formula for the first characteristic polynomial reads `ρ(z) = z ^ k (1 - u) Q(u)`
with `u = 1 / z` and `Q(u) = ∑_(j < k) (1 - u) ^ j / (j + 1)` (`TauCeti.aeval_rho_bdf`). Since
`ρ(0) ≠ 0`, the roots of `ρ` with `|z| ≥ 1` are `z = 1` and the inverses of the zeros of `Q` in the
closed unit disc. The latter do not exist: for `k ≤ 5` the real part of `Q` is at least `1 / 10` on
the unit circle, where it is a polynomial in the real part of `u`, and hence on the disc by the
maximum principle. For `k = 6` the same holds for `(5 + 4 u) Q(u)`.

## Main statements

* `TauCeti.aeval_rho_bdf`: the factorisation of `ρ` at `z ≠ 0`.
* `TauCeti.bdf_rootCondition_of_le_six`: the root condition for `1 ≤ k ≤ 6`.

## References

* C. W. Cryer, *On the instability of high order backward-difference multistep methods*, BIT 12
  (1972), 17–25.
* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959v1, 2024,
  Section 6.3.
* E. Süli, *Numerical solution of ordinary differential equations*, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022, Section 4.2.
-/

public section

open Polynomial Finset

namespace TauCeti

open LinearMultistepMethod

variable {k : ℕ}

/-- The first characteristic polynomial of `bdf k` at an element `z ≠ 0` of a field over
`ℝ`, in terms of `z⁻¹`. -/
theorem aeval_rho_bdf {K : Type*} [Field K] [Algebra ℝ K] (k : ℕ) {z : K} (hz : z ≠ 0) :
    aeval z (bdf k).rho =
      z ^ k * (1 - z⁻¹) * ∑ j ∈ range k, algebraMap ℝ K ((j : ℝ) + 1)⁻¹ * (1 - z⁻¹) ^ j := by
  have hz1 : z - 1 = z * (1 - z⁻¹) := by field_simp
  rw [rho_bdf, map_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hk : z ^ k = z ^ (k - (1 + j)) * z ^ (1 + j) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := mem_range.1 hj; lia)]
  simp only [map_mul, map_pow, aeval_C, aeval_X, map_sub, map_one, hz1, mul_pow, hk,
    Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
  ring

/-- The polynomial inequality on `[-1, 1]` for `k = 5`. -/
private theorem le_five {x : ℝ} (h₁ : -1 ≤ x) (h₂ : x ≤ 1) :
    1 / 10 ≤ 8 * x ^ 4 / 5 - 21 * x ^ 3 / 5 + 89 * x ^ 2 / 30 + 13 * x / 30 + 1 / 5 := by
  have h : 0 ≤ (1 - x) * (1 + x) := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (x ^ 2 - x - 1 / 4), sq_nonneg (x ^ 2 - 5 / 4 * x), sq_nonneg x,
    sq_nonneg (x + 1), mul_nonneg h (sq_nonneg (x + 1)), mul_nonneg h (sq_nonneg x)]

/-- The polynomial inequality on `[-1, 1]` for `k = 6`. -/
private theorem le_six {x : ℝ} (h₁ : -1 ≤ x) (h₂ : x ≤ 1) :
    1 / 10 ≤ -64 * x ^ 6 / 3 + 264 * x ^ 5 / 5 - 68 * x ^ 4 / 5 - 857 * x ^ 3 / 15 +
      447 * x ^ 2 / 10 + 19 * x / 10 + 5 / 3 := by
  have h : 0 ≤ (1 - x) * (1 + x) := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (x ^ 3 - x ^ 2), sq_nonneg (x ^ 3 - x), sq_nonneg (x ^ 2 - x),
    sq_nonneg (x + 1 / 4), mul_nonneg h (sq_nonneg (x ^ 2 - 3 / 2 * x - 1 / 4)),
    mul_nonneg h (sq_nonneg (x ^ 2 - 3 / 2 * x)), mul_nonneg h (sq_nonneg (x ^ 2)),
    mul_nonneg h (sq_nonneg x)]

/-- For `1 ≤ k ≤ 6` there is a differentiable function `g` such that the real part of
`g(u) ∑ (1 - u) ^ j / (j + 1)`, summed over `j < k`, is at least `1 / 10` on the unit circle. -/
private theorem exists_differentiable_le_re (hk : 0 < k) (hk6 : k ≤ 6) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ u : ℂ, ‖u‖ = 1 →
      1 / 10 ≤ (g u * ∑ j ∈ range k, (((j : ℝ) + 1)⁻¹ : ℝ) * (1 - u) ^ j).re := by
  have hcircle {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have hre {u : ℂ} (hu : ‖u‖ = 1) : -1 ≤ u.re ∧ u.re ≤ 1 :=
    abs_le.1 (hu ▸ Complex.abs_re_le_norm u)
  rcases hk6.lt_or_eq with h5 | rfl
  · refine ⟨fun _ ↦ 1, differentiable_const _, fun ⟨x, y⟩ hu ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hre hu
    have hxy := hcircle hu
    simp only at h₁ h₂ hxy
    interval_cases k <;>
      simp only [sum_range_succ, sum_range_zero, zero_add, one_mul, Complex.add_re,
        pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat]
    · norm_num
    · linarith
    · nlinarith [sq_nonneg (x - 7 / 8)]
    · have h : 1 / 10 ≤ -x ^ 3 + 13 * x ^ 2 / 6 - 7 * x / 6 + 1 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h₂) (sq_nonneg (x - 1 / 2)), sq_nonneg (x - 1 / 2)]
      linear_combination h - (3 * x / 4 - 13 / 12) * hxy
    · linear_combination le_five h₁ h₂ -
        (-7 * x ^ 2 / 5 + 63 * x / 20 + y ^ 2 / 5 - 25 / 12) * hxy
  · refine ⟨fun u ↦ 5 + 4 * u, by fun_prop, fun ⟨x, y⟩ hu ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hre hu
    have hxy := hcircle hu
    simp only at h₁ h₂ hxy
    simp only [sum_range_succ, sum_range_zero, zero_add, one_mul, Complex.add_re, Complex.add_im,
      pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    linear_combination le_six h₁ h₂ - (62 * x ^ 4 / 3 - 99 * x ^ 3 / 2 - 32 * x ^ 2 * y ^ 2 / 3 +
      857 * x ^ 2 / 30 + 33 * x * y ^ 2 / 2 + 197 * x / 20 + 2 * y ^ 4 / 3 - 151 * y ^ 2 / 30 -
      127 / 12) * hxy

/-- The cofactor in `TauCeti.aeval_rho_bdf` has no zero in the closed unit disc for
`1 ≤ k ≤ 6`. -/
private theorem sum_mul_one_sub_pow_ne_zero (hk : 0 < k) (hk6 : k ≤ 6) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ∑ j ∈ range k, (((j : ℝ) + 1)⁻¹ : ℝ) * (1 - u) ^ j ≠ 0 := by
  obtain ⟨g, hg, hle⟩ := exists_differentiable_le_re hk hk6
  have h := Complex.norm_le_re_of_forall_mem_frontier_norm_le_re (U := Metric.ball (0 : ℂ) 1)
    (f := fun _ ↦ (1 / 10 : ℂ))
    (g := fun u ↦ g u * ∑ j ∈ range k, (((j : ℝ) + 1)⁻¹ : ℝ) * (1 - u) ^ j) Metric.isBounded_ball
    diffContOnCl_const (hg.mul (by fun_prop)).diffContOnCl (fun w hw ↦ ?_) (z := u) ?_
  · intro h0
    rw [h0, mul_zero, Complex.zero_re] at h
    norm_num at h
  · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
    simpa using hle w hw
  · rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]

/-- **The root condition for the backward differentiation formulas.** For `1 ≤ k ≤ 6` the `k`-step
backward differentiation formula satisfies the root condition. -/
theorem bdf_rootCondition_of_le_six (hk : 0 < k) (hk6 : k ≤ 6) : (bdf k).RootCondition := by
  -- the only root outside the open unit disc is `1`
  have hone {z : ℂ} (hz : aeval z (bdf k).rho = 0) (h1 : 1 ≤ ‖z‖) : z = 1 := by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    simp only [aeval_rho_bdf k hz0, mul_eq_zero, Complex.coe_algebraMap] at hz
    rcases hz with (hz | hz) | hz
    · exact absurd hz (pow_ne_zero k hz0)
    · exact (inv_eq_one.1 (sub_eq_zero.1 hz).symm)
    · exact absurd hz (sum_mul_one_sub_pow_ne_zero hk hk6 (by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ h1))
  refine (bdf k).rootCondition_iff.2 fun z hz ↦ ⟨?_, fun h1 ↦ ?_⟩
  · by_contra! h
    rw [hone hz h.le, norm_one] at h
    exact h.false
  · obtain rfl := hone hz h1.ge
    have hc := ((bdf k).isConsistent_iff.1
      ((bdf k).isConsistent_iff_orderConditions_one.2 ((bdf_orderConditions k).1.mono hk))).2
    rw [sigma_bdf, eval_pow, eval_X, one_pow] at hc
    rw [rootMultiplicity_rho_map_eq_one_iff hz, ← map_one (algebraMap ℝ ℂ),
      aeval_algebraMap_apply_eq_algebraMap_eval, hc, map_one]
    exact one_ne_zero

end TauCeti
