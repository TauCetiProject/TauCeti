/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.LebesgueConstant
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import TauCeti.Analysis.Polynomial.LebesgueConstant.Chebyshev

/-!
# Small Lebesgue constants of Chebyshev points

On `[-1, 1]` the Lebesgue constants for two and three Chebyshev points are `√2` and `5 / 3`.
For four through seven points we give rational enclosures of width `0.002`. The values use
the cosecant sum in `TauCeti.lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin`.
Writing each sine as a cosine of the complementary angle reduces the four enclosures
to bounds on ten secants. We bound the cosines by Taylor polynomials of degrees 8 and 10.
-/

public section

namespace TauCeti.Examples.Chebyshev

open Finset Real

/-- The Lebesgue constant for two Chebyshev points on `[-1, 1]`. -/
theorem lebesgueConstant_chebyshevRoot_two :
    lebesgueConstant (-1) 1 (range 2) (chebyshevRoot 2) = √2 := by
  have h : 3 * π / 4 = π - π / 4 := by ring
  norm_num [lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin, sum_range_succ,
    h, sin_pi_sub, sin_pi_div_four]

/-- The Lebesgue constant for three Chebyshev points on `[-1, 1]`. -/
theorem lebesgueConstant_chebyshevRoot_three :
    lebesgueConstant (-1) 1 (range 3) (chebyshevRoot 3) = 5 / 3 := by
  have h : 5 * π / 6 = π - π / 6 := by ring
  have h' : 3 * π / 6 = π / 2 := by ring
  norm_num [lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin, sum_range_succ,
    h, h', sin_pi_sub, sin_pi_div_six]

-- Taylor polynomials at the two rational endpoints for πq.
private theorem inv_cos_pi_mul_bounds :
    ∀ p ∈ ([(3 / 8, 2.6131, 2.6132), (1 / 8, 1.0823, 1.0824),
      (2 / 5, 3.2360, 3.2361), (1 / 5, 1.2360, 1.2361),
      (5 / 12, 3.8636, 3.8638), (1 / 4, 1.4142, 1.4143), (1 / 12, 1.0352, 1.0353),
      (3 / 7, 4.4938, 4.4940), (2 / 7, 1.6038, 1.6039), (1 / 7, 1.1099, 1.1100)] :
      List (ℝ × ℝ × ℝ)), (cos (π * p.1))⁻¹ ∈ Set.Icc p.2.1 p.2.2 := by
  rintro ⟨q, l, u⟩ h
  -- Check the polynomial inequalities at rational arguments before taking reciprocals.
  have hc : 0 < q ∧ q ≤ 1 / 2 ∧ 0 < l ∧ 0 < u ∧
      u⁻¹ ≤ ∑ i ∈ range 6, (-1) ^ i * (3.141593 * q) ^ (2 * i) / (Nat.factorial (2 * i) : ℝ) ∧
      (∑ i ∈ range 5, (-1) ^ i * (3.141592 * q) ^ (2 * i) / (Nat.factorial (2 * i) : ℝ)) ≤ l⁻¹ := by
    fin_cases h <;> norm_num [sum_range_succ, Nat.factorial]
  obtain ⟨h0, hq, hl, hu, ha, hb⟩ := hc
  have hπ : 3.141593 * q ≤ π := by linarith [pi_gt_d6]
  have hqπ := mul_le_mul_of_nonneg_right pi_lt_d6.le h0.le
  have hlo : u⁻¹ ≤ cos (π * q) :=
    ha.trans ((sum_lt_cos (by positivity) (by decide) (by decide)).le.trans
      (cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hqπ))
  have hhi : cos (π * q) ≤ l⁻¹ :=
    (cos_le_cos_of_nonneg_of_le_pi (by positivity) (hqπ.trans hπ)
      (mul_le_mul_of_nonneg_right pi_gt_d6.le h0.le)).trans
      ((cos_le_sum _ (by decide)).trans hb)
  have hp := (inv_pos.mpr hu).trans_le hlo
  exact ⟨(le_inv_comm₀ hl hp).mpr hhi, (inv_le_comm₀ hp hu).mpr hlo⟩

/-- For each row `(n, l, u)`, the Lebesgue constant of the `n` Chebyshev points on
`[-1, 1]` lies in `[l, u]`. -/
theorem lebesgueConstant_chebyshevRoot_mem_Icc {n : ℕ} {l u : ℝ}
    (h : (n, l, u) ∈ [(4, 1.847, 1.849), (5, 1.988, 1.990),
      (6, 2.104, 2.106), (7, 2.202, 2.204)]) :
    lebesgueConstant (-1) 1 (range n) (chebyshevRoot n) ∈ Set.Icc l u := by
  rw [lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin, Set.mem_Icc]
  have hb := inv_cos_pi_mul_bounds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    Set.mem_Icc] at hb
  fin_cases h
  all_goals
    simp only [chebyshevRootAngle_def, sum_range_succ, sum_range_zero, ← cos_pi_div_two_sub,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    ring_nf
    simp only [neg_div, mul_neg, cos_neg, cos_zero, inv_one]
    constructor <;> linarith

end TauCeti.Examples.Chebyshev
