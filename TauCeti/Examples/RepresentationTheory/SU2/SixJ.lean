/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.ThreeJ
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.SixJ.Regge

/-!
# Checks for the 6-j symbol through 3-j symbols and for its Regge symmetry

Checks of `TauCeti.SU2.sixJ_eq_sum_threeJ` (DLMF 34.4.1), with a negative control showing that its
sign `(-1)^{k₁ + k₂ + k₃}` is needed, and of `TauCeti.SU2.sixJ_regge` (DLMF 34.5.9), with a
negative control showing that its hypothesis `2 * b' + f = b + c + e` is needed. Recall that
`sixJ a b c d e f` is `{j₁ j₂ j₃; l₁ l₂ l₃}` with
`(a, b, c, d, e, f) = 2(j₁, j₂, j₃, l₁, l₂, l₃)`.

* At `(0, 0, 0, 0, 0, 0)` both sides are `1`.
* At `{0 0 0; ½ ½ ½} = -1/√2` the sum without the sign is `0`.
* `{1 0 1; 1 1 1} = {1 ½ ½; 1 ½ 3/2} = -1/3`, a Regge image that no permutation of the entries
  reaches.
* At `(2, 0, 0, 2, 0, 4)` the equation `2 * b' + f = b + c + e` of `TauCeti.SU2.sixJ_regge` has no
  solution `b'`. With `b' = 0` and the other three equations satisfied, the right side is
  `{1 0 1; 1 1 1} = -1/3`, while the left side is `0`.
-/

public section

open Finset TauCeti.SU2

/-- `sixJ_eq_sum_threeJ` at `(0, 0, 0, 0, 0, 0)`: `1 = 1`. -/
example : sixJ 0 0 0 0 0 0 = 1 ∧
    ∑ i₁ ∈ range 1, ∑ i₂ ∈ range 1, ∑ i₃ ∈ range 1, ∑ k₁ ∈ range 1, ∑ k₂ ∈ range 1,
      ∑ k₃ ∈ range 1, (-1) ^ (k₁ + k₂ + k₃) * threeJ 0 0 0 i₁ i₂ i₃ *
        threeJ 0 0 0 i₁ k₂ (0 - k₃) * threeJ 0 0 0 (0 - k₁) i₂ k₃ *
          threeJ 0 0 0 k₁ (0 - k₂) i₃ = 1 := by
  -- Both sides are computed directly: `{0 0 0; 0 0 0} = 1` and `(0 0 0; 0 0 0) = 1`.
  have h : threeJ 0 0 0 0 0 0 = 1 := by norm_num [threeJ_spin_zero (d := 0) (i := 0) le_rfl]
  refine ⟨?_, ?_⟩
  · rw [sixJ_zero (by decide)]
    norm_num
  · simp [h]

/-- Negative control: `{0 0 0; ½ ½ ½} = -1/√2`, while the sum of `sixJ_eq_sum_threeJ` without the
sign `(-1)^{k₁ + k₂ + k₃}` is `0`. -/
example : sixJ 0 0 0 1 1 1 = -1 / Real.sqrt 2 ∧
    ∑ i₁ ∈ range 1, ∑ i₂ ∈ range 1, ∑ i₃ ∈ range 1, ∑ k₁ ∈ range 2, ∑ k₂ ∈ range 2,
      ∑ k₃ ∈ range 2, threeJ 0 0 0 i₁ i₂ i₃ * threeJ 0 1 1 i₁ k₂ (1 - k₃) *
        threeJ 1 0 1 (1 - k₁) i₂ k₃ * threeJ 1 1 0 k₁ (1 - k₂) i₃ = 0 := by
  -- The 3-j symbols `(½ ½ 0; m₁ m₂ 0)` vanish unless `m₁ + m₂ = 0`, and
  -- `(½ ½ 0; ∓½ ±½ 0) = ∓1/√2`.
  have h₀ : threeJ 1 1 0 0 0 0 = 0 := threeJ_eq_zero_of_notMem_support (by decide)
  have h₁ : threeJ 1 1 0 1 1 0 = 0 := threeJ_eq_zero_of_notMem_support (by decide)
  have h₂ : threeJ 1 1 0 0 1 0 = -1 / Real.sqrt 2 := by
    norm_num [threeJ_spin_zero (d := 1) (i := 0) zero_le_one]
  have h₃ : threeJ 1 1 0 1 0 0 = 1 / Real.sqrt 2 := by
    norm_num [threeJ_spin_zero (d := 1) (i := 1) le_rfl]
  refine ⟨?_, ?_⟩
  · rw [sixJ_swap_rows, sixJ_zero (by decide)]
    norm_num [neg_div]
  · simp only [sum_range_succ, sum_range_zero, zero_add, threeJ_cycle 0 1 1, threeJ_cycle 1 0 1]
    norm_num [h₀, h₁, h₂, h₃]
    ring

/-- `sixJ_regge` at `{1 0 1; 1 1 1}`: `{1 ½ ½; 1 ½ 3/2} = {1 0 1; 1 1 1} = -1/3`.
Negative control: the hypothesis `2 * b' + f = b + c + e` of `sixJ_regge` cannot be dropped. At
`(a, b, c, d, e, f) = (2, 0, 0, 2, 0, 4)` and `(b', c', e', f') = (0, 2, 2, 2)` the other three
hypotheses hold. The left side `sixJ 2 0 0 2 0 4` is `0`, since `(1 0 0)` is not admissible, while
the right side `sixJ 2 0 2 2 2 2` is `-1/3`. -/
example : sixJ 2 1 1 2 1 3 = -1 / 3 ∧ sixJ 2 0 0 2 0 4 = 0 ∧ sixJ 2 0 2 2 2 2 = -1 / 3 := by
  -- `{1 0 1; 1 1 1} = -1/3`, from the value with a vanishing entry.
  have h : sixJ 2 0 2 2 2 2 = -1 / 3 := by
    rw [sixJ_cycle_columns, sixJ_swap_rows, sixJ_zero (by decide),
      show (((2 : ℕ) : ℝ) + 1) * ((2 : ℕ) + 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h' : sixJ 2 0 2 2 2 2 = sixJ 2 1 1 2 1 3 := sixJ_regge rfl rfl rfl rfl
  exact ⟨h'.symm.trans h, sixJ_eq_zero_of_not_isTriad (by decide), h⟩
