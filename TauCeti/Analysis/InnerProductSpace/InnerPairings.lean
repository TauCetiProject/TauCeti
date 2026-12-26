/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Triple

/-!
# The alternating sum of the three pairings of four vectors

Four vectors `a, b, c, d` of a real inner product space can be paired in three ways. This file
proves

`⟪a, b⟫ ⟪c, d⟫ - ⟪a, d⟫ ⟪b, c⟫ + ⟪a, c⟫ ⟪b, d⟫ ≤ ‖a‖ ‖b‖ ‖c‖ ‖d‖`.

The left side is the scalar part of the product `a b d c` in the Clifford algebra. The proof does
not use this: the left side is `⟪c, w⟫` for `w = ⟪a, b⟫ d - ⟪a, d⟫ b + ⟪b, d⟫ a`, and `‖a‖² ‖b‖²
‖d‖² - ‖w‖²` is the Gram determinant of `a, b, d`, which is nonnegative
(`Matrix.inner_sq_mul_norm_sq_add_le`). For `a = b` and `c = d`
both sides are `‖a‖² ‖c‖²`.

## Main results

* `TauCeti.inner_mul_inner_sub_add_le_norm_mul_norm`: the inequality above;
  `TauCeti.abs_inner_mul_inner_sub_add_le_norm_mul_norm`: the same for the absolute value.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The alternating sum of the products of the inner products over the three pairings of four
vectors is at most the product of their norms. -/
theorem inner_mul_inner_sub_add_le_norm_mul_norm (a b c d : E) :
    ⟪a, b⟫ * ⟪c, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ + ⟪a, c⟫ * ⟪b, d⟫ ≤ ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  set w : E := ⟪a, b⟫ • d - ⟪a, d⟫ • b + ⟪b, d⟫ • a with hw
  have hc : ⟪a, b⟫ * ⟪c, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ + ⟪a, c⟫ * ⟪b, d⟫ = ⟪c, w⟫ := by
    simp only [hw, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_comm c]
    ring
  have hn : ‖w‖ ≤ ‖a‖ * ‖b‖ * ‖d‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow]
    refine le_of_eq_of_le ?_ (sub_le_iff_le_add.2 (Matrix.inner_sq_mul_norm_sq_add_le a b d))
    simp only [hw, ← real_inner_self_eq_norm_sq, inner_add_right, inner_sub_right, inner_add_left,
      inner_sub_left, real_inner_smul_right, real_inner_smul_left, real_inner_comm a b,
      real_inner_comm a d, real_inner_comm b d]
    ring
  calc _ = ⟪c, w⟫ := hc
    _ ≤ ‖c‖ * ‖w‖ := real_inner_le_norm c w
    _ ≤ ‖c‖ * (‖a‖ * ‖b‖ * ‖d‖) := by gcongr
    _ = _ := by ring

/-- The absolute value of the alternating sum of the products of the inner products over the three
pairings of four vectors is at most the product of their norms. -/
theorem abs_inner_mul_inner_sub_add_le_norm_mul_norm (a b c d : E) :
    |⟪a, b⟫ * ⟪c, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ + ⟪a, c⟫ * ⟪b, d⟫| ≤ ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  refine abs_le'.2 ⟨inner_mul_inner_sub_add_le_norm_mul_norm a b c d, ?_⟩
  have h := inner_mul_inner_sub_add_le_norm_mul_norm a b (-c) d
  simp only [inner_neg_left, inner_neg_right, norm_neg] at h
  linarith

end TauCeti
