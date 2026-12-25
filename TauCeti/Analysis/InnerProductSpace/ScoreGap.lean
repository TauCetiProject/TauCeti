/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Perturbing an inner-product score gap

Score each vector `x` of a real inner product space by `⟪x, ξ⟫` against a query `ξ`. At the query
`ξ = a`, a vector `b` scores `⟪a, a⟫ - ⟪a, b⟫` below `a`. If `a` and `b` have norm at most `M`,
moving the query from `a` to `ξ` lowers this gap by at most `2 * M * ‖ξ - a‖`. This is the score
estimate behind the retrieval bounds of modern Hopfield networks.

## Main results

* `TauCeti.real_inner_le_real_inner_sub_add`: if `‖a‖, ‖b‖ ≤ M` and `Δ ≤ ⟪a, a⟫ - ⟪a, b⟫`, then
  `⟪b, ξ⟫ ≤ ⟪a, ξ⟫ - Δ + 2 * M * ‖ξ - a‖`.
-/

public section

namespace TauCeti

open RealInnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Perturbation of a score gap.** If `a` and `b` have norm at most `M` and
`Δ ≤ ⟪a, a⟫ - ⟪a, b⟫`, then for every query `ξ`, `⟪b, ξ⟫ ≤ ⟪a, ξ⟫ - Δ + 2 * M * ‖ξ - a‖`. -/
theorem real_inner_le_real_inner_sub_add {a b : E} {M Δ : ℝ} (ξ : E) (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) (hΔ : Δ ≤ ⟪a, a⟫ - ⟪a, b⟫) :
    ⟪b, ξ⟫ ≤ ⟪a, ξ⟫ - Δ + 2 * M * ‖ξ - a‖ := by
  have hsplit : ⟪b, ξ⟫ - ⟪a, ξ⟫ = ⟪b - a, a⟫ + ⟪b - a, ξ - a⟫ := by
    rw [← inner_add_right, add_sub_cancel, inner_sub_left]
  have hgap : ⟪b - a, a⟫ ≤ -Δ := by
    rw [inner_sub_left, real_inner_comm a b]
    linarith
  have hcross : ⟪b - a, ξ - a⟫ ≤ 2 * M * ‖ξ - a‖ :=
    (real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_right
      ((norm_sub_le_of_le hb ha).trans_eq (two_mul M).symm) (norm_nonneg _)
  linarith

end TauCeti
