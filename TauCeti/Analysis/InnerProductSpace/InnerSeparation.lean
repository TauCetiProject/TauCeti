/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Disjoint balls about separated vectors

Say that a vector `a` is separated from a vector `b` by `Δ` when `Δ ≤ ⟪a, a⟫ - ⟪a, b⟫`.
This is the separation of a stored pattern from the other patterns in the modern Hopfield
network of Ramsauer et al.: for a family `X`, the largest `Δ` separating `X i` from every
`X j` with `j ≠ i` is their separation `Δᵢ = min_{j ≠ i} (⟪X i, X i⟫ - ⟪X i, X j⟫)`.

If `a` is separated from `b` and `b` from `a`, both by `Δ`, adding the two inequalities gives
`2 Δ ≤ ‖a - b‖²` (`TauCeti.two_mul_le_norm_sub_sq_of_le_inner_sub`). Hence the closed balls of
radius `r` about `a` and `b` are disjoint once `2 r² < Δ`
(`TauCeti.disjoint_closedBall_of_le_inner_sub`). For a family in which every vector is separated
from every other one by the same `Δ`, the closed balls of radius `r` about its members are
pairwise disjoint (`TauCeti.pairwise_disjoint_closedBall_of_le_inner_sub`), so points chosen in
these balls, one for each member, are distinct
(`TauCeti.injective_of_forall_mem_closedBall_of_le_inner_sub`). In the modern Hopfield network
these points are the fixed points of the update attracting the balls about the stored patterns.

## References

* H. Ramsauer et al., *Hopfield Networks is All You Need*, ICLR 2021, arXiv:2008.02217
  (eq. (5) for the separation and Definition 1 for stored patterns, whose balls are disjoint).
-/

public section

open Function Metric

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `a` is separated from `b` and `b` from `a`, both by `Δ`, then `2 Δ ≤ ‖a - b‖²`. -/
theorem two_mul_le_norm_sub_sq_of_le_inner_sub {a b : E} {Δ : ℝ}
    (hab : Δ ≤ inner ℝ a a - inner ℝ a b) (hba : Δ ≤ inner ℝ b b - inner ℝ b a) :
    2 * Δ ≤ ‖a - b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
  linarith [real_inner_comm a b]

/-- If `a` is separated from `b` and `b` from `a`, both by `Δ`, and `2 r² < Δ`, then the closed
balls of radius `r` about `a` and `b` are disjoint. -/
theorem disjoint_closedBall_of_le_inner_sub {a b : E} {Δ r : ℝ}
    (hab : Δ ≤ inner ℝ a a - inner ℝ a b) (hba : Δ ≤ inner ℝ b b - inner ℝ b a)
    (hr : 2 * r ^ 2 < Δ) : Disjoint (closedBall a r) (closedBall b r) := by
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm, ← two_mul]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  linarith [two_mul_le_norm_sub_sq_of_le_inner_sub hab hba]

/-- If every member of a family `X` is separated from every other member by `Δ`, and
`2 r² < Δ`, then the closed balls of radius `r` about the members of `X` are pairwise
disjoint. -/
theorem pairwise_disjoint_closedBall_of_le_inner_sub {ι : Type*} {X : ι → E} {Δ r : ℝ}
    (hX : ∀ i j, i ≠ j → Δ ≤ inner ℝ (X i) (X i) - inner ℝ (X i) (X j))
    (hr : 2 * r ^ 2 < Δ) : Pairwise (Disjoint on fun i ↦ closedBall (X i) r) :=
  fun i j hij ↦ disjoint_closedBall_of_le_inner_sub (hX i j hij) (hX j i hij.symm) hr

/-- If every member of a family `X` is separated from every other member by `Δ`, and
`2 r² < Δ`, then points `z i` lying in the closed balls of radius `r` about `X i` are pairwise
distinct. -/
theorem injective_of_forall_mem_closedBall_of_le_inner_sub {ι : Type*} {X z : ι → E} {Δ r : ℝ}
    (hX : ∀ i j, i ≠ j → Δ ≤ inner ℝ (X i) (X i) - inner ℝ (X i) (X j))
    (hr : 2 * r ^ 2 < Δ) (hz : ∀ i, z i ∈ closedBall (X i) r) : Injective z := by
  intro i j hij
  by_contra hne
  exact (pairwise_disjoint_closedBall_of_le_inner_sub hX hr hne).ne_of_mem (hz i) (hz j) hij

end TauCeti
