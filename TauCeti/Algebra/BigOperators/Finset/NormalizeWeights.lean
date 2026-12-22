/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field

/-!
# Weight normalization over a division semiring

Dividing each weight in a finite family by the total gives weights that sum to one when
the total is nonzero. When the total vanishes, every normalized weight is zero.
-/

public section

namespace TauCeti

variable {R ι : Type*} [DivisionSemiring R]

/-- Divide each weight by the total, returning zero weights when the total is zero. -/
noncomputable def normalizeWeights [Fintype ι] (x : ι → R) : ι → R :=
  fun i ↦ x i / ∑ j, x j

/-- Each normalized weight is the original weight divided by the total. -/
@[simp]
theorem normalizeWeights_apply [Fintype ι] (x : ι → R) (i : ι) :
    normalizeWeights x i = x i / ∑ j, x j := by
  rfl

/-- Normalizing weights with zero total gives the zero vector. -/
theorem normalizeWeights_eq_zero_of_sum_eq_zero [Fintype ι] {x : ι → R}
    (hx : ∑ i, x i = 0) : normalizeWeights x = 0 := by
  funext i
  simp only [normalizeWeights_apply, hx, div_zero, Pi.zero_apply]

/-- Over a semifield, multiplying all weights by the same nonzero scalar preserves
normalized weights. -/
@[simp]
theorem normalizeWeights_const_mul {R : Type*} [Semifield R] [Fintype ι]
    {c : R} (hc : c ≠ 0) (x : ι → R) :
    normalizeWeights (fun i ↦ c * x i) = normalizeWeights x := by
  funext i
  simp only [normalizeWeights_apply, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- Weights with nonzero total sum to one after normalization. -/
theorem sum_normalizeWeights [Fintype ι] {x : ι → R} (hsum : ∑ i, x i ≠ 0) :
    ∑ i, normalizeWeights x i = 1 := by
  simp only [normalizeWeights_apply, ← Finset.sum_div, div_self hsum]

end TauCeti
