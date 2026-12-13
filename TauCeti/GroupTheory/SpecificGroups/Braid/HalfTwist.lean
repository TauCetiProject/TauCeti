/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# The half twist on three strands

Conjugation by the positive half twist `TauCeti.BraidGroup.halfTwistThree` exchanges the two
crossings. Its square, the full twist, is therefore central.
-/

public section

namespace TauCeti.BraidGroup

local notation "σ₀" => sigma (n := 3) 0
local notation "σ₁" => sigma (n := 3) 1

/-- The positive half twist on three strands. -/
def halfTwistThree : BraidGroup 3 := σ₀ * σ₁ * σ₀

/-- The word for the half twist starting at the first crossing. -/
theorem halfTwistThree_def : halfTwistThree = σ₀ * σ₁ * σ₀ := (rfl)

/-- The other reduced word for the half twist. -/
theorem halfTwistThree_eq : halfTwistThree = σ₁ * σ₀ * σ₁ :=
  halfTwistThree_def.trans (sigma_braid (.inl rfl))

/-- The half twist exchanges the first crossing with the second. -/
theorem sigma_zero_mul_halfTwistThree : σ₀ * halfTwistThree = halfTwistThree * σ₁ := by
  conv_lhs => rw [halfTwistThree_eq]
  simp only [halfTwistThree_def, mul_assoc]

/-- The half twist exchanges the second crossing with the first. -/
theorem sigma_one_mul_halfTwistThree : σ₁ * halfTwistThree = halfTwistThree * σ₀ := by
  conv_lhs => rw [halfTwistThree_def]
  simp only [halfTwistThree_eq, mul_assoc]

/-- The full twist is the cube of the product of the two crossings. -/
theorem halfTwistThree_sq : halfTwistThree ^ 2 = (σ₀ * σ₁) ^ 3 := by
  rw [sq]
  conv_lhs => lhs; rw [halfTwistThree_def]
  simp only [halfTwistThree_eq, pow_succ, pow_zero, one_mul, mul_assoc]

/-- The full twist on three strands is central. -/
theorem halfTwistThree_sq_mem_center : halfTwistThree ^ 2 ∈ Subgroup.center (BraidGroup 3) := by
  rw [← Subgroup.centralizer_eq_center_of_closure_eq_top closure_range_sigma,
    Subgroup.mem_centralizer_iff]
  rintro _ ⟨i, rfl⟩
  rw [sq, ← mul_assoc, mul_assoc halfTwistThree]
  have hi : ∀ j : Fin (3 - 1), j = 0 ∨ j = 1 := by decide
  rcases hi i with rfl | rfl
  · rw [sigma_zero_mul_halfTwistThree, mul_assoc, sigma_one_mul_halfTwistThree]
  · rw [sigma_one_mul_halfTwistThree, mul_assoc, sigma_zero_mul_halfTwistThree]

end TauCeti.BraidGroup
