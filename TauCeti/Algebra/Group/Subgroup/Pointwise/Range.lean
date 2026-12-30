/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Joining a subgroup with the range of a homomorphism

When the range normalizes the subgroup, membership in the join can be tested by
multiplying by a single value of the homomorphism. For residue units this lets one
choose a correcting global unit directly, without choosing a subgroup factor first.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] {H : Subgroup G}

/-- If the range of `f` normalizes `H`, an element belongs to their join exactly when
right multiplication by some value of `f` takes it into `H`. -/
theorem mem_sup_range_iff_of_le_normalizer {D : Type*} [Group D] {f : D →* G}
    (hLE : f.range ≤ normalizer H) {g : G} :
    g ∈ H ⊔ f.range ↔ ∃ d, g * f d ∈ H := by
  rw [mem_sup_of_right_le_normalizer_left hLE]
  constructor
  · rintro ⟨x, hx, _, ⟨d, rfl⟩, rfl⟩
    exact ⟨d⁻¹, by rw [map_inv, mul_inv_cancel_right]; exact hx⟩
  · rintro ⟨d, hd⟩
    exact ⟨_, hd, _, ⟨d⁻¹, rfl⟩, by rw [map_inv, mul_inv_cancel_right]⟩

end Subgroup
