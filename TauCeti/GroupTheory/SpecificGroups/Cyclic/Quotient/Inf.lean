/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Quotients by intersections of normal subgroups with cyclic quotients

If `G ⧸ N₁` and `G ⧸ N₂` are cyclic of coprime orders, then `G ⧸ (N₁ ⊓ N₂)` is cyclic: it embeds in
the cyclic group `G ⧸ N₁ × G ⧸ N₂` (`Subgroup.isCyclic_quotient_inf`).
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- If `G ⧸ N₁` and `G ⧸ N₂` are cyclic of coprime orders, `G ⧸ (N₁ ⊓ N₂)` is cyclic. -/
@[to_additive /-- If `G ⧸ N₁` and `G ⧸ N₂` are cyclic of coprime orders, `G ⧸ (N₁ ⊓ N₂)` is
cyclic. -/]
theorem isCyclic_quotient_inf {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal] [IsCyclic (G ⧸ N₁)]
    [IsCyclic (G ⧸ N₂)] (hcop : N₁.index.Coprime N₂.index) : IsCyclic (G ⧸ N₁ ⊓ N₂) := by
  have : IsCyclic ((G ⧸ N₁) × (G ⧸ N₂)) :=
    Group.isCyclic_prod_iff.2 ⟨inferInstance, inferInstance, by
      rwa [← index_eq_card, ← index_eq_card]⟩
  let F := (QuotientGroup.mk' N₁).prod (QuotientGroup.mk' N₂)
  have hker : F.ker = N₁ ⊓ N₂ := by
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
  exact isCyclic_of_injective
    ((QuotientGroup.kerLift F).comp (QuotientGroup.quotientMulEquivOfEq hker).symm.toMonoidHom)
    ((QuotientGroup.kerLift_injective F).comp (MulEquiv.injective _))

end Subgroup
