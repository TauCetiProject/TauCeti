/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.ZModFour
public import TauCeti.Topology.Algebra.GroupExtension.LocalSplitChart

import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# A local split chart without a splitting

The extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1` of discrete groups is a topological extension. It has a
local split chart, because its kernel is discrete, but it has no homomorphic section. So the open
subgroup of a local split chart cannot always be the whole quotient. Here it is always trivial.
-/

public section

namespace TauCeti.Examples.LocalSplitChart

/-- The extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1` as a topological extension of discrete groups. -/
def zmodFour : TopologicalExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4))
    (Multiplicative (ZMod 2)) where
  toGroupExtension := zmodFourExtension
  isEmbedding_inl := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_of_discreteTopology zmodFourExtension.inl_injective
    fun _ _ ↦ isOpen_discrete _).isEmbedding
  isQuotientMap_rightHom := IsOpenMap.isQuotientMap (fun _ _ ↦ isOpen_discrete _)
    continuous_of_discreteTopology zmodFourExtension.rightHom_surjective

/-- The underlying extension of groups is `TauCeti.zmodFourExtension`. -/
@[simp]
theorem zmodFour_toGroupExtension : zmodFour.toGroupExtension = zmodFourExtension :=
  (rfl)

/-- The extension `ℤ/4` has a local split chart. -/
theorem nonempty_localSplitChart_zmodFour : Nonempty zmodFour.LocalSplitChart :=
  zmodFour.nonempty_localSplitChart

/-- Every local split chart of the extension `ℤ/4` is defined over the trivial subgroup only: over
the whole quotient it would be a homomorphic section. -/
theorem domain_eq_bot (c : zmodFour.LocalSplitChart) :
    (c.domain : Subgroup (Multiplicative (ZMod 2))) = ⊥ := by
  have : Fact (Nat.card (Multiplicative (ZMod 2))).Prime := ⟨by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Nat.prime_two⟩
  refine (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right fun h ↦ ?_
  obtain ⟨s, -⟩ := zmodFour.exists_localSplitChart_domain_eq_top_iff.1
    ⟨c, OpenSubgroup.toSubgroup_injective h⟩
  exact isEmpty_splitting_zmodFourExtension.elim s

end TauCeti.Examples.LocalSplitChart
