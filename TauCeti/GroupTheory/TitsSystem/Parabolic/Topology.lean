/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The topology of the flag varieties of a Tits system

Let `G` be a group with a topology and a Tits system with Borel subgroup `B`. The flag varieties
of the Tits system are the quotients `G ⧸ P_J` by the standard parabolic subgroups, with the
quotient topology.

## Main results

* `TauCeti.TitsSystem.compactSpace_quotient_standardParabolic`: if `G ⧸ B` is compact, every flag
  variety `G ⧸ P_J` is compact.
-/

public section

namespace TauCeti.TitsSystem

/-- When `G ⧸ B` is compact, every flag variety `G ⧸ P_J` is compact. -/
instance compactSpace_quotient_standardParabolic {G : Type*} [Group G] [TopologicalSpace G]
    {T : TitsSystem G} [CompactSpace (G ⧸ T.subgroupB)] (J : Set T.simple) :
    CompactSpace (G ⧸ T.standardParabolic J) :=
  Subgroup.compactSpace_quotient_of_le (T.subgroupB_le_standardParabolic J)

end TauCeti.TitsSystem
