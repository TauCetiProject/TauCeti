/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Transitive actions on orbit spaces

An action on `Z` that commutes with the action of a group `K` descends to the space of `K`-orbits
(`MulAction.orbitRel.Quotient.instMulActionOfSMulCommClass`). This file shows that the action on the
orbit space is transitive if the one on `Z` is. In particular a group `G` acts transitively from the
right on `H \ G`, for every subgroup `H`.

## Main results

* `MulAction.orbitRel.Quotient.instIsPretransitiveOfSMulCommClass`: the action on the space of
  orbits is transitive, and its additive version.
-/

public section

namespace MulAction.orbitRel.Quotient

/-- A transitive action on `Z` commuting with the action of `K` descends to a transitive action on
the space of `K`-orbits. For example, right multiplication of `G` on `H \ G` is transitive. -/
@[to_additive /-- A transitive additive action on `Z` commuting with the additive action of `K`
descends to a transitive additive action on the space of `K`-orbits. -/]
instance instIsPretransitiveOfSMulCommClass {L K Z : Type*} [Group K] [MulAction K Z] [SMul L Z]
    [SMulCommClass L K Z] [IsPretransitive L Z] : IsPretransitive L (orbitRel.Quotient K Z) where
  exists_smul_eq p q := by
    induction p, q using Quotient.inductionOn₂ with
    | h z z' =>
      obtain ⟨l, rfl⟩ := MulAction.exists_smul_eq L z z'
      exact ⟨l, smul_mk l z⟩

end MulAction.orbitRel.Quotient
