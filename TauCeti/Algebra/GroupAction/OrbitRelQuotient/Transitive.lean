/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Transitive actions on orbit spaces

An action of `L` on `Z` that commutes with the action of a group `K` induces an action of `L` on
the space of `K`-orbits (`MulAction.orbitRel.Quotient.instMulActionOfSMulCommClass`). If the action
on `Z` is transitive, so is the induced one. For instance a group `G` acts transitively on `Γ \ G`
by right translation, for every subgroup `Γ`.

## Main results

* `MulAction.orbitRel.Quotient.instIsPretransitiveOfSMulCommClass`: the induced action of a
  pretransitive action is pretransitive, with its additive version.
-/

public section

namespace MulAction.orbitRel.Quotient

variable {L K Z : Type*} [Group K] [MulAction K Z]

/-- If a pretransitive action on `Z` commutes with the action of `K`, then its action on the space
of `K`-orbits is pretransitive. For instance `G` acts transitively on `Γ \ G` by right
translation. -/
@[to_additive /-- If a pretransitive additive action on `Z` commutes with the additive action of
`K`, then its action on the space of `K`-orbits is pretransitive. -/]
instance instIsPretransitiveOfSMulCommClass [SMul L Z] [SMulCommClass L K Z]
    [IsPretransitive L Z] : IsPretransitive L (orbitRel.Quotient K Z) where
  exists_smul_eq q q' := by
    induction q using Quotient.inductionOn with | h z
    induction q' using Quotient.inductionOn with | h z'
    obtain ⟨l, rfl⟩ := exists_smul_eq L z z'
    exact ⟨l, smul_mk l z⟩

end MulAction.orbitRel.Quotient
