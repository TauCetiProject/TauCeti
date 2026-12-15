/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Suzuki.Perfect
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Suzuki.Presentation

/-!
# Perfectness of the permutation model of `Suz`

The permutation model `TauCeti.Sporadic.Suz` of the sporadic Suzuki group on `1782` points is
perfect, because the exact presented group `TauCeti.SporadicName.Suz.Group` is
(`TauCeti.Sporadic.isPerfect_group_Suz`) and maps onto it
(`TauCeti.Sporadic.exists_surjective_Suz`). Neither the order of the model nor the injectivity of
that map is used.

The argument is that of `TauCeti.Sporadic.isPerfect_McL` in
`TauCeti.GroupTheory.SpecificGroups.Sporadic.McLaughlin.Perfect`.

## Main results

* `TauCeti.Sporadic.isPerfect_Suz`: the permutation model on `1782` points is perfect.
-/

public section

namespace TauCeti.Sporadic

/-- The permutation model of the sporadic Suzuki group on `1782` points is perfect. -/
instance isPerfect_Suz : Group.IsPerfect Suz := by
  obtain ⟨f, hf⟩ := exists_surjective_Suz
  exact Group.IsPerfect.ofSurjective hf

end TauCeti.Sporadic
