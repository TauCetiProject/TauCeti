/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.Simple

/-!
# Simplicity of the Ree groups `²G₂(q)` on the classification list

The Ree index `²G₂(3^(2m+1))` of the classification list carries, through the dispatcher
`TauCeti.ValidLieTypeIndex.Group`, the derived subgroup of the fixed points of the Ree Steinberg
endomorphism modulo its centre. That is the candidate group `TauCeti.ReeG2LieIndex.Group` of the
Ree family, which `TauCeti.ReeG2LieIndex.isSimpleGroup_group` proves simple and
`TauCeti.ReeG2LieIndex.natCard_group` proves of order `q³ (q³ + 1) (q - 1)` with `q = 3^(2m+1)`.
This file reads those results on the dispatcher, for every parameter `m` the validity predicate
retains.

The file follows its counterpart for the Suzuki family,
`TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Suzuki`, whose theorem
`TauCeti.ValidLieTypeIndex.isSimpleGroup_suzuki` reads the simplicity of the Suzuki candidate
group on the dispatcher in the same way.

## Main results

* `TauCeti.ValidLieTypeIndex.isSimpleGroup_reeG2`: the group attached to every valid Ree index of
  type `G₂` is simple.
* `TauCeti.ValidLieTypeIndex.natCard_group_reeG2`: its order is `q³ (q³ + 1) (q - 1)` with
  `q = 3^(2m+1)`; at `m = 1` this is `10073444472`.
-/

public section

namespace TauCeti.ValidLieTypeIndex

/-- **The Ree groups `²G₂(3^(2m+1))` on the classification list are simple.** -/
theorem isSimpleGroup_reeG2 {m : ℕ} (hv : (LieTypeIndex.reeG2 m).Valid) :
    IsSimpleGroup (ValidLieTypeIndex.Group ⟨_, hv⟩) := by
  unfold ValidLieTypeIndex.Group
  rw [steinberg_reeG2]
  exact ReeG2LieIndex.isSimpleGroup_group ⟨⟨_, hv⟩, by simp⟩

/-- **The Ree group `²G₂(q)` on the classification list has order `q³ (q³ + 1) (q - 1)`**, with
`q = 3^(2m+1)`. -/
theorem natCard_group_reeG2 {m : ℕ} (hv : (LieTypeIndex.reeG2 m).Valid) :
    Nat.card (ValidLieTypeIndex.Group ⟨_, hv⟩) =
      (3 ^ (2 * m + 1)) ^ 3 * ((3 ^ (2 * m + 1)) ^ 3 + 1) * (3 ^ (2 * m + 1) - 1) := by
  unfold ValidLieTypeIndex.Group
  rw [steinberg_reeG2]
  exact (ReeG2LieIndex.natCard_group ⟨⟨_, hv⟩, by simp⟩).trans
    (by simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_reeG2])

end TauCeti.ValidLieTypeIndex

end
