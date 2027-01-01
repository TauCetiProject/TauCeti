/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Positive roots of the rational type `B` systems

The positive roots of the rational system of type `Bₙ`, built from the assembled datum `B n`, are
those of the pinned type `B` datum `TauCeti.DynkinType.typeBSimplyConnectedRootDatum n`. This lets
descriptions of the positive roots in the coordinates of the pinned datum be used for constructions
on the rational system. In rank two, the coordinate table
`TauCeti.DynkinType.b2Index_mem_posRoots_iff` is used in this way for root-subgroup collection and
for the exceptional isogeny in characteristic two.
-/

public section

namespace TauCeti.DynkinType

/-- **The positive roots of the rational system of type `Bₙ` are those of the pinned type `B`
datum.** -/
theorem posRoots_rationalRootSystem_B (n : ℕ) (ht : (B n).Valid) :
    posRoots ((B n).rationalRootSystem ht) ((B n).rationalBase ht) =
      posRoots (typeBSimplyConnectedRootDatum n) (typeBSimplyConnectedBase n) := by
  rw [posRoots_rationalRootSystem]
  -- The uniform integral base is transported to the pinned datum by its assembly equation.
  congr 1
  · exact simplyConnectedRootDatum_B n ht
  · exact eqRec_heq_iff.mp (heq_of_eq (simplyConnectedBase_B n ht))

end TauCeti.DynkinType
