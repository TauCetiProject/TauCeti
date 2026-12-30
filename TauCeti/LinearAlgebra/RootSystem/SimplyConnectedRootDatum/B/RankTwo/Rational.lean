/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Positive roots of the rational B₂ system

The positive roots of the rational `B₂` system, built from the assembled datum `B 2`, are those
of the pinned rank-two type `B` datum `TauCeti.DynkinType.typeBSimplyConnectedRootDatum 2`. This
lets the coordinate-table description of the positive roots
(`TauCeti.DynkinType.b2Index_mem_posRoots_iff`) be used for constructions on the rational system,
such as root-subgroup collection and the exceptional isogeny in characteristic two.
-/

public section

namespace TauCeti.DynkinType

/-- **The positive roots of the rational `B₂` system are those of the pinned `B₂` datum.** -/
theorem posRoots_rationalRootSystem_B_two (ht : (B 2).Valid) :
    posRoots ((B 2).rationalRootSystem ht) ((B 2).rationalBase ht) =
      posRoots (typeBSimplyConnectedRootDatum 2) (typeBSimplyConnectedBase 2) := by
  rw [posRoots_rationalRootSystem]
  -- The uniform integral base is transported to the pinned datum by its assembly equation.
  congr 1
  · exact simplyConnectedRootDatum_B 2 ht
  · exact eqRec_heq_iff.mp (heq_of_eq (simplyConnectedBase_B 2 ht))

end TauCeti.DynkinType
