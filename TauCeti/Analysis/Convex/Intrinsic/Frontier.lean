/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Intrinsic frontiers of sets with full affine span

For a set that affinely spans the ambient space, the intrinsic frontier is the ambient frontier.
-/

public section

open Set

namespace TauCeti

/-- The intrinsic frontier of a set with full affine span equals its ambient frontier. -/
theorem intrinsicFrontier_eq_frontier_of_affineSpan_eq_top {𝕜 V P : Type*}
    [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P] [TopologicalSpace P]
    {s : Set P} (hspan : affineSpan 𝕜 s = ⊤) :
    intrinsicFrontier 𝕜 s = frontier s := by
  rw [intrinsicFrontier, hspan]
  let A : Set P := (⊤ : AffineSubspace 𝕜 P)
  have hA : A = univ := AffineSubspace.top_coe 𝕜 V P
  -- The affine-subspace subtype and its carrier subtype have the same elements and topology.
  change Subtype.val '' frontier (Subtype.val ⁻¹' s : Set A) = frontier s
  have hopen : IsOpen A := hA.symm ▸ isOpen_univ
  rw [← hopen.isOpenMap_subtypeVal.preimage_frontier_eq_frontier_preimage continuous_subtypeVal s,
    Subtype.image_preimage_coe, hA, univ_inter]

end TauCeti
