/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Vertex
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SuccessorClosure.Successor

/-!
# Examples of vertices of the closure of labelled corners

* The star with four leaves, with only the corners of the leaves active: the closed map has five
  vertices, the four leaves and one extra vertex. The root has no active corner, so it is not a
  vertex of the closed map. The labels do not matter, and the unit-drop condition is not needed.
* A map without active corners: the closed map has no vertices, not even an extra one.
-/

public section

open Equiv Function Set

namespace TauCeti.Examples.SuccessorClosure

open CombinatorialMap

/-- When only the leaves of the star are active, the closed map has the four leaves and one extra
vertex. -/
example (h : Bijective (star.closureRotation starLabel starLeaves)) :
    (star.closureMap starLabel starLeaves h).vertexCount = 5 := by
  -- The rotation of the star fixes the corners of the leaves.
  have hσ {d : Fin 8} (hd : d ∈ starLeaves) : star.σ d = d := by
    rw [star_def, ofFacePerm_σ]
    revert hd
    rw [mem_starLeaves]
    revert d
    decide
  -- The leaves are four different vertices, and the star has one face.
  have hV : InjOn star.vertexOf starLeaves := fun d hd d' _ hdd' ↦ by
    obtain ⟨n, hn⟩ := (star.vertexOf_eq_vertexOf_iff.1 hdd').exists_nat_pow_eq
    rw [← hn, Perm.coe_pow, iterate_fixed (hσ hd)]
  have hF : star.faceOf '' starLeaves = {star.faceOf 1} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, rfl⟩, ?_⟩
    rintro _ ⟨d, -, rfl⟩
    refine star.faceOf_eq_faceOf_iff.2 ?_
    rw [facePerm_star]
    revert d
    decide
  have hcard : starLeaves.ncard = 4 := by
    have hcoe : starLeaves = (({1, 3, 5, 7} : Finset (Fin 8)) : Set (Fin 8)) := by ext; simp
    rw [hcoe, ncard_coe_finset]
    decide
  rw [vertexCount_closureMap h fun d hd ↦ (hσ hd).symm ▸ hd, hV.ncard_image, hcard, hF,
    ncard_singleton]

/-- Without active corners, the closed map has no vertices. -/
example (h : Bijective (star.closureRotation starLabel ∅)) :
    (star.closureMap starLabel ∅ h).vertexCount = 0 := by
  rw [vertexCount_closureMap h (by simp), image_empty, image_empty, ncard_empty, ncard_empty]

end TauCeti.Examples.SuccessorClosure
