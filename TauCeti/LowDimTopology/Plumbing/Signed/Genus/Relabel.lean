/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cube.Map
public import TauCeti.LowDimTopology.Plumbing.Map
public import TauCeti.LowDimTopology.Plumbing.Signed.Genus.Basic
public import TauCeti.LowDimTopology.Plumbing.Signed.Relabel

/-!
# A change of the vertex order of the integral lattice complex

The integral lattice complex `TauCeti.PlumbingGraph.genusLatticeDifferential` of a plumbing graph
with genus decorations orients its cubes by a linear order of the vertices. This file shows that
the complex does not depend on that order up to the orientation isomorphism: relabelling the
vertices along an equivalence `e : V ≃ W` of linearly ordered vertex sets
(`TauCeti.PlumbingGraph.map`) carries the genus-corrected cube weights to the genus-corrected cube
weights of the relabelled graph (`TauCeti.PlumbingGraph.genusCubeWeight_map`), so the orientation
isomorphism `TauCeti.PlumbingCube.orientationEquiv` intertwines the two differentials. A change of
the vertex order is the case of a vertex set with two linear orders, the second one carried by a
type synonym; the genus-zero case is the oriented lattice differential
`TauCeti.PlumbingGraph.signedLatticeDifferential`.

## Main results

* `TauCeti.PlumbingGraph.genusCubeWeight_map`: relabelling preserves the genus-corrected cube
  weight.
* `TauCeti.PlumbingGraph.genusLatticeDifferential_comp_orientationEquiv`: **a relabelling of the
  vertices, in particular a change of the vertex order, induces the orientation isomorphism** of
  the integral lattice complexes.
* `TauCeti.PlumbingGraph.signedLatticeDifferential_comp_orientationEquiv`: the same in genus zero.

## References

The integral cubical chain model is that of A. Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3.
-/

public section

open Polynomial

namespace TauCeti

namespace PlumbingGraph

variable {V W : Type*} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W] (e : V ≃ W)
  (P : PlumbingGraph V) (k : P.characteristicVectors) (g : V → ℕ)

/-- Relabelling preserves the genus-corrected weight of a lattice edge. -/
@[simp]
theorem genusEdgeWeight_map (x : V → ℤ) (v : V) :
    (P.map e).genusEdgeWeight (P.mapCharacteristic e k) (g ∘ e.symm) (x ∘ e.symm) (e v) =
      P.genusEdgeWeight k g x v := by
  have hx : x ∘ e.symm + Pi.single (e v) 1 = (x + Pi.single v 1) ∘ e.symm := by
    rw [Pi.add_comp, Pi.single_comp_equiv, Equiv.symm_symm]
  rw [genusEdgeWeight_def, genusEdgeWeight_def, hx, characteristicWeight_map,
    characteristicWeight_map, Function.comp_apply, e.symm_apply_apply]

/-- **Relabelling preserves the genus-corrected cube weight.** -/
@[simp]
theorem genusCubeWeight_map (C : PlumbingCube V) :
    (P.map e).genusCubeWeight (P.mapCharacteristic e k) (g ∘ e.symm) (C.map e) =
      P.genusCubeWeight k g C := by
  -- The two weights have the same upper bounds: the edges of the relabelled cube are the
  -- relabelled edges.
  have key : ∀ t, (P.map e).genusCubeWeight (P.mapCharacteristic e k) (g ∘ e.symm) (C.map e) ≤ t ↔
      P.genusCubeWeight k g C ≤ t := fun t => by
    rw [genusCubeWeight_le_iff, genusCubeWeight_le_iff, PlumbingCube.map_base,
      characteristicWeight_map, PlumbingCube.map_directions, Finset.forall_mem_map]
    refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
    rw [← Equiv.coe_toEmbedding, ← Finset.map_erase]
    constructor
    · intro h T hT
      simpa [cubeVertex_comp_symm] using h _ (Finset.map_subset_map.2 hT)
    · intro h T' hT'
      obtain ⟨T, hT, rfl⟩ := Finset.subset_map_iff.1 hT'
      simpa [cubeVertex_comp_symm] using h T hT
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

variable (R : Type*) [CommRing R]

/-- **A relabelling of the vertices induces the orientation isomorphism of the integral lattice
complexes.** For an equivalence `e : V ≃ W` of linearly ordered vertex sets, the orientation
isomorphism intertwines the genus-corrected lattice differential of `P` with that of the
relabelled graph `P.map e`, with the relabelled characteristic covector and genus decorations. A
change of the vertex order is the case of a vertex set with two linear orders. -/
theorem genusLatticeDifferential_comp_orientationEquiv :
    (P.map e).genusLatticeDifferential (P.mapCharacteristic e k) (g ∘ e.symm) R ∘ₗ
        (PlumbingCube.orientationEquiv R[X] e).toLinearMap =
      (PlumbingCube.orientationEquiv R[X] e).toLinearMap ∘ₗ P.genusLatticeDifferential k g R := by
  rw [genusLatticeDifferential_def, genusLatticeDifferential_def]
  exact PlumbingCube.signedWeightedBoundary_comp_orientationEquiv R e (P.genusCubeWeight_map e k g)

/-- **A relabelling of the vertices induces the orientation isomorphism of the oriented lattice
complexes**, the genus-zero case of
`TauCeti.PlumbingGraph.genusLatticeDifferential_comp_orientationEquiv`. -/
theorem signedLatticeDifferential_comp_orientationEquiv :
    (P.map e).signedLatticeDifferential R (P.mapCharacteristic e k) ∘ₗ
        (PlumbingCube.orientationEquiv R[X] e).toLinearMap =
      (PlumbingCube.orientationEquiv R[X] e).toLinearMap ∘ₗ P.signedLatticeDifferential R k := by
  simpa [Pi.zero_comp] using P.genusLatticeDifferential_comp_orientationEquiv e k 0 R

end PlumbingGraph

end TauCeti
