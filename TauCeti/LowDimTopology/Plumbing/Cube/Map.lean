/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cube.Generator

/-!
# Relabelling plumbing cubes along an equivalence

An equivalence `e : V ≃ W` of vertex sets identifies the lattices `V → ℤ` and `W → ℤ`, the
coordinate of `x` at `v` becoming the coordinate of `x ∘ e.symm` at `e v`, and with them the
cubes of the two lattices: `TauCeti.PlumbingCube.map e` sends the cube `(x, S)` to the cube
`(x ∘ e.symm, e(S))`. This relabelling is a bijection on cubes, inverted by `e.symm`, preserves
dimensions, and commutes with taking lower and upper faces. It is the identification of cubes
behind isomorphisms of plumbing graphs and changes of the order of the vertices.

## Main definitions

* `TauCeti.PlumbingCube.map`: the relabelling of a cube along an equivalence of vertex sets.

## Main results

* `TauCeti.PlumbingCube.map_map`, `TauCeti.PlumbingCube.map_symm_map`,
  `TauCeti.PlumbingCube.map_map_symm`: functoriality, and the inverse relabelling.
* `TauCeti.PlumbingCube.map_lowerFace`, `TauCeti.PlumbingCube.map_upperFace`: relabelling commutes
  with taking faces.
* `TauCeti.PlumbingGraph.cubeVertex_comp_symm`: relabelling commutes with taking the vertices of
  a cube.
-/

public section

namespace TauCeti

namespace PlumbingCube

variable {V W X : Type*}

/-- The relabelling of a cube along an equivalence `e : V ≃ W` of vertex sets: the cube `(x, S)`
goes to `(x ∘ e.symm, e(S))`, whose base point has coordinate `x v` at `e v`. -/
def map (e : V ≃ W) (C : PlumbingCube V) : PlumbingCube W where
  base := C.base ∘ e.symm
  directions := C.directions.map e.toEmbedding

/-- The base point of the relabelled cube is the base point of the cube read through `e.symm`. -/
@[simp]
theorem map_base (e : V ≃ W) (C : PlumbingCube V) : (C.map e).base = C.base ∘ e.symm :=
  (rfl)

/-- The directions of the relabelled cube are the images of the directions of the cube. -/
@[simp]
theorem map_directions (e : V ≃ W) (C : PlumbingCube V) :
    (C.map e).directions = C.directions.map e.toEmbedding :=
  (rfl)

/-- The relabelling of a cube given by its base point and directions. -/
theorem map_mk (e : V ≃ W) (x : V → ℤ) (S : Finset V) :
    (⟨x, S⟩ : PlumbingCube V).map e = ⟨x ∘ e.symm, S.map e.toEmbedding⟩ :=
  (rfl)

/-- A vertex is a direction of the relabelled cube exactly when its preimage is a direction of
the cube. -/
theorem apply_mem_map_directions (e : V ≃ W) (C : PlumbingCube V) {v : V} :
    e v ∈ (C.map e).directions ↔ v ∈ C.directions := by
  simp

/-- Relabelling along the identity does nothing. -/
@[simp]
theorem map_refl (C : PlumbingCube V) : C.map (Equiv.refl V) = C := by
  ext1 <;> simp

/-- Relabelling twice is relabelling along the composite. -/
theorem map_map (e : V ≃ W) (f : W ≃ X) (C : PlumbingCube V) :
    (C.map e).map f = C.map (e.trans f) := by
  ext1
  · rfl
  · simp only [map_directions, Finset.map_map, Equiv.trans_toEmbedding]

/-- Relabelling along `e` and then along `e.symm` gives the cube back. -/
@[simp]
theorem map_symm_map (e : V ≃ W) (C : PlumbingCube V) : (C.map e).map e.symm = C := by
  rw [map_map, Equiv.self_trans_symm, map_refl]

/-- Relabelling along `e.symm` and then along `e` gives the cube back. -/
@[simp]
theorem map_map_symm (e : V ≃ W) (D : PlumbingCube W) : (D.map e.symm).map e = D := by
  rw [map_map, Equiv.symm_trans_self, map_refl]

/-- Relabelling is injective on cubes. -/
theorem map_injective (e : V ≃ W) : Function.Injective (map e) :=
  Function.LeftInverse.injective (map_symm_map e)

/-- Relabelling preserves the dimension of a cube. -/
@[simp]
theorem dimension_map (e : V ≃ W) (C : PlumbingCube V) : (C.map e).dimension = C.dimension :=
  Finset.card_map _

variable [DecidableEq V] [DecidableEq W]

/-- Relabelling commutes with erasing a direction. -/
theorem map_eraseDirection (e : V ≃ W) (C : PlumbingCube V) (v : V) :
    (C.eraseDirection v).map e = (C.map e).eraseDirection (e v) := by
  ext1 <;> simp [Finset.map_erase]

/-- Relabelling commutes with taking the lower face in a direction. -/
theorem map_lowerFace (e : V ≃ W) (C : PlumbingCube V) {v : V} (hv : v ∈ C.directions) :
    (C.lowerFace v hv).map e = (C.map e).lowerFace (e v) ((C.apply_mem_map_directions e).2 hv) := by
  rw [lowerFace_def, lowerFace_def, map_eraseDirection]

/-- Relabelling commutes with taking the upper face in a direction: a step along `E_v` becomes a
step along `E_(e v)`. -/
theorem map_upperFace (e : V ≃ W) (C : PlumbingCube V) {v : V} (hv : v ∈ C.directions) :
    (C.upperFace v hv).map e = (C.map e).upperFace (e v) ((C.apply_mem_map_directions e).2 hv) := by
  ext1
  · rw [map_base, upperFace_base, upperFace_base, map_base, Pi.add_comp, Pi.single_comp_equiv,
      Equiv.symm_symm]
  · simp [upperFace_directions, Finset.map_erase]

end PlumbingCube

namespace PlumbingGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Relabelling commutes with taking the vertex of a cube indexed by a set of directions. -/
theorem cubeVertex_comp_symm (e : V ≃ W) (x : V → ℤ) (T : Finset V) :
    cubeVertex (x ∘ e.symm) (T.map e.toEmbedding) = cubeVertex x T ∘ e.symm := by
  have hs : ∀ v, Pi.single (e v) (1 : ℤ) = Pi.single v 1 ∘ e.symm := fun v => by
    rw [Pi.single_comp_equiv, Equiv.symm_symm]
  funext a
  simp only [cubeVertex_def, Finset.sum_map, Equiv.coe_toEmbedding, hs, Function.comp_apply,
    Pi.add_apply, Finset.sum_apply]

end PlumbingGraph

end TauCeti
