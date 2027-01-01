/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cube.Face.Basic
public import TauCeti.LowDimTopology.Plumbing.Weight.Polarization

/-!
# The cube-weight recursion in a plumbing lattice

The lattice-homology cube weight `characteristicCubeWeight k x S` is the maximum of the point
weights `χ_k` over the `2 ^ |S|` vertices of the cube with base point `x` and directions `S`
(`Cube/Weight/Basic`). The two faces of this cube in a direction `v ∈ S` are themselves cubes one
dimension lower: the lower face is the cube based at `x` with directions `S.erase v`, and the
upper face is the cube based at `x + E_v` with directions `S.erase v` (`Cube/Face/Basic`). Every
vertex of the ambient cube belongs to exactly one of the two faces, according to whether its
direction subset contains `v`, so the vertex set splits as a union of the two face vertex sets.

Taking the maximum over this splitting turns the cube weight into a recursion: the cube weight is
the larger of its two face weights,

`characteristicCubeWeight k x S =
  max (characteristicCubeWeight k x (S.erase v))
    (characteristicCubeWeight k (x + E_v) (S.erase v))`.

This is the cubical recursion underneath Némethi's lattice-homology differential. Its immediate
consequence is that, in any direction, at least one of the two face exponents vanishes: since the
cube weight equals the larger face weight, the difference to that face is zero. The face exponents
are the `U`-powers attached to the two faces in the lattice-homology differential, so this records
that the two opposite codimension-one faces in a direction never both carry a positive `U`-power.

## Main results

* `TauCeti.PlumbingGraph.cubeVertices_eq_union_erase`: the vertices of a cube split, along a
  direction `v ∈ S`, into the vertices of its lower face and the vertices of its upper face.
* `TauCeti.PlumbingGraph.characteristicCubeWeight_eq_max_erase`: the cube weight is the maximum of
  its lower- and upper-face weights in any direction `v ∈ S`.
* `TauCeti.PlumbingGraph.characteristicCubeWeight_insert_eq_max`: the dual "add a direction" form,
  expressing the weight of an enlarged cube as the maximum of the two faces in the new direction.
* `TauCeti.PlumbingGraph.characteristicCubeWeight_insert_eq_of_le` and
  `TauCeti.PlumbingGraph.characteristicCubeWeight_sub_single_insert_eq_of_le`: criteria for a cube
  to keep its weight when it is enlarged by a direction, upwards or downwards.
* `TauCeti.PlumbingGraph.min_characteristicFaceExponent_eq_zero`: in any direction, the smaller of
  the lower- and upper-face exponents is zero.

## References

The recursive maximum and the resulting `U`-exponent bookkeeping are standard in Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841).
-/

public section

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [DecidableEq (V → ℤ)]

/-- The vertices of a cube split along a direction `v ∈ S` into the vertices of its two faces: a
vertex whose direction subset avoids `v` lies in the lower face (same base point, directions
`S.erase v`), while a vertex whose direction subset contains `v` lies in the upper face (base
point `x + E_v`, directions `S.erase v`). -/
theorem cubeVertices_eq_union_erase {S : Finset V} {v : V} (hv : v ∈ S) (x : V → ℤ) :
    cubeVertices x S =
      cubeVertices x (S.erase v) ∪ cubeVertices (x + Pi.single v (1 : ℤ)) (S.erase v) := by
  apply Finset.Subset.antisymm
  · intro y hy
    rw [mem_cubeVertices] at hy
    obtain ⟨T, hTS, rfl⟩ := hy
    rw [Finset.mem_union]
    by_cases hvT : v ∈ T
    · refine Or.inr ?_
      rw [mem_cubeVertices]
      refine ⟨T.erase v, Finset.erase_subset_erase v hTS, ?_⟩
      rw [cubeVertex_add_single_eq_insert (Finset.notMem_erase v T), Finset.insert_erase hvT]
    · refine Or.inl ?_
      rw [mem_cubeVertices]
      exact ⟨T, Finset.subset_erase.mpr ⟨hTS, hvT⟩, rfl⟩
  · rw [Finset.union_subset_iff]
    exact ⟨cubeVertices_subset (Finset.erase_subset v S) x, cubeVertices_upperFace_subset hv⟩

variable [Fintype V] (P : PlumbingGraph V) (k : P.characteristicVectors)

/-- The cube weight is the maximum of its two face weights in any direction `v ∈ S`: the lower
face (base point `x`, directions `S.erase v`) and the upper face (base point `x + E_v`, directions
`S.erase v`). This is the cubical recursion at the heart of the lattice-homology differential. -/
theorem characteristicCubeWeight_eq_max_erase (x : V → ℤ) {S : Finset V} {v : V} (hv : v ∈ S) :
    P.characteristicCubeWeight k x S =
      max (P.characteristicCubeWeight k x (S.erase v))
        (P.characteristicCubeWeight k (x + Pi.single v (1 : ℤ)) (S.erase v)) := by
  apply le_antisymm
  · apply P.characteristicCubeWeight_le k
    intro y hy
    rw [cubeVertices_eq_union_erase hv, Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact le_max_of_le_left (P.characteristicWeight_le_characteristicCubeWeight k hy)
    · exact le_max_of_le_right (P.characteristicWeight_le_characteristicCubeWeight k hy)
  · exact max_le (P.characteristicCubeWeight_mono k (Finset.erase_subset v S) x)
      (P.characteristicUpperFaceWeight_le k hv)

/-- The "add a direction" form of the cube-weight recursion: adjoining a new direction `v ∉ S` to
a cube gives the maximum of the original cube weight and the weight of the cube shifted by the new
basis vector `E_v`. -/
theorem characteristicCubeWeight_insert_eq_max (x : V → ℤ) {S : Finset V} {v : V} (hv : v ∉ S) :
    P.characteristicCubeWeight k x (insert v S) =
      max (P.characteristicCubeWeight k x S)
        (P.characteristicCubeWeight k (x + Pi.single v (1 : ℤ)) S) := by
  rw [P.characteristicCubeWeight_eq_max_erase k x (Finset.mem_insert_self v S),
    Finset.erase_insert hv]

/-- In any cube direction `v ∈ S`, at least one of the two face exponents is zero: the cube weight
agrees with the larger of its two face weights, so the difference to that face vanishes. The face
exponents are the `U`-powers of the lattice-homology differential, so in any direction the two
opposite codimension-one faces never both carry a positive `U`-power. -/
@[simp]
theorem min_characteristicFaceExponent_eq_zero (x : V → ℤ) {S : Finset V} {v : V} (hv : v ∈ S) :
    min (P.characteristicLowerFaceExponent k x S v)
      (P.characteristicUpperFaceExponent k x S hv) = 0 := by
  rcases le_total (P.characteristicCubeWeight k (x + Pi.single v (1 : ℤ)) (S.erase v))
    (P.characteristicCubeWeight k x (S.erase v)) with hUL | hLU
  · have hlow : P.characteristicLowerFaceExponent k x S v = 0 := by
      rw [P.characteristicLowerFaceExponent_eq_zero_iff k,
        P.characteristicCubeWeight_eq_max_erase k x hv, max_eq_left hUL]
    simp [hlow]
  · have hup : P.characteristicUpperFaceExponent k x S hv = 0 := by
      rw [P.characteristicUpperFaceExponent_eq_zero_iff k hv,
        P.characteristicCubeWeight_eq_max_erase k x hv, max_eq_right hLU]
    simp [hup]

/-! ### Enlarging a cube without changing its weight -/

section Enlarge

variable {P k}

/-- If the weight does not increase in the direction `v` from the base of a cube, adjoining `v` to
the directions of the cube does not change its weight. -/
theorem characteristicCubeWeight_insert_eq_of_le {y : V → ℤ} {E : Finset V} {v : V} (hv : v ∉ E)
    (h : P.characteristicWeight k (y + Pi.single v 1) ≤ P.characteristicWeight k y) :
    P.characteristicCubeWeight k y (insert v E) = P.characteristicCubeWeight k y E := by
  rw [characteristicCubeWeight_insert_eq_max _ _ _ hv, max_eq_left]
  rw [characteristicCubeWeight_le_iff]
  intro z hz
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + Pi.single v 1 := ⟨z - Pi.single v 1, by simp⟩
  rw [add_mem_cubeVertices_add_iff] at hz
  refine le_trans ?_ (P.characteristicWeight_le_characteristicCubeWeight k hz)
  rw [mem_cubeVertices_iff_forall] at hz
  have := P.characteristicWeight_add_single_sub_le_of_apply_eq k (x := y) (y := z) (v := v)
    (fun i ↦ by rcases hz i with h | h <;> lia) (by rcases hz v with h | h <;> [lia; tauto])
  lia

/-- Let `t` be the vertex of a cube furthest from its base in the directions other than `b`. If the
weight does not increase from `t` in the direction `-v`, and drops if `v` is adjacent to `b`, then
extending the cube in the direction `-v` does not change its weight. -/
theorem characteristicCubeWeight_sub_single_insert_eq_of_le {y : V → ℤ} {E : Finset V} {v b : V}
    (hv : v ∉ E) (hvb : v ≠ b)
    (h : P.characteristicWeight k (cubeVertex y (E.erase b) - Pi.single v 1) +
        (if P.toSimpleGraph.Adj b v then 1 else 0) ≤
      P.characteristicWeight k (cubeVertex y (E.erase b))) :
    P.characteristicCubeWeight k (y - Pi.single v 1) (insert v E) =
      P.characteristicCubeWeight k y E := by
  rw [characteristicCubeWeight_insert_eq_max _ _ _ hv, sub_add_cancel, max_eq_right]
  rw [characteristicCubeWeight_le_iff]
  intro z hz
  have hz' : z + Pi.single v 1 ∈ cubeVertices y E := by
    simpa using (add_mem_cubeVertices_add_iff (m := Pi.single v 1)).2 hz
  refine le_trans ?_ (P.characteristicWeight_le_characteristicCubeWeight k hz')
  rw [mem_cubeVertices_iff_forall] at hz
  set t := cubeVertex y (E.erase b) with ht
  -- Compare the increment at `z` with the one at `t - E_v`, up to the coordinate at `b`.
  have h₁ := P.characteristicWeight_add_single_sub_le_of_apply_eq k (x := z)
    (y := t - Pi.single v 1 + Pi.single b 1) (v := v) (fun i ↦ by
      have := hz i
      by_cases hib : i = b <;> by_cases hiv : i = v <;> by_cases hi : i ∈ E <;>
        simp_all [cubeVertex_apply] <;> lia) (by
      have := hz v
      simp_all [cubeVertex_apply])
  have h₂ := P.characteristicWeight_add_single_sub_sub k (t - Pi.single v 1)
    (t - Pi.single v 1 + Pi.single b 1) v
  have h₃ : ∑ i, ((t - Pi.single v 1 : V → ℤ) i - (t - Pi.single v 1 + Pi.single b 1 : V → ℤ) i) *
      P.intersectionMatrix i v = -if P.toSimpleGraph.Adj b v then 1 else 0 := by
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun i _ hi ↦ by simp [hi],
      intersectionMatrix_apply_of_ne _ hvb.symm]
    split_ifs <;> simp
  rw [h₃, sub_add_cancel] at h₂
  lia

end Enlarge

end PlumbingGraph

end TauCeti
