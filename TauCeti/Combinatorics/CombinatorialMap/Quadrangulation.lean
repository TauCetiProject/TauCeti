/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Bool
public import TauCeti.Combinatorics.CombinatorialMap.Dual
public import TauCeti.Combinatorics.CombinatorialMap.Mirror
public import TauCeti.Combinatorics.CombinatorialMap.Rooted
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.Logic.Equiv.Prod

/-!
# Tutte's quadrangulation of a combinatorial map

Let `M` be a combinatorial map on a type `D` of darts, with rotation `σ`, edge involution `α` and
face permutation `φ = σ α`. Its *quadrangulation* has the vertices of `M` and one new vertex in each
face of `M`, and one edge for each corner of `M`, from the vertex of the corner to the new vertex of
its face. As a combinatorial map it lives on `D × Bool`: the corner of the dart `d` gives the edge
with darts `(d, true)`, which starts at the vertex of `d`, and `(d, false)`, which starts at the new
vertex in the face of `d`. The rotation is `σ` around the old vertices and `φ⁻¹` around the new
ones.

Each face of the quadrangulation has degree `4` and contains one edge of `M`: it is the cycle
`(d, false), (σ d, true), (α d, false), (φ d, true)`. So there are `2 E` edges and `E` faces, and
the quadrangulation is connected iff `M` is. If `M` has finitely many vertices and faces, then there
are `V + F` vertices. If there are finitely many darts, then the quadrangulation has the Euler
characteristic and the genus of `M`, and it is planar iff `M` is.

Conversely, a map on `D × Bool` is the quadrangulation of a map on `D` iff its edges are the pairs
`{(d, true), (d, false)}`, its rotation preserves the second coordinate and its faces have degree
`4`. Hence every map with faces of degree `4` whose vertices have a proper colouring with two
colours is a quadrangulation of this form up to a bijection of the darts. For rooted maps, the
quadrangulation rooted at `(r, true)` determines the connected map rooted at `r`, up to the
relabellings that fix the root. This is the correspondence behind Tutte's bijection between rooted
planar maps with `n` edges and rooted planar quadrangulations with `n` faces.

## Main definitions

* `TauCeti.CombinatorialMap.quadrangulation`: the quadrangulation of a map.
* `TauCeti.CombinatorialMap.quadrangulationVertexEquiv`,
  `TauCeti.CombinatorialMap.quadrangulationEdgeEquiv`,
  `TauCeti.CombinatorialMap.quadrangulationFaceEquiv`: its vertices are the vertices and the faces
  of the map, its edges are the corners and its faces are the edges.
* `TauCeti.CombinatorialMap.RootedClass.quadrangulation`: the induced function on rooted classes.

## Main statements

* `TauCeti.CombinatorialMap.faceDegree_quadrangulation`: every face has degree `4`.
* `TauCeti.CombinatorialMap.eulerChar_quadrangulation`,
  `TauCeti.CombinatorialMap.isPlanar_quadrangulation_iff`: for finitely many darts, the
  quadrangulation has the Euler characteristic of the map, and it is planar iff the map is.
* `TauCeti.CombinatorialMap.isConnected_quadrangulation_iff`: the quadrangulation is connected iff
  the map is.
* `TauCeti.CombinatorialMap.quadrangulation_dual`: the quadrangulation of the dual is the mirror
  image of the quadrangulation, with the two darts of every edge exchanged.
* `TauCeti.CombinatorialMap.exists_quadrangulation_eq_iff`: the maps on `D × Bool` that are
  quadrangulations of maps on `D`.
* `TauCeti.CombinatorialMap.exists_smul_quadrangulation_eq`: a map on `D × Bool` with faces of
  degree `4` and a proper two-colouring is a relabelled quadrangulation, with a prescribed root.
* `TauCeti.CombinatorialMap.RootedClass.quadrangulation_injective`,
  `TauCeti.CombinatorialMap.RootedClass.quadrangulation_surjective`: sufficient conditions for the
  function on rooted classes to be injective and to be surjective.
* `TauCeti.CombinatorialMap.RootedClass.quadrangulation_isPlanar_bijective`: for finitely many
  darts, the rooted planar maps on `D` correspond to the rooted planar maps on `D × Bool` that have
  faces of degree `4` and a proper two-colouring.

## References

* W. T. Tutte, *A census of planar maps*, Canad. J. Math. 15 (1963), 249-271, §5.
* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*, in: Probability
  and Statistical Physics in Two and More Dimensions, Clay Math. Proc. 15 (2012), 155-211, §5.4.1.
-/

open Equiv Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D D' : Type*} (M : CombinatorialMap D)

/-- *Tutte's quadrangulation* of a map `M` on `D`, a map on `D × Bool`. The corner of a dart `d`
gives an edge from the vertex of `d`, where its dart `(d, true)` starts, to a new vertex in the face
of `d`, where its dart `(d, false)` starts. The rotation is that of `M` around the old vertices, and
the inverse of the face permutation around the new ones. -/
def quadrangulation : CombinatorialMap (D × Bool) where
  σ := prodCongrLeft fun b ↦ cond b M.σ M.facePerm⁻¹
  α := (Equiv.refl D).prodCongr boolNot
  α_involutive := by rintro ⟨d, b⟩; simp
  α_free := by rintro ⟨d, b⟩; simp

/-- The rotation of the quadrangulation is that of the map around the old vertices, and the inverse
of the face permutation around the new ones. -/
theorem quadrangulation_σ :
    M.quadrangulation.σ = prodCongrLeft fun b ↦ cond b M.σ M.facePerm⁻¹ := (rfl)

/-- Around an old vertex, the rotation of the quadrangulation is that of the map. -/
@[simp]
theorem quadrangulation_σ_true (d : D) : M.quadrangulation.σ (d, true) = (M.σ d, true) := (rfl)

/-- Around a new vertex, the rotation of the quadrangulation is the inverse of the face
permutation. -/
@[simp]
theorem quadrangulation_σ_false (d : D) :
    M.quadrangulation.σ (d, false) = (M.facePerm.symm d, false) := (rfl)

/-- Around an old vertex, the inverse rotation of the quadrangulation is that of the map. -/
@[simp]
theorem quadrangulation_σ_symm_true (d : D) :
    M.quadrangulation.σ.symm (d, true) = (M.σ.symm d, true) := (rfl)

/-- Around a new vertex, the inverse rotation of the quadrangulation is the face permutation. -/
@[simp]
theorem quadrangulation_σ_symm_false (d : D) :
    M.quadrangulation.σ.symm (d, false) = (M.facePerm d, false) := (rfl)

/-- The edge involution of the quadrangulation changes the second coordinate. -/
theorem quadrangulation_α : M.quadrangulation.α = (Equiv.refl D).prodCongr boolNot := (rfl)

/-- The edge involution of the quadrangulation exchanges the two darts of a corner. -/
@[simp]
theorem quadrangulation_α_apply (d : D) (b : Bool) :
    M.quadrangulation.α (d, b) = (d, !b) := (rfl)

/-- The rotation of the quadrangulation preserves the second coordinate, which tells the old
vertices from the new ones. -/
@[simp]
theorem snd_quadrangulation_σ (x : D × Bool) : (M.quadrangulation.σ x).2 = x.2 := (rfl)

/-- The edges of the quadrangulation join the old vertices to the new ones. -/
@[simp]
theorem snd_quadrangulation_α (x : D × Bool) : (M.quadrangulation.α x).2 = !x.2 := (rfl)

/-- Two maps with the same quadrangulation are equal. -/
@[simp]
theorem quadrangulation_inj {M M' : CombinatorialMap D} :
    M.quadrangulation = M'.quadrangulation ↔ M = M' := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have hσ (x : D × Bool) : M.quadrangulation.σ x = M'.quadrangulation.σ x := by rw [h]
  have h₁ : M.σ = M'.σ := Equiv.ext fun d ↦ by simpa using hσ (d, true)
  have h₂ : M.facePerm = M'.facePerm := symm_bijective.injective <| Equiv.ext fun d ↦ by
    simpa using hσ (d, false)
  exact CombinatorialMap.ext h₁ (mul_left_cancel (a := M.σ) (by
    rw [← facePerm_def, h₂, facePerm_def, h₁]))

/-- The quadrangulation commutes with transport along a bijection of the darts. -/
theorem quadrangulation_transport (e : D ≃ D') :
    (M.transport e).quadrangulation =
      M.quadrangulation.transport (e.prodCongr (Equiv.refl Bool)) := by
  ext1 <;> ext1 ⟨d, b⟩ <;> cases b <;> simp

/-- **The quadrangulation of the dual** is the mirror image of the quadrangulation of the map, with
the two darts of every edge exchanged: the vertices and the faces of the map exchange their
roles. -/
theorem quadrangulation_dual :
    M.dual.quadrangulation =
      M.quadrangulation.mirror.transport ((Equiv.refl D).prodCongr boolNot) := by
  ext1 <;> ext1 ⟨d, b⟩ <;> cases b <;> simp [Perm.inv_def]

/-! ### Cells -/

/-- The darts `(d, true)` and `(d', true)` start at the same vertex of the quadrangulation iff `d`
and `d'` start at the same vertex of the map. -/
@[simp]
theorem vertexOf_quadrangulation_true_eq_iff {d d' : D} :
    M.quadrangulation.vertexOf (d, true) = M.quadrangulation.vertexOf (d', true) ↔
      M.vertexOf d = M.vertexOf d' := by
  simp [vertexOf_eq_vertexOf_iff, quadrangulation_σ, Perm.sameCycle_prodCongrLeft_iff]

/-- The darts `(d, false)` and `(d', false)` start at the same vertex of the quadrangulation iff `d`
and `d'` lie in the same face of the map. -/
@[simp]
theorem vertexOf_quadrangulation_false_eq_iff {d d' : D} :
    M.quadrangulation.vertexOf (d, false) = M.quadrangulation.vertexOf (d', false) ↔
      M.faceOf d = M.faceOf d' := by
  simp [vertexOf_eq_vertexOf_iff, faceOf_eq_faceOf_iff, quadrangulation_σ,
    Perm.sameCycle_prodCongrLeft_iff]

/-- An old vertex of the quadrangulation is not a new one. -/
@[simp]
theorem vertexOf_quadrangulation_true_ne_false {d d' : D} :
    M.quadrangulation.vertexOf (d, true) ≠ M.quadrangulation.vertexOf (d', false) := by
  simp [vertexOf_eq_vertexOf_iff, quadrangulation_σ, Perm.sameCycle_prodCongrLeft_iff]

/-- A new vertex of the quadrangulation is not an old one. -/
@[simp]
theorem vertexOf_quadrangulation_false_ne_true {d d' : D} :
    M.quadrangulation.vertexOf (d, false) ≠ M.quadrangulation.vertexOf (d', true) :=
  M.vertexOf_quadrangulation_true_ne_false.symm

/-- Along the face of `(d, false)`, the second dart after `(d, false)` is `(α d, false)`. -/
theorem facePerm_quadrangulation_iterate_two (d : D) :
    M.quadrangulation.facePerm^[2] (d, false) = (M.α d, false) := by
  simp [symm_apply_eq]

/-- The dart `(d, true)` lies in the face of `(σ⁻¹ d, false)`. -/
@[simp]
theorem faceOf_quadrangulation_true (d : D) :
    M.quadrangulation.faceOf (d, true) = M.quadrangulation.faceOf (M.σ.symm d, false) := by
  simpa using M.quadrangulation.faceOf_facePerm (M.σ.symm d, false)

/-- The edge of the map in the face of a dart of its quadrangulation. -/
private def innerEdge (x : D × Bool) : M.Edge := M.edgeOf (cond x.2 (M.σ.symm x.1) x.1)

/-- The edge of the map in a face of its quadrangulation does not change along the face. -/
private theorem innerEdge_facePerm (x : D × Bool) :
    M.innerEdge (M.quadrangulation.facePerm x) = M.innerEdge x := by
  obtain ⟨d, _ | _⟩ := x
  · simp [innerEdge]
  · simp [innerEdge, facePerm_def, ← Perm.inv_def]

/-- The darts `(d, false)` and `(d', false)` lie in the same face of the quadrangulation iff `d` and
`d'` give the same edge of the map. -/
@[simp]
theorem faceOf_quadrangulation_false_eq_iff {d d' : D} :
    M.quadrangulation.faceOf (d, false) = M.quadrangulation.faceOf (d', false) ↔
      M.edgeOf d = M.edgeOf d' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [innerEdge] using
      ((faceOf_eq_faceOf_iff _).1 h).apply_eq_of_apply_eq (f := M.innerEdge) M.innerEdge_facePerm
  · obtain rfl | rfl := M.edgeOf_eq_edgeOf_iff.1 h
    · rfl
    · rw [← facePerm_quadrangulation_iterate_two, iterate_succ_apply', iterate_one,
        faceOf_facePerm, faceOf_facePerm]

/-- The vertices of the quadrangulation are the vertices and the faces of the map. -/
def quadrangulationVertexEquiv : M.Vertex ⊕ M.Face ≃ M.quadrangulation.Vertex where
  toFun := Sum.elim
    (Quotient.map (·, true) fun _ _ h ↦ (vertexOf_eq_vertexOf_iff _).1 <|
      M.vertexOf_quadrangulation_true_eq_iff.2 (M.vertexOf_eq_vertexOf_iff.2 h))
    (Quotient.map (·, false) fun _ _ h ↦ (vertexOf_eq_vertexOf_iff _).1 <|
      M.vertexOf_quadrangulation_false_eq_iff.2 (M.faceOf_eq_faceOf_iff.2 h))
  invFun := Quotient.lift (fun x ↦ cond x.2 (.inl ⟦x.1⟧) (.inr ⟦x.1⟧)) <| by
    rintro ⟨d, _ | _⟩ ⟨d', _ | _⟩ h <;> replace h := (vertexOf_eq_vertexOf_iff _).2 h
    · exact congrArg Sum.inr (Quotient.sound (M.faceOf_eq_faceOf_iff.1 (by simpa using h)))
    · exact (M.vertexOf_quadrangulation_false_ne_true h).elim
    · exact (M.vertexOf_quadrangulation_true_ne_false h).elim
    · exact congrArg Sum.inl (Quotient.sound (M.vertexOf_eq_vertexOf_iff.1 (by simpa using h)))
  left_inv := by
    rintro (v | f)
    · obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
      simp only [vertexOf_def, Sum.elim_inl, Quotient.map_mk, Quotient.lift_mk, Bool.cond_true]
    · obtain ⟨d, rfl⟩ := M.faceOf_surjective f
      simp only [faceOf_def, Sum.elim_inr, Quotient.map_mk, Quotient.lift_mk, Bool.cond_false]
  right_inv v := by
    obtain ⟨⟨d, _ | _⟩, rfl⟩ := M.quadrangulation.vertexOf_surjective v
    · simp only [vertexOf_def, Quotient.lift_mk, Bool.cond_false, Sum.elim_inr, Quotient.map_mk]
    · simp only [vertexOf_def, Quotient.lift_mk, Bool.cond_true, Sum.elim_inl, Quotient.map_mk]

/-- The vertex of a dart `d` of the map corresponds to the vertex of `(d, true)`. -/
@[simp]
theorem quadrangulationVertexEquiv_inl_vertexOf (d : D) :
    M.quadrangulationVertexEquiv (.inl (M.vertexOf d)) = M.quadrangulation.vertexOf (d, true) := by
  rw [vertexOf_def, vertexOf_def, quadrangulationVertexEquiv, coe_fn_mk, Sum.elim_inl,
    Quotient.map_mk]

/-- The face of a dart `d` of the map corresponds to the vertex of `(d, false)`. -/
@[simp]
theorem quadrangulationVertexEquiv_inr_faceOf (d : D) :
    M.quadrangulationVertexEquiv (.inr (M.faceOf d)) = M.quadrangulation.vertexOf (d, false) := by
  rw [faceOf_def, vertexOf_def, quadrangulationVertexEquiv, coe_fn_mk, Sum.elim_inr,
    Quotient.map_mk]

/-- The vertex of `(d, true)` corresponds to the vertex of `d` in the map. -/
@[simp]
theorem quadrangulationVertexEquiv_symm_vertexOf_true (d : D) :
    M.quadrangulationVertexEquiv.symm (M.quadrangulation.vertexOf (d, true)) =
      .inl (M.vertexOf d) := by
  rw [symm_apply_eq, quadrangulationVertexEquiv_inl_vertexOf]

/-- The vertex of `(d, false)` corresponds to the face of `d` in the map. -/
@[simp]
theorem quadrangulationVertexEquiv_symm_vertexOf_false (d : D) :
    M.quadrangulationVertexEquiv.symm (M.quadrangulation.vertexOf (d, false)) =
      .inr (M.faceOf d) := by
  rw [symm_apply_eq, quadrangulationVertexEquiv_inr_faceOf]

/-- The edges of the quadrangulation are the corners of the map, one for each dart: the corner of
`d` gives the edge with the darts `(d, true)` and `(d, false)`. -/
def quadrangulationEdgeEquiv : D ≃ M.quadrangulation.Edge where
  toFun d := M.quadrangulation.edgeOf (d, true)
  invFun := Quotient.lift Prod.fst fun ⟨d, b⟩ y h ↦ by
    have h' : M.quadrangulation.edgeOf (d, b) = M.quadrangulation.edgeOf y := by
      rw [edgeOf_def, edgeOf_def, Quotient.sound h]
    obtain rfl | rfl := M.quadrangulation.edgeOf_eq_edgeOf_iff.1 h' <;> simp
  left_inv d := by simp only [edgeOf_def, Quotient.lift_mk]
  right_inv e := by
    obtain ⟨⟨d, b⟩, rfl⟩ := M.quadrangulation.edgeOf_surjective e
    rw [edgeOf_def _ (d, b), Quotient.lift_mk, ← edgeOf_def, edgeOf_eq_edgeOf_iff]
    cases b <;> simp

/-- The corner of `d` corresponds to the edge of the dart `(d, true)`. -/
@[simp]
theorem quadrangulationEdgeEquiv_apply (d : D) :
    M.quadrangulationEdgeEquiv d = M.quadrangulation.edgeOf (d, true) := (rfl)

/-- The edge of the darts `(d, true)` and `(d, false)` corresponds to the corner of `d`. -/
@[simp]
theorem quadrangulationEdgeEquiv_symm_edgeOf (x : D × Bool) :
    M.quadrangulationEdgeEquiv.symm (M.quadrangulation.edgeOf x) = x.1 := by
  obtain ⟨d, b⟩ := x
  rw [symm_apply_eq, quadrangulationEdgeEquiv_apply, edgeOf_eq_edgeOf_iff]
  cases b <;> simp

/-- Two darts give the same edge of the quadrangulation iff they come from the same corner of the
map, that is, iff they have the same first coordinate. -/
@[simp]
theorem edgeOf_quadrangulation_eq_iff {x y : D × Bool} :
    M.quadrangulation.edgeOf x = M.quadrangulation.edgeOf y ↔ x.1 = y.1 := by
  rw [← M.quadrangulationEdgeEquiv.symm.apply_eq_iff_eq, quadrangulationEdgeEquiv_symm_edgeOf,
    quadrangulationEdgeEquiv_symm_edgeOf]

/-- The faces of the quadrangulation are the edges of the map: each face contains one edge. -/
def quadrangulationFaceEquiv : M.Edge ≃ M.quadrangulation.Face where
  toFun := Quotient.map (·, false) fun _ _ h ↦ (faceOf_eq_faceOf_iff _).1 <|
    M.faceOf_quadrangulation_false_eq_iff.2 (by rw [edgeOf_def, edgeOf_def, Quotient.sound h])
  invFun := Quotient.lift M.innerEdge fun _ _ h ↦ h.apply_eq_of_apply_eq M.innerEdge_facePerm
  left_inv e := by
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    simp only [edgeOf_def, Quotient.map_mk, Quotient.lift_mk, innerEdge, Bool.cond_false]
  right_inv f := by
    obtain ⟨d, rfl⟩ : ∃ d, M.quadrangulation.faceOf (d, false) = f := by
      obtain ⟨⟨d, _ | _⟩, rfl⟩ := M.quadrangulation.faceOf_surjective f
      exacts [⟨d, rfl⟩, ⟨M.σ.symm d, (M.faceOf_quadrangulation_true d).symm⟩]
    simp only [faceOf_def, Quotient.lift_mk, innerEdge, Bool.cond_false, edgeOf_def,
      Quotient.map_mk]

/-- The edge of a dart `d` of the map corresponds to the face of `(d, false)`. -/
@[simp]
theorem quadrangulationFaceEquiv_edgeOf (d : D) :
    M.quadrangulationFaceEquiv (M.edgeOf d) = M.quadrangulation.faceOf (d, false) := by
  rw [edgeOf_def, faceOf_def, quadrangulationFaceEquiv, coe_fn_mk, Quotient.map_mk]

/-- The face of `(d, false)` contains the edge of `d`. -/
@[simp]
theorem quadrangulationFaceEquiv_symm_faceOf_false (d : D) :
    M.quadrangulationFaceEquiv.symm (M.quadrangulation.faceOf (d, false)) = M.edgeOf d := by
  rw [symm_apply_eq, quadrangulationFaceEquiv_edgeOf]

/-! ### Counts and degrees -/

/-- The quadrangulation has one vertex for each vertex and each face of the map, when the map has
finitely many vertices and faces. -/
@[simp]
theorem vertexCount_quadrangulation [Finite M.Vertex] [Finite M.Face] :
    M.quadrangulation.vertexCount = M.vertexCount + M.faceCount := by
  rw [← natCard_vertex, ← Nat.card_congr M.quadrangulationVertexEquiv, Nat.card_sum,
    natCard_vertex, natCard_face]

/-- The quadrangulation has twice as many edges as the map. If there are infinitely many darts, then
both counts are `0`. -/
@[simp]
theorem edgeCount_quadrangulation : M.quadrangulation.edgeCount = 2 * M.edgeCount := by
  rw [← natCard_edge, ← Nat.card_congr M.quadrangulationEdgeEquiv, two_mul_edgeCount]

/-- The quadrangulation has as many faces as the map has edges. -/
@[simp]
theorem faceCount_quadrangulation : M.quadrangulation.faceCount = M.edgeCount := by
  rw [← natCard_face, ← Nat.card_congr M.quadrangulationFaceEquiv, natCard_edge]

/-- An old vertex of the quadrangulation has the degree that it has in the map. -/
@[simp]
theorem vertexDegree_quadrangulation_true (d : D) :
    M.quadrangulation.vertexDegree (d, true) = M.vertexDegree d := by
  simp [vertexDegree_def, quadrangulation_σ]

/-- The degree of a new vertex of the quadrangulation is the degree of the face of the map in which
it lies. -/
@[simp]
theorem vertexDegree_quadrangulation_false (d : D) :
    M.quadrangulation.vertexDegree (d, false) = M.faceDegree d := by
  simp [vertexDegree_def, faceDegree_def, quadrangulation_σ, Perm.inv_def]

/-- **Every face of the quadrangulation has degree `4`.** -/
@[simp]
theorem faceDegree_quadrangulation (x : D × Bool) : M.quadrangulation.faceDegree x = 4 := by
  have key (d : D) : M.quadrangulation.faceDegree (d, false) = 4 := by
    have h4 : M.quadrangulation.facePerm^[2 + 2] (d, false) = (d, false) := by
      rw [iterate_add_apply, facePerm_quadrangulation_iterate_two,
        facePerm_quadrangulation_iterate_two, α_α]
    rw [faceDegree_def]
    refine minimalPeriod_eq_prime_pow (p := 2) (k := 1) ?_ h4
    rw [pow_one, IsPeriodicPt, IsFixedPt, facePerm_quadrangulation_iterate_two]
    simp [M.α_free]
  obtain ⟨d, _ | _⟩ := x
  · exact key d
  · rw [← key (M.σ.symm d)]
    exact faceDegree_eq_of_faceOf_eq _ (M.faceOf_quadrangulation_true d)

/-! ### Connectedness, Euler characteristic and planarity -/

/-- The quadrangulation is connected iff the map is. -/
@[simp]
theorem isConnected_quadrangulation_iff : M.quadrangulation.IsConnected ↔ M.IsConnected := by
  rw [isConnected_iff_forall_invariant, isConnected_iff_forall_invariant]
  refine and_congr ⟨fun ⟨d, _⟩ ↦ ⟨d⟩, fun ⟨d⟩ ↦ ⟨(d, true)⟩⟩
    ⟨fun h p hσ hα d d' ↦ ?_, fun h p hσ hα ↦ ?_⟩
  · -- An invariant property of the darts `d` is an invariant property of the pairs `(d, b)`.
    refine h (fun x ↦ p x.1) ?_ (by rintro ⟨d, b⟩; simp) (d, true) (d', true)
    rintro ⟨d, _ | _⟩
    · have hφ := (hσ _).trans (hα (M.facePerm.symm d))
      rw [← facePerm_apply, apply_symm_apply] at hφ
      simpa using hφ.symm
    · simpa using hσ d
  · have hflip (d : D) : p (d, false) ↔ p (d, true) := by simpa using hα (d, true)
    have key (d d' : D) : p (d, true) → p (d', true) := by
      refine h (fun d ↦ p (d, true)) (fun d ↦ by simpa using hσ (d, true)) (fun d ↦ ?_) d d'
      -- The rotation sends `(σ d, false)` to `(α d, false)`.
      have h₁ : M.quadrangulation.σ (M.σ d, false) = (M.α d, false) := by simp [symm_apply_eq]
      rw [← hflip, ← h₁, hσ, hflip]
      simpa using hσ (d, true)
    rintro ⟨d, _ | _⟩ ⟨d', _ | _⟩ <;> simpa only [hflip] using key d d'

section Finite

variable [Finite D]

/-- The quadrangulation has the Euler characteristic of the map. -/
@[simp]
theorem eulerChar_quadrangulation : M.quadrangulation.eulerChar = M.eulerChar := by
  simp only [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_quadrangulation,
    edgeCount_quadrangulation, faceCount_quadrangulation]
  push_cast
  ring

/-- The quadrangulation has the genus of the map. -/
@[simp]
theorem genus_quadrangulation : M.quadrangulation.genus = M.genus := by
  rw [genus_eq_toNat, eulerChar_quadrangulation, genus_eq_toNat]

/-- **The quadrangulation is planar iff the map is.** -/
@[simp]
theorem isPlanar_quadrangulation_iff : M.quadrangulation.IsPlanar ↔ M.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_quadrangulation_iff, eulerChar_quadrangulation]

end Finite

/-! ### The maps that are quadrangulations -/

/-- **The maps on `D × Bool` that are quadrangulations.** A map on `D × Bool` is the quadrangulation
of a map on `D` iff its edge involution exchanges `(d, true)` and `(d, false)`, its rotation
preserves the second coordinate, and all its faces have degree `4`. -/
theorem exists_quadrangulation_eq_iff {N : CombinatorialMap (D × Bool)} :
    (∃ M : CombinatorialMap D, M.quadrangulation = N) ↔
      (∀ d b, N.α (d, b) = (d, !b)) ∧ (∀ x, (N.σ x).2 = x.2) ∧ ∀ x, N.faceDegree x = 4 := by
  refine ⟨?_, fun ⟨hα, hσ, hN⟩ ↦ ?_⟩
  · rintro ⟨M, rfl⟩
    simp
  · -- The rotation of `N` is a permutation `ρ true` around the old vertices and a permutation
    -- `ρ false` around the new ones. Then `ρ false * ρ true` is the edge involution of `M`.
    obtain ⟨ρ, hρ⟩ := N.σ.exists_prodCongrLeft_eq hσ
    have hφ (d : D) : N.facePerm^[2] (d, false) = (ρ false (ρ true d), false) := by
      simp [hα, ← hρ]
    have h4 (d : D) : ρ false (ρ true (ρ false (ρ true d))) = d := by
      have h := iterate_minimalPeriod (f := N.facePerm) (x := (d, false))
      rw [← faceDegree_def, hN, show 4 = 2 + 2 from rfl, iterate_add_apply, hφ, hφ] at h
      exact congrArg Prod.fst h
    have h2 (d : D) : ρ false (ρ true d) ≠ d := fun h ↦ by
      have h' : IsPeriodicPt N.facePerm 2 (d, false) := (hφ d).trans (by rw [h])
      have := h'.minimalPeriod_le two_pos
      rw [← faceDegree_def, hN] at this
      omega
    let M : CombinatorialMap D := ⟨ρ true, ρ false * ρ true, h4, h2⟩
    have hM : M.facePerm⁻¹ = ρ false :=
      inv_eq_of_mul_eq_one_left <| Equiv.ext fun d ↦ by simpa [M] using h4 d
    refine ⟨M, CombinatorialMap.ext ?_ (Equiv.ext fun ⟨d, b⟩ ↦ by
      rw [quadrangulation_α_apply, hα])⟩
    rw [quadrangulation_σ, hM, ← hρ]
    exact congrArg _ (funext fun b ↦ by cases b <;> simp [M])

/-- Let `N` be a map with faces of degree `4` and a colouring of its darts by two colours that is
constant around each vertex and changes along each edge. If the darts of one colour are numbered by
`D`, then `N` is the quadrangulation of a map on `D`, up to the bijection of the darts that extends
this numbering. -/
theorem exists_transport_quadrangulation_eq {N : CombinatorialMap D'}
    (hN : ∀ x, N.faceDegree x = 4) {c : D' → Bool} (hσ : ∀ x, c (N.σ x) = c x)
    (hα : ∀ x, c (N.α x) ≠ c x) (f : D ≃ {x // c x = true}) :
    ∃ (M : CombinatorialMap D) (e : D × Bool ≃ D'), (∀ d, e (d, true) = f d) ∧
      M.quadrangulation.transport e = N := by
  let e : D × Bool ≃ D' :=
    (f.prodCongr (Equiv.refl Bool)).trans (N.α_involutive.prodBoolEquiv hα)
  have he (d : D) : e (d, true) = f d := by simp [e]
  have he' (d : D) : e (d, false) = N.α (f d) := by simp [e]
  have hc (x : D × Bool) : c (e x) = x.2 := N.α_involutive.apply_prodBoolEquiv hα _
  obtain ⟨M, hM⟩ := (exists_quadrangulation_eq_iff (N := N.transport e.symm)).2
    ⟨fun d b ↦ by cases b <;> simp [symm_apply_eq, he, he'],
      fun x ↦ by simp [← hc (e.symm _), hσ, hc], fun x ↦ by simp [hN]⟩
  exact ⟨M, e, he, by simp [hM]⟩

/-- **Every two-coloured map with faces of degree `4` is a quadrangulation.** Let `N` be a map on
`D × Bool` with faces of degree `4` and a colouring of its darts by two colours that is constant
around each vertex and changes along each edge. Then `N` is the quadrangulation of a map on `D`, up
to a relabelling that fixes the root `(r, true)`. -/
theorem exists_smul_quadrangulation_eq {N : CombinatorialMap (D × Bool)}
    (hN : ∀ x, N.faceDegree x = 4) {c : D × Bool → Bool} (hσ : ∀ x, c (N.σ x) = c x)
    (hα : ∀ x, c (N.α x) ≠ c x) (r : D) :
    ∃ (M : CombinatorialMap D) (τ : Perm (D × Bool)), τ (r, true) = (r, true) ∧
      τ • M.quadrangulation = N := by
  classical
  -- Exchange the two colours if necessary, so that the root has the colour `true`.
  wlog hr : c (r, true) = true generalizing c
  · exact this (c := fun x ↦ !c x) (by simp [hσ]) (by simpa using hα) (by simpa using hr)
  -- Half of the darts have the colour `true`, so they can be numbered by `D`.
  have hcard : Cardinal.mk {x // c x = true} = Cardinal.mk D :=
    (Cardinal.mul_natCast_inj two_ne_zero).1
      (by simpa using Cardinal.mk_congr (N.α_involutive.prodBoolEquiv hα))
  obtain ⟨f⟩ := Cardinal.eq.1 hcard.symm
  obtain ⟨M, τ, hτ, hM⟩ :=
    exists_transport_quadrangulation_eq hN hσ hα (f.setValue r ⟨(r, true), hr⟩)
  exact ⟨M, τ, by simp [hτ], hM⟩

variable {M} in
/-- A relabelling that carries the quadrangulation of a connected map to a quadrangulation and
preserves the second coordinate of one dart comes from a relabelling of the map. -/
theorem IsConnected.exists_prodCongr_eq_of_smul_quadrangulation_eq (hM : M.IsConnected)
    {M' : CombinatorialMap D} {τ : Perm (D × Bool)}
    (hτ : τ • M.quadrangulation = M'.quadrangulation) {x : D × Bool} (hx : (τ x).2 = x.2) :
    ∃ ρ : Perm D, ρ.prodCongr (Equiv.refl Bool) = τ ∧ ρ • M = M' := by
  have hσ (y : D × Bool) : τ (M.quadrangulation.σ y) = M'.quadrangulation.σ (τ y) := by
    simp [← hτ]
  have hα (y : D × Bool) : τ (M.quadrangulation.α y) = M'.quadrangulation.α (τ y) := by
    simp [← hτ]
  -- Whether `τ` preserves the second coordinate is the same for all darts, by connectedness.
  have key (y : D × Bool) : (τ y).2 = y.2 :=
    ((M.quadrangulation.isConnected_iff_forall_invariant.1
      (M.isConnected_quadrangulation_iff.2 hM)).2 (fun y ↦ (τ y).2 = y.2)
      (fun y ↦ by simp [hσ]) (fun y ↦ by simp [hα]) x y) hx
  obtain ⟨ρ, rfl⟩ := τ.exists_prodCongrLeft_eq key
  have hρ : ρ = fun _ ↦ ρ true := funext fun b ↦ Equiv.ext fun d ↦ by
    cases b
    · simpa using hα (d, true)
    · rfl
  have hρ' : (ρ true).prodCongr (Equiv.refl Bool) = prodCongrLeft ρ := by
    rw [hρ, prodCongr_refl_right]
  refine ⟨ρ true, hρ', quadrangulation_inj.1 ?_⟩
  rw [smul_eq_transport, quadrangulation_transport, hρ', ← smul_eq_transport, hτ]

/-! ### Rooted classes -/

namespace RootedClass

variable {P : CombinatorialMap D → Prop} {Q : CombinatorialMap (D × Bool) → Prop} {r : D}

/-- The function on rooted classes induced by the quadrangulation, for properties `P` and `Q` such
that the quadrangulation of a map with property `P` has property `Q`. A map rooted at `r` goes to
its quadrangulation rooted at `(r, true)`. -/
def quadrangulation (hPQ : ∀ M, P M → Q M.quadrangulation) :
    RootedClass P r → RootedClass Q (r, true) :=
  lift (fun M ↦ mk (r, true) ⟨M.val.quadrangulation, hPQ _ M.property⟩) fun M M' τ hr hτ ↦
    mk_eq_mk_iff.2 ⟨τ.prodCongr (Equiv.refl Bool), by simp [hr], by
      simp only [← hτ, smul_eq_transport, quadrangulation_transport]⟩

/-- The class of a map is sent to the class of its quadrangulation. -/
@[simp]
theorem quadrangulation_mk (hPQ : ∀ M, P M → Q M.quadrangulation) (M : {M // P M}) :
    (mk r M).quadrangulation hPQ = mk (r, true) ⟨M.val.quadrangulation, hPQ _ M.property⟩ := by
  rw [quadrangulation, lift_mk]

/-- **A rooted connected map is determined by its rooted quadrangulation.** -/
theorem quadrangulation_injective (hconn : ∀ M, P M → M.IsConnected)
    (hPQ : ∀ M, P M → Q M.quadrangulation) :
    Injective (quadrangulation hPQ : RootedClass P r → RootedClass Q (r, true)) := by
  intro c c' h
  obtain ⟨M, rfl⟩ := mk_surjective c
  obtain ⟨M', rfl⟩ := mk_surjective c'
  rw [quadrangulation_mk, quadrangulation_mk, mk_eq_mk_iff] at h
  obtain ⟨τ, hr, hτ⟩ := h
  obtain ⟨ρ, rfl, hρ⟩ :=
    (hconn _ M.property).exists_prodCongr_eq_of_smul_quadrangulation_eq hτ (congrArg Prod.snd hr)
  exact mk_eq_mk_iff.2 ⟨ρ, by simpa using hr, hρ⟩

/-- Let `Q` be a property of two-colourable maps with faces of degree `4` such that a map has
property `P` as soon as a relabelling of its quadrangulation that fixes the root `(r, true)` has
property `Q`. Then every rooted class of maps with property `Q` is the class of the quadrangulation
of a map with property `P`. -/
theorem quadrangulation_surjective (hPQ : ∀ M, P M → Q M.quadrangulation)
    (hQ : ∀ N, Q N → (∀ x, N.faceDegree x = 4) ∧
      ∃ c : D × Bool → Bool, (∀ x, c (N.σ x) = c x) ∧ ∀ x, c (N.α x) ≠ c x)
    (hQP : ∀ M (τ : Perm (D × Bool)), τ (r, true) = (r, true) → Q (τ • M.quadrangulation) → P M) :
    Surjective (quadrangulation hPQ : RootedClass P r → RootedClass Q (r, true)) := by
  intro c
  obtain ⟨⟨N, hN⟩, rfl⟩ := mk_surjective c
  obtain ⟨h4, c, hσ, hα⟩ := hQ N hN
  obtain ⟨M, τ, hr, rfl⟩ := exists_smul_quadrangulation_eq h4 hσ hα r
  exact ⟨mk r ⟨M, hQP M τ hr hN⟩, by
    rw [quadrangulation_mk]; exact mk_eq_mk_iff.2 ⟨τ, hr, rfl⟩⟩

/-- **Rooted planar maps and their quadrangulations.** For finitely many darts, the quadrangulation
is a bijection from the rooted planar maps on `D` to the rooted planar maps on `D × Bool` that have
faces of degree `4` and a colouring of the darts by two colours that is constant around each vertex
and changes along each edge. -/
theorem quadrangulation_isPlanar_bijective [Finite D] (r : D) :
    Bijective (quadrangulation (P := fun M ↦ M.IsPlanar)
      (Q := fun N ↦ N.IsPlanar ∧ (∀ x, N.faceDegree x = 4) ∧
        ∃ c : D × Bool → Bool, (∀ x, c (N.σ x) = c x) ∧ ∀ x, c (N.α x) ≠ c x)
      (r := r) fun M hM ↦ ⟨by simpa using hM, by simp, Prod.snd, by simp, by simp⟩) :=
  ⟨quadrangulation_injective (fun _ h ↦ h.isConnected) _,
    quadrangulation_surjective _ (fun _ h ↦ h.2) fun _ _ _ h ↦ by simpa using h.1⟩

end RootedClass

end CombinatorialMap

end TauCeti
