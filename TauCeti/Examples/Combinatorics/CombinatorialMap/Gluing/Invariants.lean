/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Gluing.Invariants
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SimpleBoundary
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# The cells and the genus of small gluings

* Every gluing of a triangle into a triangular hole has three vertices, three edges and two faces,
  and is planar. Matching the two boundaries in the same direction gives instead a map with one
  vertex, which is not a gluing for any choice of the two maps on the surviving darts.
* Every gluing of the single edge into the digon has the cells of the single edge: two vertices,
  one edge and one face.
* Every gluing of a finite planar map into the monogon of a map on the torus with six darts has
  genus `1`, so it is not planar. The gluing with a loop is an instance.
-/

public section

namespace TauCeti.Examples.SimpleBoundaryMap

open Equiv Function CombinatorialMap TauCeti.Examples.SmallMaps

/-! ### A triangle in a triangular hole -/

/-- A gluing of two triangles has the cells of the triangle. -/
theorem cellCounts_of_isGluing_triangle {X : Type*} {G : CombinatorialMap X}
    {iM iF : triangle.offFace 0 → X} (h : IsGluing triangle 0 triangle 0 G iM iF) :
    (G.vertexCount, G.edgeCount, G.faceCount) = (3, 3, 2) := by
  have hc := cellCounts_triangle
  simp only [Prod.mk.injEq] at hc ⊢
  have hp := (isSimpleBoundaryTriangulation_iff_isSimpleFace.mp
    isSimpleBoundaryTriangulation_triangle).1.faceDegree_eq
  have hV := h.vertexCount_add_faceDegree fun d _ ↦ triangle.σ.injective.mem_periodicPts d
  have hE := h.edgeCount_add_faceDegree
  have hF := h.faceCount_add_two
  omega

example {X : Type*} [Finite X] {G : CombinatorialMap X} {iM iF : triangle.offFace 0 → X}
    (h : IsGluing triangle 0 triangle 0 G iM iF) : G.IsPlanar :=
  h.isPlanar isPlanar_triangle isPlanar_triangle

-- A map with one vertex, three edges and two faces, as obtained by matching the two boundaries in
-- the same direction, is not a gluing of the two triangles.
example {X : Type*} {G : CombinatorialMap X} (hG : G.vertexCount = 1)
    (iM iF : triangle.offFace 0 → X) : ¬ IsGluing triangle 0 triangle 0 G iM iF := by
  intro h
  have := cellCounts_of_isGluing_triangle h
  simp [hG] at this

/-! ### The single edge in a digon -/

example {X : Type*} [Finite X] {G : CombinatorialMap X} {iM : digon.offFace 0 → X}
    {iF : singleEdge.offFace 0 → X} (h : IsGluing digon 0 singleEdge 0 G iM iF) :
    (G.vertexCount, G.edgeCount, G.faceCount) = (2, 1, 1) ∧ G.IsPlanar := by
  have hM : (digon.vertexCount, digon.edgeCount, digon.faceCount) = (2, 2, 2) := by
    rw [← cycleCounts_toPermutationTriple digon (Equiv.refl _), toPermutationTriple_refl,
      ← PermutationTriple.computedCycleCounts_eq]
    decide +kernel
  have hF : (singleEdge.vertexCount, singleEdge.edgeCount, singleEdge.faceCount) = (2, 1, 1) := by
    rw [← cycleCounts_toPermutationTriple singleEdge (Equiv.refl _), toPermutationTriple_refl,
      ← PermutationTriple.computedCycleCounts_eq]
    decide +kernel
  have hp := h.faceDegree_eq.trans (faceDegree_singleEdge 0)
  simp only [Prod.mk.injEq] at hM hF ⊢
  have hV := h.vertexCount_add_faceDegree fun d _ ↦ digon.σ.injective.mem_periodicPts d
  have hE := h.edgeCount_add_faceDegree
  have hF₂ := h.faceCount_add_two
  exact ⟨by omega, h.isPlanar isPlanar_digon isPlanar_singleEdge⟩

/-! ### A filling of a monogon on the torus -/

/-- The map on the torus with one vertex and edges `{0, 1}`, `{2, 3}` and `{4, 5}`, whose third edge
is a loop with a face of degree `1` at the dart `5`. -/
def torusMonogon : CombinatorialMap (Fin 6) where
  σ := swap 0 2 * swap 2 1 * swap 1 3 * swap 3 4 * swap 4 5
  α := swap 0 1 * swap 2 3 * swap 4 5
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The torus map with a monogon is connected. -/
theorem isConnected_torusMonogon : torusMonogon.IsConnected := by
  rw [← isConnected_toPermutationTriple_iff _ (Equiv.refl _), toPermutationTriple_refl]
  decide +kernel

/-- The torus map with a monogon has genus `1`. -/
theorem genus_torusMonogon : torusMonogon.genus = 1 := by
  rw [← genus_toPermutationTriple _ (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedGenus_eq]
  decide +kernel

/-- The handle of the host survives every finite planar filling of the monogon. -/
theorem genus_eq_one_of_isGluing_torusMonogon {E X : Type*} [Finite E] [Finite X]
    {F : CombinatorialMap E} {r : E} {G : CombinatorialMap X} {iM : torusMonogon.offFace 5 → X}
    {iF : F.offFace r → X} (h : IsGluing torusMonogon 5 F r G iM iF) (hF : F.IsPlanar) :
    G.genus = 1 := by
  rw [h.genus_eq isConnected_torusMonogon hF.isConnected, genus_torusMonogon, hF.genus_eq_zero]

-- The loop fills the monogon, and the result is on the torus.
example : ∃ G : CombinatorialMap (torusMonogon.offFace 5 ⊕ loop.offFace 0),
    IsGluing torusMonogon 5 loop 0 G Sum.inl Sum.inr ∧ G.genus = 1 ∧ ¬ G.IsPlanar := by
  have hM : torusMonogon.IsSimpleFace 5 1 := by
    rw [isSimpleFace_one_iff, faceDegree_def, facePerm_def, minimalPeriod_eq_one_iff_isFixedPt]
    decide +kernel
  have hF : loop.IsSimpleFace 0 1 := by
    rw [isSimpleFace_one_iff, faceDegree_def, facePerm_def, minimalPeriod_eq_one_iff_isFixedPt]
    decide +kernel
  have hg : ∀ d, torusMonogon.facePerm.SameCycle 5 d →
      torusMonogon.α d ∈ torusMonogon.offFace 5 := by
    simp only [mem_offFace, facePerm_def]
    decide +kernel
  obtain ⟨G, hG⟩ := torusMonogon.exists_isGluing 5 loop 0 hM hF hg
  have hg := genus_eq_one_of_isGluing_torusMonogon hG isPlanar_loop
  exact ⟨G, hG, hg, fun hp ↦ by simp [hp.genus_eq_zero] at hg⟩

end TauCeti.Examples.SimpleBoundaryMap
