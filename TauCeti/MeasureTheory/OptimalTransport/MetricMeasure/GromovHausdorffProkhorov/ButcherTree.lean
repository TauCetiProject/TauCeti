/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree
public import TauCeti.Probability.MarkovBranching.Sampling
public import TauCeti.Combinatorics.Tree.Plane.ForgetOrder
public import TauCeti.Combinatorics.Tree.Plane.Indexing

/-!
# Unordered rooted trees as measured metric spaces

Realize the vertices of a finite rooted tree by the unit-edge space of a plane
representative. We keep the entire space in both sampling conventions. For vertex
sampling the measure is `TauCeti.ScaledTree.uniformVertex`. For leaf sampling we
condition that measure on the childless vertices, so a nonterminal root remains
a point of the space even though its mass is zero.

`TauCeti.ButcherTree.sampleClass` is the resulting rooted Gromov–Hausdorff–Prokhorov
class. Its independence of the representative follows by transporting
`TauCeti.OrderedTree.representative_iso` through the address translation.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

open PlaneTree (equivOrderedTree)
open ButcherTree (Size)
open OrderedTree (sampleLaw)

namespace ScaledTree

variable (t : PlaneTree Unit)

/-- The point of the unit-edge tree with zero-based address `u`. Invalid addresses
are sent to the root so that this map is defined on the entire sampling space. -/
def ofOrderedAddress (u : List ℕ) : ScaledTree t 1 :=
  if h : u.map Nat.succ ∈ t.vertices then vertex t 1 ⟨_, h⟩ else root t 1

/-- On valid addresses the point is obtained by shifting each child index by one. -/
theorem ofOrderedAddress_eq_vertex {u : List ℕ} (h : u.map Nat.succ ∈ t.vertices) :
    ofOrderedAddress t u = vertex t 1 ⟨_, h⟩ := by
  rw [ofOrderedAddress, dite_eq_left h]

@[simp] theorem ofOrderedAddress_nil : ofOrderedAddress t [] = root t 1 := by
  rw [ofOrderedAddress_eq_vertex t (by simp), root_def]
  rfl

/-- Invalid zero-based addresses are sent to the root. -/
theorem ofOrderedAddress_eq_root_of_notMem {u : List ℕ}
    (hu : u ∉ (equivOrderedTree t).vertices) : ofOrderedAddress t u = root t 1 := by
  simp [ofOrderedAddress, hu]

/-- Realizing zero-based addresses preserves the distance between vertices. -/
theorem dist_ofOrderedAddress {u v : List ℕ} (hu : u ∈ (equivOrderedTree t).vertices)
    (hv : v ∈ (equivOrderedTree t).vertices) :
    dist (ofOrderedAddress t u) (ofOrderedAddress t v) = (u.addressDist v : ℝ) := by
  rw [ofOrderedAddress_eq_vertex t (PlaneTree.map_succ_mem_vertices_iff.mpr hu),
    ofOrderedAddress_eq_vertex t (PlaneTree.map_succ_mem_vertices_iff.mpr hv), dist_vertex]
  simp [List.addressDist_map Nat.succ_injective]

/-- The metric space includes all vertices, even those given mass zero by leaf sampling. -/
theorem bijOn_ofOrderedAddress :
    BijOn (ofOrderedAddress t) (equivOrderedTree t).vertices univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro u hu v hv he
    have hd := dist_ofOrderedAddress t hu hv
    rw [he, dist_self] at hd
    simpa using hd.symm
  · intro x _
    obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_vertex t 1 x
    rw [← List.mem_toFinset, ← PlaneTree.image_map_succ_vertices_equivOrderedTree] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨u, hu, ofOrderedAddress_eq_vertex t (PlaneTree.map_succ_mem_vertices_iff.mpr hu)⟩

/-- The childless vertices in the unit-edge realization of a plane tree. -/
def leafSet {α : Type*} (s : PlaneTree α) : Set (ScaledTree s 1) :=
  vertex s 1 '' {v : TreeVertex s | s.degreeAt v.val = 0}

/-- Membership in the leaf set is tested by the plane outdegree. -/
@[simp] theorem vertex_mem_leafSet_iff {α : Type*} {s : PlaneTree α} {v : TreeVertex s} :
    vertex s 1 v ∈ leafSet s ↔ s.degreeAt v.val = 0 := by
  rw [leafSet, (injective_vertex s one_ne_zero).mem_set_image]
  rfl

/-- The leaf addresses correspond exactly to points in the leaf set. -/
theorem bijOn_ofOrderedAddress_leaves :
    BijOn (ofOrderedAddress t) (equivOrderedTree t).leaves (leafSet t) := by
  have sub := Finset.coe_subset.mpr (equivOrderedTree t).leaves_subset_vertices
  refine ⟨?_, (bijOn_ofOrderedAddress t).injOn.mono sub, ?_⟩
  · intro u hu
    rw [ofOrderedAddress_eq_vertex t (PlaneTree.map_succ_mem_vertices_iff.mpr (sub hu)),
      vertex_mem_leafSet_iff]
    have hm := Finset.mem_image_of_mem (List.map Nat.succ)
      (Finset.mem_coe.mp hu)
    rw [PlaneTree.image_map_succ_leaves_equivOrderedTree] at hm
    exact (Finset.mem_filter.mp hm).2
  · rintro _ ⟨⟨v, hv⟩, h, rfl⟩
    have hm : v ∈ t.vertices.toFinset.filter (fun w ↦ t.degreeAt w = 0) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, h⟩
    rw [← PlaneTree.image_map_succ_leaves_equivOrderedTree] at hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨u, hu, ofOrderedAddress_eq_vertex t hv⟩

/-- The distribution of the point selected by a uniform vertex or leaf address. -/
def sampleMeasure (b : Size) : ProbabilityMeasure (ScaledTree t 1) :=
  ⟨(sampleLaw b (equivOrderedTree t)).map (ofOrderedAddress t), inferInstance⟩

/-- The sampling measure is the image of the address law on the full metric space. -/
theorem coe_sampleMeasure (b : Size) :
    (sampleMeasure t b : Measure (ScaledTree t 1)) =
      (sampleLaw b (equivOrderedTree t)).map (ofOrderedAddress t) := (rfl)

/-- Uniform vertex sampling recovers the original measure of the unit-edge tree. -/
@[simp] theorem sampleMeasure_vertices : sampleMeasure t .vertices = uniformVertex t 1 := by
  apply ProbabilityMeasure.toMeasure_injective
  have h : BijOn (vertex t 1) univ univ :=
    bijOn_univ.mpr ⟨injective_vertex t one_ne_zero, surjective_vertex t 1⟩
  rw [coe_sampleMeasure, OrderedTree.sampleLaw_vertices, (bijOn_ofOrderedAddress t).map_uniformOn,
    coe_uniformVertex, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    h.map_uniformOn]

/-- The vertex measure conditioned on the leaves is precisely the leaf sampling measure. -/
theorem cond_uniformVertex_leafSet :
    (uniformVertex t 1 : Measure (ScaledTree t 1))[|leafSet t] = sampleMeasure t .leaves := by
  rw [← sampleMeasure_vertices, coe_sampleMeasure, coe_sampleMeasure,
    OrderedTree.sampleLaw_vertices, OrderedTree.sampleLaw_leaves,
    (bijOn_ofOrderedAddress t).map_uniformOn, (bijOn_ofOrderedAddress_leaves t).map_uniformOn,
    Set.finite_univ.cond_uniformOn, univ_inter]

/-- A deepest vertex witnesses that the set on which we condition is nonempty. -/
theorem leafSet_nonempty {α : Type*} (s : PlaneTree α) : (leafSet s).Nonempty := by
  obtain ⟨v, hv, h⟩ := s.exists_mem_vertices_length_eq_height
  exact ⟨vertex s 1 ⟨v, hv⟩, vertex_mem_leafSet_iff.mpr
    (PlaneTree.degreeAt_eq_zero_of_height_le_length h.ge)⟩

/-- A single rooted isometry identifies both measures for plane representatives
of the same unordered shape. -/
theorem exists_isometryEquiv_of_forgetPlane_eq {s t : PlaneTree Unit}
    (h : s.forgetPlane = t.forgetPlane) :
    ∃ e : ScaledTree s 1 ≃ᵢ ScaledTree t 1, e (root s 1) = root t 1 ∧
      ∀ b, MeasurePreserving e (sampleMeasure s b : Measure (ScaledTree s 1))
        (sampleMeasure t b : Measure (ScaledTree t 1)) := by
  rw [PlaneTree.forgetPlane_eq_mk, PlaneTree.forgetPlane_eq_mk] at h
  obtain ⟨f, hv, hr, hd, hm⟩ := OrderedTree.representative_iso h
  -- Conjugate the address bijection by the two realizations.
  have hs := bijOn_ofOrderedAddress s
  let g := Function.invFunOn (ofOrderedAddress s) (equivOrderedTree s).vertices
  have hg : BijOn g univ (equivOrderedTree s).vertices :=
    hs.invOn_invFunOn.symm.bijOn hs.surjOn.mapsTo_invFunOn hs.mapsTo
  let F := ofOrderedAddress t ∘ f ∘ g
  have hF : Function.Bijective F :=
    bijOn_univ.mp ((bijOn_ofOrderedAddress t).comp (hv.comp hg))
  have comm (u) (hu : u ∈ (equivOrderedTree s).vertices) :
      F (ofOrderedAddress s u) = ofOrderedAddress t (f u) := by
    simp only [F, g, Function.comp_apply, hs.invOn_invFunOn.left hu]
  have hi : Isometry F := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    obtain ⟨u, hu, rfl⟩ := hs.surjOn (mem_univ x)
    obtain ⟨v, hv', rfl⟩ := hs.surjOn (mem_univ y)
    rw [comm u hu, comm v hv', dist_ofOrderedAddress t (hv.mapsTo hu) (hv.mapsTo hv'),
      hd u hu v hv', dist_ofOrderedAddress s hu hv']
  let e : ScaledTree s 1 ≃ᵢ ScaledTree t 1 := ⟨Equiv.ofBijective F hF, hi⟩
  have he : ⇑e = F := rfl
  refine ⟨e, ?_, fun b ↦ ⟨e.continuous.measurable, ?_⟩⟩
  · rw [he]
    simpa only [ofOrderedAddress_nil, hr] using comm [] (OrderedTree.nil_mem_vertices _)
  · rw [he, coe_sampleMeasure, coe_sampleMeasure, ← hm b,
      Measure.map_map hi.continuous.measurable (measurable_of_countable _),
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    apply Measure.map_congr
    filter_upwards [OrderedTree.ae_mem_vertices_sampleLaw b (equivOrderedTree s)] with u hu
    exact comm u hu

end ScaledTree

namespace ButcherTree

/-- The rooted measured isometry class of an unordered shape, with unit edges
and a uniform sample from its vertices or leaves. -/
def sampleClass (b : Size) (τ : ButcherTree) : RootedGHPSpace :=
  let t := equivOrderedTree.symm τ.out
  toRootedGHPSpace (ScaledTree t 1) (ScaledTree.root t 1) (ScaledTree.sampleMeasure t b)

/-- The class can be computed on any plane representative, in either sampling convention. -/
theorem sampleClass_forgetPlane (b : Size) (t : PlaneTree Unit) :
    sampleClass b t.forgetPlane = toRootedGHPSpace (ScaledTree t 1) (ScaledTree.root t 1)
      (ScaledTree.sampleMeasure t b) := by
  have h : (equivOrderedTree.symm t.forgetPlane.out).forgetPlane = t.forgetPlane := by
    simp [PlaneTree.forgetPlane_eq_mk]
  obtain ⟨e, hr, hm⟩ := ScaledTree.exists_isometryEquiv_of_forgetPlane_eq h
  unfold sampleClass
  exact toRootedGHPSpace_eq_toRootedGHPSpace_iff.mpr ⟨e, hm b, hr⟩

/-- In the vertex convention the class is the plane tree class with unit edges. -/
@[simp] theorem sampleClass_vertices_forgetPlane (t : PlaneTree Unit) :
    sampleClass .vertices t.forgetPlane = scaledTreeClass t 1 := by
  rw [sampleClass_forgetPlane, ScaledTree.sampleMeasure_vertices, scaledTreeClass_def]

end ButcherTree

end TauCeti
