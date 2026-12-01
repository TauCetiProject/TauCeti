/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Vertex restrictions and compact factorization

The realization of a vertex restriction is the closed subspace of points supported on those
vertices. Every continuous map with compact image factors continuously through a restriction
to finitely many vertices. In particular, this applies to maps from compact spaces, reducing
nullhomotopy constructions for spheres and cubes in infinite weak polyhedra to finite vertex sets.

All topologies are weak realization topologies; neither the complex nor the ambient vertex
type needs to be locally finite or countable.

## References

* A. Hatcher, *Algebraic Topology*, Appendix A, Proposition A.1.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

attribute [local instance] Classical.decEq

variable (K : AbstractSimplicialComplex ι) (s : Set ι)

/-- Realizing a vertex restriction identifies it with the subspace of points supported on
the chosen vertices. -/
def restrictRealizationHomeomorph :
    Realization (K.restrict s) ≃ₜ {x : Realization K // (x.val.support : Set ι) ⊆ s} := by
  let P := (K.restrict s).toPreAbstractSimplicialComplex
  have hmap : P.map (Function.Embedding.subtype (· ∈ s)) ≤
      K.toPreAbstractSimplicialComplex := fun σ hσ => (mem_map_restrict_iff K s σ).mp hσ |>.1
  let e := P.relabelingHomeomorph (Function.Embedding.subtype (· ∈ s)) le_rfl hmap
  let a : {x : Realization (K.restrict s) // x.val.support ∈ P} ≃ₜ
      Realization (K.restrict s) :=
    (Homeomorph.setCongr (s := {x : Realization (K.restrict s) | x.val.support ∈ P})
      (Set.eq_univ_of_forall (support_mem (K.restrict s)))).trans
      (Homeomorph.Set.univ _)
  exact a.symm.trans (e.trans (Homeomorph.setCongr
    (s := {x : Realization K | x.val.support ∈ P.map (Function.Embedding.subtype (· ∈ s))})
    (t := {x : Realization K | (x.val.support : Set ι) ⊆ s}) (Set.ext fun x =>
    (mem_map_restrict_iff K s x.val.support).trans (and_iff_right (support_mem K x)))))

private theorem restrictRealizationHomeomorph_val (x : Realization (K.restrict s)) :
    (K.restrictRealizationHomeomorph s x).val.val =
      Finsupp.mapDomain (Subtype.val : s → ι) x.val := by
  -- The equal-set homeomorphisms retype the point without changing its coordinates.
  convert (K.restrict s).toPreAbstractSimplicialComplex.relabelingHomeomorph_val
    (Function.Embedding.subtype (· ∈ s)) le_rfl
    (fun σ hσ => (mem_map_restrict_iff K s σ).mp hσ |>.1)
    ⟨x, support_mem (K.restrict s) x⟩ using 1 <;> rfl

/-- The restriction homeomorphism followed by the subtype inclusion is the simplicial
realization of the vertex inclusion. -/
@[simp]
theorem restrictRealizationHomeomorph_apply (x : Realization (K.restrict s)) :
    (K.restrictRealizationHomeomorph s x).val = (K.restrictInclusion s).realizationMap x := by
  apply Subtype.ext
  simp only [restrictRealizationHomeomorph_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_restrictInclusion]

/-- The inverse restriction homeomorphism pulls barycentric coordinates back along the
vertex inclusion. -/
@[simp]
theorem restrictRealizationHomeomorph_symm_val
    (x : {x : Realization K // (x.val.support : Set ι) ⊆ s}) :
    ((K.restrictRealizationHomeomorph s).symm x).val =
      Finsupp.comapDomain (Subtype.val : s → ι) x.val.val Subtype.val_injective.injOn := by
  have h : Finsupp.mapDomain (Subtype.val : s → ι)
      ((K.restrictRealizationHomeomorph s).symm x).val = x.val.val := by
    simpa only [restrictRealizationHomeomorph_apply,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_restrictInclusion] using
      congrArg (fun y => y.val.val) ((K.restrictRealizationHomeomorph s).apply_symm_apply x)
  rw [← h]
  exact (Finsupp.comapDomain_mapDomain _ Subtype.val_injective _).symm

/-- The realized vertex inclusion is a closed embedding, for arbitrary vertex subsets. -/
theorem isClosedEmbedding_restrictInclusion_realizationMap :
    IsClosedEmbedding (K.restrictInclusion s).realizationMap := by
  have hclosed : IsClosed {x : Realization K | (x.val.support : Set ι) ⊆ s} := by
    have hmap : (K.restrict s).toPreAbstractSimplicialComplex.map
        (Function.Embedding.subtype (· ∈ s)) ≤ K.toPreAbstractSimplicialComplex :=
      fun σ hσ => (mem_map_restrict_iff K s σ).mp hσ |>.1
    simpa only [Function.Embedding.coe_subtype, mem_map_restrict_iff, support_mem, true_and] using
      isClosed_setOf_support_mem hmap
  have he := hclosed.isClosedEmbedding_subtypeVal.comp
    (K.restrictRealizationHomeomorph s).isClosedEmbedding
  convert he using 1
  funext x
  exact (restrictRealizationHomeomorph_apply K s x).symm

/-- A point lies in the realized restriction exactly when its support uses only the chosen
vertices. -/
-- Normalize to support containment before `Set.mem_range` expands the existential.
@[simp 1100]
theorem mem_range_restrictInclusion_realizationMap (x : Realization K) :
    x ∈ range (K.restrictInclusion s).realizationMap ↔ (x.val.support : Set ι) ⊆ s := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← restrictRealizationHomeomorph_apply]
    exact (K.restrictRealizationHomeomorph s y).property
  · intro hx
    refine ⟨(K.restrictRealizationHomeomorph s).symm ⟨x, hx⟩, ?_⟩
    rw [← restrictRealizationHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- Points supported on a finite set of vertices form a compact subpolyhedron, even when the
ambient complex has infinitely many faces. -/
theorem isCompact_setOf_support_subset (hs : s.Finite) :
    IsCompact {x : Realization K | (x.val.support : Set ι) ⊆ s} := by
  let : Finite s := hs.to_subtype
  convert isCompact_range (K.restrictInclusion s).realizationMap.continuous using 1
  ext x
  exact (mem_range_restrictInclusion_realizationMap K s x).symm

/-- Every continuous map with compact image factors continuously through a finite vertex
restriction. The statement includes empty domains and imposes no hypothesis on the vertices. -/
theorem exists_finite_restrict_factorization {X : Type*} [TopologicalSpace X]
    (f : C(X, Realization K)) (hf : IsCompact (range f)) :
    ∃ V : Finset ι, ∃ g : C(X, Realization (K.restrict (V : Set ι))),
      (K.restrictInclusion (V : Set ι)).realizationMap.comp g = f := by
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact hf
  let e := K.restrictRealizationHomeomorph (V : Set ι)
  let h : C(X, {x : Realization K // (x.val.support : Set ι) ⊆ (V : Set ι)}) :=
    ⟨fun x => ⟨f x, hV (f x) (mem_range_self x)⟩,
      f.continuous.subtype_mk (fun x => hV (f x) (mem_range_self x))⟩
  refine ⟨V, ⟨fun x => e.symm (h x), e.symm.continuous.comp h.continuous⟩, ?_⟩
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [← restrictRealizationHomeomorph_apply]
  exact congrArg Subtype.val (e.apply_symm_apply (h x))

/-- Relabeling `L.restrictToVertices` along `Subtype.val` identifies its realization with the
polyhedron `{x : Realization K | x.val.support ∈ L}` inside any containing complex `K`. -/
def _root_.PreAbstractSimplicialComplex.restrictToVerticesRealizationHomeomorph
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ K.toPreAbstractSimplicialComplex) :
    Realization L.restrictToVertices ≃ₜ {x : Realization K // x.val.support ∈ L} :=
  L.restrictToVertices.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.subtype _)
    (by rw [Function.Embedding.coe_subtype, L.map_val_restrictToVertices])
    rfl hL

/-- The relabeling homeomorphism from `Realization L.restrictToVertices` pushes forward barycentric
coordinates along `Subtype.val`. -/
@[simp]
theorem _root_.PreAbstractSimplicialComplex.restrictToVerticesRealizationHomeomorph_val
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ K.toPreAbstractSimplicialComplex) (x : Realization L.restrictToVertices) :
    (L.restrictToVerticesRealizationHomeomorph hL x).val.val =
      Finsupp.mapDomain Subtype.val x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _
    (Function.Embedding.subtype _) _ rfl hL x

/-- Pushing forward the barycentric coordinates of a point in `Realization L.restrictToVertices`
along `Subtype.val` lies in `Realization K` whenever `L ≤ K`. -/
theorem _root_.PreAbstractSimplicialComplex.mapDomain_mem_realization_of_restrictToVertices
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ K.toPreAbstractSimplicialComplex) (x : Realization L.restrictToVertices) :
    Finsupp.mapDomain Subtype.val x.val ∈ (standardGeometricComplex K).space := by
  rw [← L.restrictToVerticesRealizationHomeomorph_val hL x]
  exact (L.restrictToVerticesRealizationHomeomorph hL x).val.property

end AbstractSimplicialComplex
