/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Graph
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyCompact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Chart
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Closure
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Data.Finset.Equiv
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart.Subset

/-!
# Simplicial complexes whose realization is a manifold

Let `K` be an abstract simplicial complex whose geometric realization is a topological manifold,
possibly with boundary or corners: it is charted on a model with corners over a real normed space
`E`. This file proves restrictions on `K` that hold in every dimension. The complex may be infinite,
and it need not be a combinatorial manifold.

If `E` is finite-dimensional, then `K` is pure of dimension `dim E`: every simplex is a face of a
simplex with `dim E + 1` vertices. This follows from invariance of dimension. A simplex has at most
`dim E + 1` vertices, because its open simplex is parametrized by an open subset of a real vector
space, which embeds in `E`. A maximal simplex has more than `dim E` vertices. Otherwise its open
simplex, which is open in the realization, would embed an open subset of the manifold in a space of
smaller dimension. Finally, `K` is locally finite, so every simplex lies in a maximal one.

If `dim E > 1`, then the link of every vertex is connected, because small neighbourhoods of the
vertex stay connected without the vertex.

## Main results

* `AbstractSimplicialComplex.finrank_lt_card_of_maximal`: a maximal simplex has more vertices than
  the dimension of the manifold.
* `AbstractSimplicialComplex.card_le_finrank_add_one`: a simplex has at most one vertex more than
  the dimension of the manifold.
* `AbstractSimplicialComplex.maximal_iff_card_eq_finrank_add_one`: the maximal simplices are the
  faces with `dim E + 1` vertices.
* `AbstractSimplicialComplex.isPure_of_chartedSpace`: the complex is pure of dimension `dim E`.
* `AbstractSimplicialComplex.dimension_eq_finrank`: the complex has dimension `dim E` if the
  manifold is nonempty.
* `AbstractSimplicialComplex.reachable_edgeGraph_link_singleton`: if the dimension is greater than
  one, any two vertices of the link of a vertex are joined by a walk in the link.
* `AbstractSimplicialComplex.isOpen_image_setOf_support_eq`: for a homeomorphism `κ : |K| ≃ₜ M` onto
  a manifold `M`, the image under `κ` of the open simplex of a face with `dim E + 1` vertices is
  open.
* `AbstractSimplicialComplex.image_range_faceInclusion_mem_nhds`: the image of the closed simplex is
  then a neighbourhood of every point of the image of the open simplex.
* `AbstractSimplicialComplex.dense_setOf_card_support_symm_eq`: the open top simplices are dense.
* `AbstractSimplicialComplex.continuous_of_continuousOn_image_range_faceInclusion`: a map from a
  triangulated manifold is continuous if it is continuous on the image of every closed simplex with
  `dim E + 1` vertices.
-/

public section

open Module Set Topology PreAbstractSimplicialComplex TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- If `v` and `w` are distinct vertices of a face, then every neighbourhood of the vertex `v`
contains a point different from `v` whose coordinate at `w` is nonzero. -/
private theorem exists_mem_ne_vertex {v w : ι} (hwv : w ≠ v) {s : Finset ι} (hs : s ∈ K)
    (hvs : v ∈ s) (hws : w ∈ s) {V : Set (Realization K)} (hV : V ∈ 𝓝 (vertex K v)) :
    ∃ x ∈ V, x ≠ vertex K v ∧ w ∈ x.val.support := by
  have hcl : vertex K v ∈ closure {x : Realization K | x.val.support = s} := by
    rw [closure_setOf_support_eq K ⟨s, hs⟩]
    exact (mem_range_faceInclusion_iff K _ _).2 (by simpa using hvs)
  obtain ⟨x, hxV, hx⟩ := mem_closure_iff_nhds.1 hcl V hV
  have hwx : w ∈ x.val.support := (show x.val.support = s from hx) ▸ hws
  refine ⟨x, hxV, ?_, hwx⟩
  rintro rfl
  rw [support_vertex, Finset.mem_singleton] at hwx
  exact hwv hwx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

section ChartedRealization

variable [ChartedSpace H (Realization K)] (I : ModelWithCorners ℝ E H)

include I

/-- **A maximal simplex of a triangulated manifold has more vertices than the dimension of the
manifold.** Here the manifold may have boundary or corners. -/
theorem finrank_lt_card_of_maximal {s : Finset ι} (hs : Maximal (· ∈ K) s) :
    finrank ℝ E < s.card := by
  classical
  obtain ⟨φ, hφs, hφ⟩ := I.exists_openPartialHomeomorph_source_subset
    (K.isOpen_setOf_support_eq_of_maximal hs) (exists_support_eq hs.prop)
  obtain ⟨q, p, hp⟩ := s.embeddingOfNonempty (K.isRelLowerSet_faces hs.prop).1
  -- A point of the open simplex is determined by its coordinates at all vertices but `p 0`.
  have hinj : InjOn (fun (x : Realization K) (i : Fin q) ↦ x.val (p i.succ))
      {x | x.val.support = s} := fun x hx y hy hxy ↦
    Realization.eq_of_forall_apply_succ_eq (hp ▸ hx.subset) (hp ▸ hy.subset) (congrFun hxy)
  have hcont : Continuous fun (x : Realization K) (i : Fin q) ↦ x.val (p i.succ) :=
    continuous_pi fun i ↦ (continuous_apply _).comp (continuous_realization_coe K)
  have := φ.open_target.finrank_le_of_continuousOn_of_injOn
    (by rw [← φ.image_source_eq_target]; exact hφ.image _)
    (hcont.comp_continuousOn φ.continuousOn_symm)
    ((hinj.mono hφs).comp φ.symm.injOn φ.symm.mapsTo)
  rw [finrank_fin_fun] at this
  rw [← hp, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

/-- **A simplex of a triangulated manifold has at most one vertex more than the dimension of the
manifold.** Here the manifold may have boundary or corners. -/
theorem card_le_finrank_add_one [FiniteDimensional ℝ E] {s : Finset ι} (hs : s ∈ K) :
    s.card ≤ finrank ℝ E + 1 := by
  obtain ⟨q, p, rfl⟩ := s.embeddingOfNonempty (K.isRelLowerSet_faces hs).1
  -- Read the open simplex, which is parametrized by an open subset of `ℝ^q`, in a chart.
  let e := openSimplexChart hs
  obtain ⟨x, hx⟩ := exists_support_eq hs
  have hxe : (⟨x, by simp [hx]⟩ : {x : Realization K | x.val.support.card ≤ q + 1}) ∈ e.source :=
    (mem_openSimplexChart_source_iff_support_eq hs).2 hx
  let c := chartAt H x
  have hcont : ContinuousOn (fun z ↦ (e.symm z : Realization K)) e.target :=
    continuous_subtypeVal.comp_continuousOn e.continuousOn_symm
  have hopen := hcont.isOpen_inter_preimage e.open_target c.open_source
  have := hopen.finrank_le_of_continuousOn_of_injOn (f := fun z ↦ I (c (e.symm z)))
    ⟨_, e.map_source hxe, by simp [e.left_inv hxe, c]⟩
    (I.continuous.comp_continuousOn
      (c.continuousOn.comp (hcont.mono inter_subset_left) fun _ hz ↦ hz.2))
    fun z hz w hw hzw ↦ e.symm.injOn hz.1 hw.1
      (Subtype.ext (c.injOn hz.2 hw.2 (I.injective hzw)))
  rw [finrank_fin_fun] at this
  simpa using this

/-- The maximal simplices of a triangulated manifold are the faces with one vertex more than the
dimension of the manifold. Here the manifold may have boundary or corners. -/
theorem maximal_iff_card_eq_finrank_add_one [FiniteDimensional ℝ E] {s : Finset ι} :
    Maximal (· ∈ K) s ↔ s ∈ K ∧ s.card = finrank ℝ E + 1 :=
  ⟨fun hs ↦ ⟨hs.prop, (card_le_finrank_add_one I hs.prop).antisymm
    (finrank_lt_card_of_maximal I hs)⟩, fun hs ↦ ⟨hs.1, fun _ ht hst ↦
      (Finset.eq_of_subset_of_card_le hst (hs.2 ▸ card_le_finrank_add_one I ht)).ge⟩⟩

/-- **A triangulated manifold is pure**: every simplex is a face of a simplex with one vertex more
than the dimension of the manifold. Here the manifold may have boundary or corners. -/
theorem isPure_of_chartedSpace [FiniteDimensional ℝ E] :
    IsPure K.toPreAbstractSimplicialComplex (finrank ℝ E) := by
  have : LocallyCompactSpace (Realization K) := Manifold.locallyCompact_of_finiteDimensional I
  refine isPure_iff.2 fun s hs ↦ ?_
  -- Only finitely many simplices contain `s`, so `s` lies in a maximal one.
  obtain ⟨t, hst, ht⟩ := (finite_setOf_subset_of_weaklyLocallyCompactSpace (K := K)
    (K.isRelLowerSet_faces hs).1).exists_le_maximal (a := s) ⟨hs, subset_rfl⟩
  have htmax : Maximal (· ∈ K) t := ⟨ht.prop.1, fun u hu htu ↦ ht.2 ⟨hu, hst.trans htu⟩ htu⟩
  exact ⟨t, ht.prop.1, hst, ((maximal_iff_card_eq_finrank_add_one I).1 htmax).2⟩

/-- The complex of a nonempty triangulated manifold has the dimension of the manifold. Here the
manifold may have boundary or corners. -/
theorem dimension_eq_finrank [FiniteDimensional ℝ E] [Nonempty (Realization K)] :
    K.dimension = (finrank ℝ E : WithBot ℕ∞) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Realization K))
  rw [← dimension_toPreAbstractSimplicialComplex]
  exact (isPure_of_chartedSpace I).dimension_eq fun hK ↦ PreAbstractSimplicialComplex.notMem_bot
    (hK ▸ mem_toPreAbstractSimplicialComplex.2 (support_mem K x))

/-- **Vertex links in a triangulated manifold of dimension greater than one are connected**: any two
vertices of the link of a vertex are joined by a walk along edges of the link. Here the manifold may
have boundary or corners. -/
theorem reachable_edgeGraph_link_singleton [DecidableEq ι] (h : 1 < Module.rank ℝ E) {v a b : ι}
    (ha : {a} ∈ link K.toPreAbstractSimplicialComplex {v})
    (hb : {b} ∈ link K.toPreAbstractSimplicialComplex {v}) :
    (link K.toPreAbstractSimplicialComplex {v}).edgeGraph.Reachable a b := by
  set L := link K.toPreAbstractSimplicialComplex {v}
  by_contra hab
  -- Small neighbourhoods of the vertex `v` are connected without it.
  obtain ⟨V, hV, hVv, hVc⟩ := I.exists_mem_nhds_subset_isConnected_sdiff_singleton h
    ((K.isOpen_openStarRealization v).mem_nhds (x := vertex K v) (by simp))
  -- The points near `v` with a positive coordinate at a vertex joined to `a`, and the others.
  let A (P : ι → Prop) : Set (Realization K) := ⋃ w ∈ {w | w ≠ v ∧ P w}, K.openStarRealization w
  have hA (P : ι → Prop) : IsOpen (A P) :=
    isOpen_biUnion fun w _ ↦ K.isOpen_openStarRealization w
  have hmem {P : ι → Prop} {x : Realization K} :
      x ∈ A P ↔ ∃ w, (w ≠ v ∧ P w) ∧ w ∈ x.val.support := by
    simp only [A, mem_iUnion, exists_prop, mem_ofPred_eq,
      K.mem_openStarRealization_iff_mem_support]
  -- Both sets contain points arbitrarily close to `v`.
  have hne {P : ι → Prop} {w : ι} (hw : {w} ∈ L) (hP : P w) :
      (V \ {vertex K v} ∩ A P).Nonempty := by
    obtain ⟨-, hwv, hwK⟩ := mem_link_nonempty.1 hw
    replace hwv : w ≠ v := by simpa using hwv
    obtain ⟨x, hxV, hxv, hwx⟩ := exists_mem_ne_vertex hwv hwK (by simp) (by simp) hV
    exact ⟨x, ⟨hxV, hxv⟩, hmem.2 ⟨w, ⟨hwv, hP⟩, hwx⟩⟩
  obtain ⟨x, ⟨hxV, -⟩, hx1, hx2⟩ := hVc.isPreconnected (A (L.edgeGraph.Reachable a))
    (A fun w ↦ ¬ L.edgeGraph.Reachable a w) (hA _) (hA _) (fun x hx ↦ by
      obtain ⟨w, hw, hwv⟩ : ∃ w ∈ x.val.support, w ≠ v := by
        by_contra! h
        exact hx.2 (Realization.eq_vertex_of_support_eq K x (Finset.eq_singleton_iff_unique_mem.2
          ⟨(K.mem_openStarRealization_iff_mem_support).1 (hVv hx.1), h⟩))
      by_cases h : L.edgeGraph.Reachable a w
      exacts [.inl (hmem.2 ⟨w, ⟨hwv, h⟩, hw⟩), .inr (hmem.2 ⟨w, ⟨hwv, h⟩, hw⟩)])
    (hne ha .rfl) (hne hb hab)
  -- The support of a point in both sets gives an edge of the link between the two sets.
  obtain ⟨w, ⟨hwv, hw⟩, hwx⟩ := hmem.1 hx1
  obtain ⟨u, ⟨huv, hu⟩, hux⟩ := hmem.1 hx2
  have hvx := (K.mem_openStarRealization_iff_mem_support).1 (hVv hxV)
  refine hu (hw.trans (SimpleGraph.Adj.reachable ((edgeGraph_adj L w u).2 ⟨fun h ↦ hu (h ▸ hw),
    mem_link_nonempty.2 ⟨Finset.insert_nonempty _ _, by simp [hwv.symm, huv.symm], ?_⟩⟩)))
  exact (K.isRelLowerSet_faces (support_mem K x)).2 (by
    simp [Finset.insert_subset_iff, hwx, hux, hvx])
    ((Finset.insert_nonempty _ _).mono Finset.subset_union_left)

end ChartedRealization

section Homeomorph

variable [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (κ : Realization K ≃ₜ M)

include I

/-- In a triangulation of a manifold modelled on a finite-dimensional space `E`, the image of the
open simplex of a face with `dim E + 1` vertices is open. The triangulation need not be smooth. -/
theorem isOpen_image_setOf_support_eq {σ : Finset ι} (hσ : σ ∈ K)
    (hcard : σ.card = finrank ℝ E + 1) :
    IsOpen (κ '' {x : Realization K | x.val.support = σ}) := by
  let := κ.symm.chartedSpace (H := H)
  exact κ.isOpenMap _ (K.isOpen_setOf_support_eq_of_maximal
    ((maximal_iff_card_eq_finrank_add_one I).2 ⟨hσ, hcard⟩))

/-- In a triangulation of a manifold modelled on a finite-dimensional space `E`, the image of the
closed simplex of a face with `dim E + 1` vertices is a neighbourhood of every point of the image of
its open simplex. The triangulation need not be smooth. -/
theorem image_range_faceInclusion_mem_nhds (σ : Face K)
    (hcard : σ.val.card = finrank ℝ E + 1) {y : M}
    (hy : y ∈ κ '' {x : Realization K | x.val.support = σ.val}) :
    κ '' range (faceInclusion K σ) ∈ 𝓝 y :=
  Filter.mem_of_superset ((isOpen_image_setOf_support_eq I κ σ.property hcard).mem_nhds hy)
    (image_mono fun x hx => (mem_range_faceInclusion_iff K σ x).2 (Eq.subset hx))

include κ in
/-- In a triangulation of a manifold modelled on a finite-dimensional space `E`, every closed
simplex lies in one with `dim E + 1` vertices. The triangulation need not be smooth. -/
theorem exists_card_eq_and_range_faceInclusion_subset (τ : Face K) :
    ∃ σ : Face K, σ.val.card = finrank ℝ E + 1 ∧
      range (faceInclusion K τ) ⊆ range (faceInclusion K σ) := by
  let := κ.symm.chartedSpace (H := H)
  obtain ⟨σ, hσ, hτσ, hcard⟩ := (isPure_of_chartedSpace I).exists_coface τ.property
  exact ⟨⟨σ, hσ⟩, hcard, fun x hx ↦ (mem_range_faceInclusion_iff K _ x).2
    (((mem_range_faceInclusion_iff K τ x).1 hx).trans hτσ)⟩

/-- In a triangulation of a manifold modelled on a finite-dimensional space `E`, the images of the
closed simplices with `dim E + 1` vertices cover the manifold. The triangulation need not be
smooth. -/
theorem exists_card_eq_and_mem_image_range_faceInclusion (y : M) :
    ∃ σ : Face K, σ.val.card = finrank ℝ E + 1 ∧ y ∈ κ '' range (faceInclusion K σ) := by
  obtain ⟨σ, hcard, hσ⟩ :=
    exists_card_eq_and_range_faceInclusion_subset I κ (carrier K (κ.symm y))
  exact ⟨σ, hcard, κ.symm y, hσ (mem_range_faceInclusion_carrier K _), κ.apply_symm_apply y⟩

/-- The images of the open top-dimensional simplices of a triangulated manifold form a dense
subset. This holds for any homeomorphism from a simplicial realization. -/
theorem dense_setOf_card_support_symm_eq :
    Dense {y : M | (κ.symm y).val.support.card = finrank ℝ E + 1} := by
  intro y
  obtain ⟨σ, hσ, hy⟩ := exists_card_eq_and_mem_image_range_faceInclusion I κ y
  refine closure_mono (s := κ '' {x : Realization K | x.val.support = σ.val}) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq] at hx ⊢
    rwa [κ.symm_apply_apply, hx]
  · rwa [← κ.image_closure, closure_setOf_support_eq]

/-- In a triangulation of a manifold modelled on a finite-dimensional space `E`, the points in the
open simplices with `dim E + 1` vertices form an open set. The triangulation need not be smooth. -/
theorem isOpen_setOf_card_support_symm_eq :
    IsOpen {y : M | (κ.symm y).val.support.card = finrank ℝ E + 1} := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ Filter.mem_of_superset
    ((isOpen_image_setOf_support_eq I κ (support_mem K (κ.symm y)) hy).mem_nhds
      ⟨κ.symm y, rfl, κ.apply_symm_apply y⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_ofPred_eq] at hx hy ⊢
  rwa [κ.symm_apply_apply, hx]

/-- A map from a triangulated manifold is continuous if it is continuous on the image of every
closed simplex with `dim E + 1` vertices. The triangulation need not be smooth. -/
theorem continuous_of_continuousOn_image_range_faceInclusion {Y : Type*} [TopologicalSpace Y]
    {p : M → Y} (hp : ∀ σ : Face K, σ.val.card = finrank ℝ E + 1 →
      ContinuousOn p (κ '' range (faceInclusion K σ))) : Continuous p := by
  rw [← κ.comp_continuous_iff', continuous_iff_faceInclusion]
  intro τ
  obtain ⟨σ, hcard, hτσ⟩ := exists_card_eq_and_range_faceInclusion_subset I κ τ
  exact (hp σ hcard).comp_continuous (κ.continuous.comp (continuous_faceInclusion K τ))
    fun x ↦ mem_image_of_mem κ (hτσ (mem_range_self x))

end Homeomorph

end AbstractSimplicialComplex
