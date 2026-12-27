/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.PointSet

/-!
# The total space over a subgraph and compact subsets

A morphism of Serre graphs `φ : Δ → Γ` and a graph of spaces over `Γ` give a graph of spaces over
`Δ`, the pullback `TauCeti.GraphOfSpaces.comap`, and a continuous map from its total space to that
of the original graph of spaces, the identity on vertex spaces and cylinders. When `φ` is
injective on vertices and on darts, that is, when it is the inclusion of a subgraph, this map is a
closed embedding: the total space over a subgraph is a closed subspace.

We then show that a compact subset of the total space meets only finitely many vertex spaces and
only finitely many open cylinders. For vertex spaces this holds because the thickenings of the
vertex spaces of width one half are disjoint and open. For open cylinders we use a continuous
function on the total space that vanishes on the vertex spaces and takes the value one at a chosen
point of each open cylinder met by the compact set. Hence every compact subset lies in the total
space over a finite subgraph. No separation hypothesis on the pieces is needed.

## Main definitions

* `TauCeti.GraphOfSpaces.comapMap`: the map from the total space of a pullback.

## Main results

* `TauCeti.GraphOfSpaces.isClosedEmbedding_comapMap`: it is a closed embedding when the morphism of
  graphs is injective on vertices and darts, in particular for the inclusions
  `TauCeti.SerreGraph.subgraphInclusion` and `TauCeti.SerreGraph.restrictInclusion`.
* `TauCeti.GraphOfSpaces.finite_setOf_inter_range_vertexIncl_nonempty` and
  `TauCeti.GraphOfSpaces.finite_setOf_inter_range_openCylinder_nonempty`: a compact set meets
  finitely many vertex spaces and finitely many open cylinders.
* `TauCeti.GraphOfSpaces.exists_finite_subset_range_comapMap_subgraphInclusion`: a compact set lies
  in the image of the total space over a finite subgraph.

## References

* I. J. Leary and R. Stancu, *Realising fusion systems*, arXiv:math/0701892v1, §6.1, for total
  spaces of graphs of spaces.
-/

public section

open Set Topology unitInterval

namespace TauCeti.GraphOfSpaces

universe u v w x u' v'

variable {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}}
  (X : GraphOfSpaces.{u, v, w, x} Γ) (φ : Δ.Hom Γ)

/-! ### The map of total spaces -/

/-- Transporting a vertex point along an equality of vertices does not change its image in the
total space. -/
private theorem vertexIncl_cast_congrArg {a b : Γ.V} (h : a = b) (p : X.vertexSpace a) :
    X.vertexIncl b (cast (congrArg X.vertexSpace h) p) = X.vertexIncl a p := by
  subst h
  rfl

/-- Transporting a cylinder point along an equality of darts does not change its image in the
total space. -/
private theorem cylinder_cast {e f : Γ.E} (h : e = f) (p : X.edgeSpace (Γ.toGeomEdge e)) (t : I) :
    X.cylinder f (cast (congrArg (fun d => X.edgeSpace (Γ.toGeomEdge d)) h) p, t) =
      X.cylinder e (p, t) := by
  subst h
  rfl

/-- The map from the total space of the pullback along a morphism of graphs to the original total
space. It sends the space at a vertex and the cylinder of a dart identically to those of the image
vertex and dart. -/
def comapMap : C((X.comap φ).TotalSpace, X.TotalSpace) :=
  TotalSpace.lift (X := X.comap φ) (fun a => X.vertexIncl (φ.mapV a))
    (fun e => (X.cylinder (φ.mapE e)).comp
      ((X.comapEdgeHomeomorph φ e).toContinuousMap.prodMap (ContinuousMap.id I)))
    (fun e p => (X.cylinder_zero _ _).trans
      ((congrArg (X.vertexIncl (φ.mapV (Δ.src e))) (X.comap_α_apply φ e p)).trans
        (X.vertexIncl_cast_congrArg (φ.map_src e) _)).symm)
    (fun e p => (X.cylinder_one _ _).trans
      ((congrArg (X.vertexIncl (φ.mapV (Δ.tgt e))) (X.comap_ω_apply φ e p)).trans
        (X.vertexIncl_cast_congrArg (φ.map_tgt Δ e) _)).symm)
    (fun e p t => (congrArg (fun q => X.cylinder (φ.mapE (Δ.rev e)) (q, σ t))
      (X.comapEdgeHomeomorph_edgeCast φ e p)).trans
        ((X.cylinder_cast (φ.map_rev e).symm _ _).trans (X.cylinder_rev _ _ _)))

@[simp] theorem comapMap_vertexIncl (a : Δ.V) (p : X.vertexSpace (φ.mapV a)) :
    X.comapMap φ ((X.comap φ).vertexIncl a p) = X.vertexIncl (φ.mapV a) p :=
  TotalSpace.lift_vertexIncl ..

@[simp] theorem comapMap_cylinder (e : Δ.E)
    (q : (X.comap φ).edgeSpace (Δ.toGeomEdge e) × I) :
    X.comapMap φ ((X.comap φ).cylinder e q) =
      X.cylinder (φ.mapE e) (X.comapEdgeHomeomorph φ e q.1, q.2) :=
  TotalSpace.lift_cylinder ..

/-- The pullback map carries open cylinders to open cylinders. This explicit rewrite preserves
the open-cylinder notation, whereas `simp` uses `openCylinder_apply` and `comapMap_cylinder`. -/
theorem comapMap_openCylinder (e : Δ.E)
    (q : (X.comap φ).edgeSpace (Δ.toGeomEdge e) × Ioo (0 : I) 1) :
    X.comapMap φ ((X.comap φ).openCylinder e q) =
      X.openCylinder (φ.mapE e) (X.comapEdgeHomeomorph φ e q.1, q.2) := by
  rw [openCylinder_apply, openCylinder_apply, comapMap_cylinder]

/-- The image of the total space of a pullback contains the vertex spaces of the image vertices. -/
theorem range_vertexIncl_subset_range_comapMap (a : Δ.V) :
    range (X.vertexIncl (φ.mapV a)) ⊆ range (X.comapMap φ) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, X.comapMap_vertexIncl φ a p⟩

/-- The image of the total space of a pullback contains the cylinders of the image darts. -/
theorem range_cylinder_subset_range_comapMap (e : Δ.E) :
    range (X.cylinder (φ.mapE e)) ⊆ range (X.comapMap φ) := by
  rintro _ ⟨⟨p, t⟩, rfl⟩
  refine ⟨(X.comap φ).cylinder e ((X.comapEdgeHomeomorph φ e).symm p, t), ?_⟩
  rw [comapMap_cylinder, Homeomorph.apply_symm_apply]

/-! ### Subgraphs -/

variable {φ}

/-- Over a morphism of graphs injective on darts, points of open cylinders of the pullback with the
same image are equal. -/
private theorem openCylinder_eq_of_comapMap_eq (hE : Function.Injective φ.mapE) {e f : Δ.E}
    {q : (X.comap φ).edgeSpace (Δ.toGeomEdge e) × Ioo (0 : I) 1}
    {r : (X.comap φ).edgeSpace (Δ.toGeomEdge f) × Ioo (0 : I) 1}
    (h : X.comapMap φ ((X.comap φ).openCylinder e q) =
      X.comapMap φ ((X.comap φ).openCylinder f r)) :
    (X.comap φ).openCylinder e q = (X.comap φ).openCylinder f r := by
  have hdart (d : Δ.E) (q r : (X.comap φ).edgeSpace (Δ.toGeomEdge d) × Ioo (0 : I) 1)
      (h : X.comapMap φ ((X.comap φ).openCylinder d q) =
        X.comapMap φ ((X.comap φ).openCylinder d r)) : q = r := by
    rw [comapMap_openCylinder, comapMap_openCylinder] at h
    have h' := Prod.ext_iff.mp (X.openCylinder_injective _ h)
    exact Prod.ext ((X.comapEdgeHomeomorph φ d).injective h'.1) h'.2
  have hef : Δ.toGeomEdge e = Δ.toGeomEdge f := by
    rw [comapMap_openCylinder, comapMap_openCylinder] at h
    have hΓ : Γ.toGeomEdge (φ.mapE e) = Γ.toGeomEdge (φ.mapE f) := by
      by_contra hne
      exact (X.disjoint_range_openCylinder hne).ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩ h
    rw [SerreGraph.toGeomEdge_eq_toGeomEdge_iff, ← φ.map_rev] at hΓ
    exact Δ.toGeomEdge_eq_toGeomEdge_iff.mpr (hΓ.imp (fun h => hE h) (fun h => hE h))
  rcases Δ.toGeomEdge_eq_toGeomEdge_iff.mp hef with rfl | rfl
  · rw [hdart f q r h]
  · -- rewrite the point of the reversed dart as a point of the open cylinder of `e`
    obtain ⟨r', hr'⟩ : (X.comap φ).openCylinder (Δ.rev e) r ∈
        range ((X.comap φ).openCylinder e) := by
      rw [← range_openCylinder_rev]
      exact mem_range_self r
    rw [← hr'] at h ⊢
    rw [hdart e q r' h]

/-- The map from the total space of the pullback along a morphism injective on vertices and darts
is injective. -/
theorem comapMap_injective (hV : Function.Injective φ.mapV) (hE : Function.Injective φ.mapE) :
    Function.Injective (X.comapMap φ) := by
  have hdisj (a : Δ.V) (p : (X.comap φ).vertexSpace a) (e : Δ.E)
      (q : (X.comap φ).edgeSpace (Δ.toGeomEdge e) × Ioo (0 : I) 1) :
      X.comapMap φ ((X.comap φ).vertexIncl a p) ≠
        X.comapMap φ ((X.comap φ).openCylinder e q) := by
    rw [comapMap_openCylinder, comapMap_vertexIncl]
    exact (X.disjoint_range_vertexIncl_range_openCylinder (φ.mapV a) (φ.mapE e)).ne_of_mem
      ⟨p, rfl⟩ ⟨_, rfl⟩
  intro z z' h
  rcases (X.comap φ).mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z with
    hz | ⟨e, q, rfl⟩ <;>
    rcases (X.comap φ).mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z' with
      hz' | ⟨f, r, rfl⟩
  · obtain ⟨a, p, rfl⟩ := mem_iUnion.mp hz
    obtain ⟨b, q, rfl⟩ := mem_iUnion.mp hz'
    rw [comapMap_vertexIncl, comapMap_vertexIncl] at h
    obtain rfl : a = b := hV (by
      by_contra hne
      exact (X.disjoint_range_vertexIncl hne).ne_of_mem ⟨p, rfl⟩ ⟨q, rfl⟩ h)
    exact congrArg _ (X.vertexIncl_injective _ h)
  · obtain ⟨a, p, rfl⟩ := mem_iUnion.mp hz
    exact absurd h (hdisj a p f r)
  · obtain ⟨a, p, rfl⟩ := mem_iUnion.mp hz'
    exact absurd h.symm (hdisj a p e q)
  · exact X.openCylinder_eq_of_comapMap_eq hE h

/-- The trace on a vertex space of the image of a closed set of the total space over a subgraph is
closed. -/
private theorem isClosed_preimage_vertexIncl_image_comapMap (hV : Function.Injective φ.mapV)
    (hE : Function.Injective φ.mapE) {C : Set (X.comap φ).TotalSpace} (hC : IsClosed C) (b : Γ.V) :
    IsClosed (X.vertexIncl b ⁻¹' (X.comapMap φ '' C)) := by
  by_cases hb : ∃ a, φ.mapV a = b
  · obtain ⟨a, rfl⟩ := hb
    have h : X.vertexIncl (φ.mapV a) ⁻¹' (X.comapMap φ '' C) =
        (X.comap φ).vertexIncl a ⁻¹' (X.comapMap φ ⁻¹' (X.comapMap φ '' C)) := by
      ext p
      simp only [mem_preimage, comapMap_vertexIncl]
    rw [h, (X.comapMap_injective hV hE).preimage_image]
    exact hC.preimage ((X.comap φ).vertexIncl a).continuous
  · convert isClosed_empty
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro p ⟨z, -, hz⟩
    rcases (X.comap φ).mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z with
      h | ⟨e, q, rfl⟩
    · obtain ⟨a, q, rfl⟩ := mem_iUnion.mp h
      rw [comapMap_vertexIncl] at hz
      exact (X.disjoint_range_vertexIncl fun h => hb ⟨a, h⟩).ne_of_mem ⟨q, rfl⟩ ⟨p, rfl⟩ hz
    · rw [comapMap_openCylinder] at hz
      exact (X.disjoint_range_vertexIncl_range_openCylinder b (φ.mapE e)).ne_of_mem ⟨p, rfl⟩
        ⟨_, rfl⟩ hz.symm

/-- The image of a closed set of the total space over a subgraph is closed. -/
theorem isClosedMap_comapMap (hV : Function.Injective φ.mapV) (hE : Function.Injective φ.mapE) :
    IsClosedMap (X.comapMap φ) := by
  intro C hC
  have hCV := X.isClosed_preimage_vertexIncl_image_comapMap hV hE hC
  refine TotalSpace.isClosed_iff.mpr ⟨hCV, fun d => ?_⟩
  by_cases hd : ∃ e, φ.mapE e = d
  · obtain ⟨e, rfl⟩ := hd
    have h : X.cylinder (φ.mapE e) ⁻¹' (X.comapMap φ '' C) =
        Prod.map (X.comapEdgeHomeomorph φ e).symm id ⁻¹' ((X.comap φ).cylinder e ⁻¹' C) := by
      ext ⟨p, t⟩
      have hp : X.cylinder (φ.mapE e) (p, t) =
          X.comapMap φ ((X.comap φ).cylinder e ((X.comapEdgeHomeomorph φ e).symm p, t)) := by
        rw [comapMap_cylinder, Homeomorph.apply_symm_apply]
      rw [mem_preimage, hp, (X.comapMap_injective hV hE).mem_set_image]
      rfl
    rw [h]
    exact (hC.preimage ((X.comap φ).cylinder e).continuous).preimage
      ((X.comapEdgeHomeomorph φ e).symm.continuous.prodMap continuous_id)
  · -- the cylinder of a dart outside the subgraph meets the image only in vertex points
    have hT : IsClosed (X.comapMap φ '' C ∩ ⋃ a, range (X.vertexIncl a)) := by
      refine (X.isClosed_iff_of_subset_iUnion_range_vertexIncl inter_subset_right).mpr fun a => ?_
      rw [preimage_inter, preimage_vertexIncl_iUnion_range_vertexIncl, inter_univ]
      exact hCV a
    convert hT.preimage (X.cylinder d).continuous using 1
    refine (preimage_mono inter_subset_left).antisymm' fun q hq => ⟨hq, ?_⟩
    obtain ⟨z, -, hz⟩ := hq
    rcases (X.comap φ).mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z with
      h | ⟨e, r, rfl⟩
    · obtain ⟨a, p, rfl⟩ := mem_iUnion.mp h
      rw [comapMap_vertexIncl] at hz
      exact hz ▸ mem_iUnion_of_mem (φ.mapV a) (mem_range_self p)
    · rw [comapMap_openCylinder, openCylinder_apply, X.cylinder_eq_cylinder_iff_of_interior
        r.2.property.1.ne' r.2.property.2.ne] at hz
      exact absurd (hz.elim (fun h => ⟨e, congrArg Sigma.fst h⟩)
        (fun h => ⟨Δ.rev e, (φ.map_rev e).trans (congrArg Sigma.fst h)⟩)) hd

/-- **The total space over a subgraph is a closed subspace.** For a morphism of graphs injective on
vertices and darts, such as the inclusion of a subgraph or of a restriction to a reversal-closed
set of darts, the map from the total space of the pullback is a closed embedding. -/
theorem isClosedEmbedding_comapMap (hV : Function.Injective φ.mapV)
    (hE : Function.Injective φ.mapE) : IsClosedEmbedding (X.comapMap φ) :=
  .of_continuous_injective_isClosedMap (X.comapMap φ).continuous (X.comapMap_injective hV hE)
    (X.isClosedMap_comapMap hV hE)

/-! ### Compact subsets -/

/-- If a closed set is covered by disjoint open sets, then its trace on a compact set meets only
finitely many of them. -/
private theorem finite_setOf_inter_nonempty {ι Y : Type*} [TopologicalSpace Y] {K Z : Set Y}
    (hK : IsCompact K) (hZ : IsClosed Z) {U : ι → Set Y} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (hZU : Z ⊆ ⋃ i, U i) :
    {i | (K ∩ Z ∩ U i).Nonempty}.Finite := by
  obtain ⟨t, ht⟩ := (hK.inter_right hZ).elim_finite_subcover U hU (inter_subset_right.trans hZU)
  refine t.finite_toSet.subset ?_
  rintro i ⟨z, hz, hi⟩
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (ht hz)
  rwa [hd.eq (not_disjoint_iff.mpr ⟨z, hi, hzj⟩)]

/-- A compact subset of the total space meets only finitely many vertex spaces. -/
theorem finite_setOf_inter_range_vertexIncl_nonempty {K : Set X.TotalSpace} (hK : IsCompact K) :
    {a | (K ∩ range (X.vertexIncl a)).Nonempty}.Finite := by
  have hsub (a : Γ.V) : range (X.vertexIncl a) ⊆ ⋃ b, range (X.vertexIncl b) :=
    subset_iUnion_of_subset a subset_rfl
  have hthick (a : Γ.V) := X.self_subset_thickening (1 / 2) (range (X.vertexIncl a))
  refine (finite_setOf_inter_nonempty hK X.isClosed_iUnion_range_vertexIncl
    (U := fun a => X.thickening (1 / 2) (range (X.vertexIncl a))) (fun a => ?_)
    (fun a b hab => X.disjoint_thickening le_rfl (hsub a) (hsub b)
      (X.disjoint_range_vertexIncl hab)) (iUnion_mono hthick)).subset
    fun a ⟨z, hz, ha⟩ => ⟨z, ⟨hz, hsub a ha⟩, hthick a ha⟩
  refine X.isOpen_thickening (by norm_num) (by norm_num) (hsub a) fun b => ?_
  rcases eq_or_ne a b with rfl | hab
  · rw [preimage_range]
    exact isOpen_univ
  · rw [← image_univ, X.preimage_vertexIncl_image_vertexIncl_of_ne hab]
    exact isOpen_empty

/-- The function on the total space vanishing on the vertex spaces and equal to
`c y * min t (1 - t)` at parameter `t` of the cylinders of the geometric edge `y`. -/
private def height (c : Γ.GeomEdge → ℝ) : C(X.TotalSpace, ℝ) :=
  TotalSpace.lift (fun _ => ContinuousMap.const _ 0)
    (fun e => ⟨fun q => c (Γ.toGeomEdge e) * min (q.2 : ℝ) (1 - q.2), by fun_prop⟩)
    (fun e p => by simp) (fun e p => by simp)
    (fun e p t => by simp [min_comm])

/-- The height vanishes on the vertex spaces. -/
private theorem height_vertexIncl (c : Γ.GeomEdge → ℝ) (a : Γ.V) (p : X.vertexSpace a) :
    X.height c (X.vertexIncl a p) = 0 :=
  TotalSpace.lift_vertexIncl ..

/-- The height on an open cylinder. -/
private theorem height_openCylinder (c : Γ.GeomEdge → ℝ) (e : Γ.E)
    (q : X.edgeSpace (Γ.toGeomEdge e) × Ioo (0 : I) 1) :
    X.height c (X.openCylinder e q) = c (Γ.toGeomEdge e) * min (q.2 : ℝ) (1 - q.2) :=
  (congrArg _ (X.openCylinder_apply e q)).trans (TotalSpace.lift_cylinder ..)

/-- The open cylinder of the chosen dart of the geometric edge of `e` is that of `e`. -/
private theorem range_openCylinder_out (e : Γ.E) :
    range (X.openCylinder (SerreGraph.GeomEdge.out Γ (Γ.toGeomEdge e))) =
      range (X.openCylinder e) := by
  rcases SerreGraph.GeomEdge.out_toGeomEdge_eq_or_eq_rev Γ e with h | h
  · rw [h]
  · rw [h, range_openCylinder_rev]

/-- A compact subset of the total space meets the open cylinders of only finitely many geometric
edges. -/
private theorem finite_setOf_inter_range_openCylinder_out_nonempty {K : Set X.TotalSpace}
    (hK : IsCompact K) :
    {y | (K ∩ range (X.openCylinder (SerreGraph.GeomEdge.out Γ y))).Nonempty}.Finite := by
  -- choose a point of `K` in each open cylinder met by `K`, and scale the height to be one there
  have hc (y : Γ.GeomEdge) : ∃ c : ℝ,
      (K ∩ range (X.openCylinder (SerreGraph.GeomEdge.out Γ y))).Nonempty →
        ∃ q, X.openCylinder (SerreGraph.GeomEdge.out Γ y) q ∈ K ∧
          c * min (q.2 : ℝ) (1 - q.2) = 1 := by
    by_cases h : (K ∩ range (X.openCylinder (SerreGraph.GeomEdge.out Γ y))).Nonempty
    · obtain ⟨_, hK, q, rfl⟩ := h
      have hq : 0 < min (q.2 : ℝ) (1 - q.2) :=
        lt_min (unitInterval.coe_pos.mpr q.2.property.1)
          (sub_pos.mpr (unitInterval.coe_lt_one.mpr q.2.property.2))
      exact ⟨(min (q.2 : ℝ) (1 - q.2))⁻¹, fun _ => ⟨q, hK, inv_mul_cancel₀ hq.ne'⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  refine (finite_setOf_inter_nonempty hK
    (isClosed_le continuous_const (X.height c).continuous : IsClosed {z | 1 ≤ X.height c z})
    (U := fun y => range (X.openCylinder (SerreGraph.GeomEdge.out Γ y)))
    (fun y => (X.isOpenEmbedding_openCylinder _).isOpen_range)
    (fun y y' h => X.disjoint_range_openCylinder (by simpa using h)) fun z hz => ?_).subset
    fun y hy => ?_
  · rcases X.mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z with h | ⟨e, he⟩
    · obtain ⟨a, p, rfl⟩ := mem_iUnion.mp h
      rw [mem_ofPred_eq, height_vertexIncl] at hz
      exact absurd hz (by simp)
    · exact mem_iUnion_of_mem (Γ.toGeomEdge e) (by rwa [range_openCylinder_out])
  · obtain ⟨q, hqK, hq⟩ := hc y hy
    refine ⟨_, ⟨hqK, ?_⟩, mem_range_self q⟩
    simp only [mem_ofPred_eq, height_openCylinder, SerreGraph.toGeomEdge_out, hq, le_refl]

/-- A compact subset of the total space meets the open cylinders of only finitely many darts. -/
theorem finite_setOf_inter_range_openCylinder_nonempty {K : Set X.TotalSpace} (hK : IsCompact K) :
    {e | (K ∩ range (X.openCylinder e)).Nonempty}.Finite := by
  have h := (X.finite_setOf_inter_range_openCylinder_out_nonempty hK).image
    (SerreGraph.GeomEdge.out Γ)
  refine (h.union (h.image Γ.rev)).subset fun e he => ?_
  have he' : SerreGraph.GeomEdge.out Γ (Γ.toGeomEdge e) ∈ SerreGraph.GeomEdge.out Γ ''
      {y | (K ∩ range (X.openCylinder (SerreGraph.GeomEdge.out Γ y))).Nonempty} :=
    mem_image_of_mem _ (by rwa [mem_ofPred_eq, range_openCylinder_out])
  rcases SerreGraph.GeomEdge.out_toGeomEdge_eq_or_eq_rev Γ e with h | h <;> rw [h] at he'
  · exact Or.inl he'
  · exact Or.inr ⟨_, he', Γ.rev_rev e⟩

/-- **Compact subsets live over finite subgraphs.** Every compact subset of the total space lies in
the image of the total space over a subgraph with finitely many vertices and darts. -/
theorem exists_finite_subset_range_comapMap_subgraphInclusion {K : Set X.TotalSpace}
    (hK : IsCompact K) :
    ∃ (A : Set Γ.V) (D : Set Γ.E) (hsrc : ∀ e ∈ D, Γ.src e ∈ A) (hrev : ∀ e ∈ D, Γ.rev e ∈ D),
      A.Finite ∧ D.Finite ∧ K ⊆ range (X.comapMap (Γ.subgraphInclusion A D hsrc hrev)) := by
  have hD := X.finite_setOf_inter_range_openCylinder_nonempty hK
  refine ⟨{a | (K ∩ range (X.vertexIncl a)).Nonempty} ∪
      Γ.src '' {e | (K ∩ range (X.openCylinder e)).Nonempty},
    {e | (K ∩ range (X.openCylinder e)).Nonempty}, fun e he => Or.inr ⟨e, he, rfl⟩,
    fun e he => by rwa [mem_ofPred_eq, range_openCylinder_rev],
    (X.finite_setOf_inter_range_vertexIncl_nonempty hK).union (hD.image _), hD, fun z hz => ?_⟩
  rcases X.mem_iUnion_range_vertexIncl_or_exists_mem_range_openCylinder z with h | ⟨e, he⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact X.range_vertexIncl_subset_range_comapMap (Γ.subgraphInclusion _ _ _ _)
      ⟨a, Or.inl ⟨z, hz, ha⟩⟩ ha
  · refine X.range_cylinder_subset_range_comapMap (Γ.subgraphInclusion _ _ _ _)
      (⟨e, ⟨z, hz, he⟩⟩ : {e | (K ∩ range (X.openCylinder e)).Nonempty}) ?_
    obtain ⟨q, rfl⟩ := he
    exact ⟨_, (X.openCylinder_apply e q).symm⟩

end TauCeti.GraphOfSpaces
