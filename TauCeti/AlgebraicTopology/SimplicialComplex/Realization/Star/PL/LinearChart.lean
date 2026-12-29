/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.ChartedSpace
public import TauCeti.Geometry.Manifold.PLGroupoid.Transition
import Mathlib.Topology.LocalAtTarget
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.StdSimplex.Faces
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.PL.Inverse

/-!
# PL atlases from linear vertex-star charts

Let `K` be a complex on a finite vertex type, `E` a real normed space and
`I : ModelWithCorners ℝ E H` a model with corners. Suppose that every vertex `v` comes with
positions `p v w ∈ E` of the vertices `w`, whose linear extension `K.linearExtension (p v)`, linear
in barycentric coordinates on every simplex, is injective on the closed star of `v` and maps the
open star of `v` into the range of `I`, onto a set open in that range. Then these maps, restricted
to the open stars and read in `H` through `I`, are the charts of a PL atlas on `|K|`
(`AbstractSimplicialComplex.exists_chartedSpace_hasGroupoid_PLGroupoid_of_injOn_linearExtension`).
For a boundaryless model the condition is that the images of the open stars are open in `E`; for
a half-space model, such as Mathlib's `𝓡∂ d`, that they are open in the half-space. A chart
forces `E` to be finite-dimensional, since its image has nonempty interior in `E`
(`AbstractSimplicialComplex.finiteDimensional_of_nonempty_interior_image_openStarRealization`).

This is how a smooth triangulation makes a smooth manifold a PL manifold (Whitehead): the
positions are the secant approximations of the triangulation read in the charts of the manifold,
and the transition between two such charts is linear on the image of every simplex of the common
part of two stars. No link condition on `K` is used.

The two directions of each chart have ambient formulas. Forward, the chart at `v` is the
restriction of the linear map `y ↦ ∑ w, y w • p v w` of the coordinate space `ι → ℝ`. Backward,
the inverse of that linear map on the image of the closed star is piecewise affine, by the inverse
criterion `TauCeti.isPiecewiseAffineOn_inverse_of_finite_simplex_cover` applied to the closed
simplices of the closed star
(`AbstractSimplicialComplex.exists_isPiecewiseAffineOn_inverse_linearExtension_closedStar`).
The compatibility of the charts then follows from
`TauCeti.hasGroupoid_PLGroupoid_of_coordinateFormulas`.

## Main results

* `AbstractSimplicialComplex.exists_isPiecewiseAffineOn_inverse_linearExtension_closedStar`: a
  linear extension injective on a closed vertex star has a piecewise affine inverse on the image.
* `AbstractSimplicialComplex.exists_openPartialHomeomorph_openStar_linearExtension`: such a
  linear extension, read through an embedding `j` into whose range it maps the open star, with
  open preimage of the image, is a chart on the open star.
* `AbstractSimplicialComplex.finiteDimensional_of_nonempty_interior_image_openStarRealization`:
  such a chart forces `E` to be finite-dimensional.
* `AbstractSimplicialComplex.exists_chartedSpace_hasGroupoid_PLGroupoid_of_injOn_linearExtension`:
  linear vertex-star charts form a PL atlas.

## References

* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapters 1–3.
-/

public section

noncomputable section

open Set Function TauCeti
open scoped Manifold

namespace AbstractSimplicialComplex

variable {ι E : Type*} [Finite ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The inverse of a linear chart on a closed star is piecewise affine.** If the linear
extension of vertex positions `p` is injective on the closed star of `v`, then some map, which
inverts it there in barycentric coordinates, is piecewise affine on the image of the closed
star. -/
theorem exists_isPiecewiseAffineOn_inverse_linearExtension_closedStar [FiniteDimensional ℝ E]
    {p : ι → E} {v : ι} (hinj : InjOn (K.linearExtension p) (K.closedStarRealization {v})) :
    ∃ g : E → ι → ℝ,
      IsPiecewiseAffineOn g (K.linearExtension p '' K.closedStarRealization {v}) ∧
      ∀ x ∈ K.closedStarRealization {v}, g (K.linearExtension p x) = x.val := by
  classical
  have := Fintype.ofFinite ι
  set S := K.closedStarRealization {v}
  set St := PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}
  let F : (ι → ℝ) →ᴬ[ℝ] E :=
    (LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ p)).toContinuousAffineMap
  have hF (x : Realization K) : F (x.val : ι → ℝ) = K.linearExtension p x := by
    simp [F, linearExtension_eq_sum, Fintype.linearCombination_apply]
  let s (σ : {σ : Finset ι // σ ∈ St}) : Set (ι → ℝ) :=
    (fun w => (Pi.single w 1 : ι → ℝ)) '' (σ.val : Set ι)
  let g : E → ι → ℝ := invFunOn F ((fun x : Realization K => (x.val : ι → ℝ)) '' S)
  have hinjF : InjOn F ((fun x : Realization K => (x.val : ι → ℝ)) '' S) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    rw [hF, hF] at h
    rw [hinj hx hx' h]
  have hcover : ⋃ σ, convexHull ℝ (s σ) = (fun x : Realization K => (x.val : ι → ℝ)) '' S := by
    apply Subset.antisymm
    · refine iUnion_subset fun σ y hy => ?_
      obtain ⟨x, hxσ, rfl⟩ := exists_support_subset_coe_eq_of_mem_convexHull
        (PreAbstractSimplicialComplex.closedStar_le σ.property) hy
      exact ⟨x, K.mem_closedStarRealization_of_support_subset
        (PreAbstractSimplicialComplex.mem_closedStar_nonempty.mp σ.property).2
        (hxσ.trans Finset.subset_union_left) Finset.subset_union_right, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.mpr ⟨⟨x.val.support, (mem_closedStarRealization K).mp hx⟩,
        coe_mem_convexHull_support x⟩
  have hgf : ∀ y ∈ ⋃ σ, convexHull ℝ (s σ), g (F y) = y := by
    rw [hcover]
    intro y hy
    exact hinjF.leftInvOn_invFunOn hy
  have hpa := isPiecewiseAffineOn_inverse_of_finite_simplex_cover s (fun _ => F)
    (fun _ => eqOn_refl _ _) (fun σ => ?_) hgf
  · refine ⟨g, ?_, fun x hx => ?_⟩
    · rw [hcover, image_image] at hpa
      simpa only [hF] using hpa
    · rw [← hF]
      exact hgf _ (hcover ▸ ⟨x, hx, rfl⟩)
  · -- The vertices of a closed simplex are affinely independent, and `F` is injective on it.
    have hind : AffineIndependent ℝ ((↑) : s σ → ι → ℝ) := by
      have := (TauCeti.affineIndependent_pi_single ℝ (σ.val : Set ι)).range
      simp only [s]
      rwa [image_eq_range]
    have hinjσ : InjOn F (convexHull ℝ (s σ)) := fun y hy y' hy' h => by
      rw [← hgf y (mem_iUnion.mpr ⟨σ, hy⟩), ← hgf y' (mem_iUnion.mpr ⟨σ, hy'⟩), h]
    simpa only [ContinuousAffineMap.coe_toAffineMap] using hind.image_of_injOn
      (A := F.toAffineMap) (fun _ _ => by rw [ContinuousAffineMap.coe_toAffineMap]) hinjσ

omit [Finite ι] in
/-- **A linear chart on an open star.** Let `j : F → E` be a topological embedding. If the closed
star of `v` has finitely many faces, and the linear extension of vertex positions `p` is injective
on the closed star of `v` and maps the open star of `v` into the range of `j`, onto a set whose
preimage under `j` is open, then, read through `j`, it is a chart on the open star: an open
partial homeomorphism of `|K|` into `F` with the open star as source and that preimage as target.
For `j` the identity of `E` the condition is that the image of the open star is open; for `j` a
model with corners, that it is open in the range of the model. -/
theorem exists_openPartialHomeomorph_openStar_linearExtension {F : Type*} [TopologicalSpace F]
    {j : F → E} (hj : Topology.IsEmbedding j) {p : ι → E} {v : ι}
    (hfin :
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite)
    (hinj : InjOn (K.linearExtension p) (K.closedStarRealization {v}))
    (hrange : K.linearExtension p '' K.openStarRealization v ⊆ range j)
    (hopen : IsOpen (j ⁻¹' (K.linearExtension p '' K.openStarRealization v))) :
    ∃ c : OpenPartialHomeomorph (Realization K) F,
      c.source = K.openStarRealization v ∧
      c.target = j ⁻¹' (K.linearExtension p '' K.openStarRealization v) ∧
      ∀ x ∈ K.openStarRealization v, j (c x) = K.linearExtension p x := by
  set S := K.closedStarRealization {v}
  set O := K.openStarRealization v
  have hS : IsCompact S := K.isCompact_closedStarRealization hfin
  have := isCompact_iff_compactSpace.mp hS
  -- On the compact closed star the injective map is a closed embedding.
  have hSemb : Topology.IsEmbedding (S.domRestrict (K.linearExtension p)) :=
    ((continuous_linearExtension p).comp continuous_subtypeVal).isClosedEmbedding
      (hinj.injective) |>.isEmbedding
  let i : O → S := fun x => ⟨x.val, K.openStarRealization_subset_closedStarRealization v x.property⟩
  have hi : Topology.IsEmbedding i :=
    Topology.IsEmbedding.inclusion (K.openStarRealization_subset_closedStarRealization v)
  have hOemb : Topology.IsEmbedding (O.domRestrict (K.linearExtension p)) := hSemb.comp hi
  let e : O ≃ₜ (K.linearExtension p '' O) :=
    hOemb.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict _ _))
  -- The image lies in the range of `j`, so `j` identifies its preimage with it.
  let e' : (j ⁻¹' (K.linearExtension p '' O)) ≃ₜ (K.linearExtension p '' O) :=
    (hj.restrictPreimage _).toHomeomorphOfSurjective fun y => by
      obtain ⟨a, ha⟩ := hrange y.property
      exact ⟨⟨a, show j a ∈ _ from ha ▸ y.property⟩, Subtype.ext ha⟩
  have hv : vertex K v ∈ O := by simp [O, mem_openStarRealization, vertex_val]
  obtain ⟨c, hcs, hct, hc⟩ := OpenPartialHomeomorph.exists_source_eq_target_eq_of_homeomorph
    (K.isOpen_openStarRealization v) hopen (e.trans e'.symm) ⟨_, hv⟩
  refine ⟨c, hcs, hct, fun x hx => ?_⟩
  have hj' : j ((e.trans e'.symm) ⟨x, hx⟩) = (e' (e'.symm (e ⟨x, hx⟩)) : E) := rfl
  rw [hc ⟨x, hx⟩, hj', e'.apply_symm_apply]
  simp [e, Homeomorph.setCongr]

omit [Finite ι] in
/-- **A linear chart forces a finite-dimensional model.** If the closed star of `v` has finitely
many faces and the linear extension of vertex positions `p` maps the open star of `v` onto a set
with nonempty interior in `E`, for instance an open set, then `E` is finite-dimensional: that set
lies in the span of the finitely many positions of the vertices of the closed star. -/
theorem finiteDimensional_of_nonempty_interior_image_openStarRealization {p : ι → E} {v : ι}
    (hfin :
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}).faces.Finite)
    (hint : (interior (K.linearExtension p '' K.openStarRealization v)).Nonempty) :
    FiniteDimensional ℝ E := by
  set T := ⋃ σ ∈ (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex
    {v}).faces, (σ : Set ι)
  have hsub : K.linearExtension p '' K.openStarRealization v ⊆ Submodule.span ℝ (p '' T) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, linearExtension_apply, Finsupp.mem_span_image_iff_linearCombination]
    refine ⟨x.val, (Finsupp.mem_supported ℝ _).mpr ?_, rfl⟩
    exact subset_biUnion_of_mem (u := fun σ : Finset ι => (σ : Set ι))
      ((mem_closedStarRealization K).mp (K.openStarRealization_subset_closedStarRealization v hx))
  have htop : Submodule.span ℝ (p '' T) = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _ (hint.mono (interior_mono hsub))
  exact ⟨htop ▸ Submodule.fg_span ((hfin.biUnion fun σ _ => σ.finite_toSet).image p)⟩

/-- **Linear vertex-star charts form a PL atlas.** Let `K` be a complex on a finite vertex type,
and let `I : ModelWithCorners ℝ E H` be a model with corners. Suppose that, for every vertex `v`,
the linear extension of vertex positions `p v` is injective on the closed star of `v` and maps
its open star into the range of `I`, onto a set open in that range: its preimage under `I` is
open in `H`. Then `|K|` has an atlas modelled on `H` whose chart at the vertex `v` has the open
star of `v` as source and is `K.linearExtension (p v)` there when read in `E` through `I`, and
whose coordinate changes are PL. For a boundaryless model the conditions are that the images of
the open stars are open in `E`. -/
theorem exists_chartedSpace_hasGroupoid_PLGroupoid_of_injOn_linearExtension {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (p : ι → ι → E)
    (hinj : ∀ v, InjOn (K.linearExtension (p v)) (K.closedStarRealization {v}))
    (hrange : ∀ v, K.linearExtension (p v) '' K.openStarRealization v ⊆ range I)
    (hopen : ∀ v, IsOpen (I ⁻¹' (K.linearExtension (p v) '' K.openStarRealization v))) :
    ∃ C : ChartedSpace H (Realization K),
      let := C
      HasGroupoid (Realization K) (PLGroupoid I) ∧
        ∀ v, (chartAt H (vertex K v)).source = K.openStarRealization v ∧
          EqOn (extChartAt I (vertex K v)) (K.linearExtension (p v)) (K.openStarRealization v) := by
  have := Fintype.ofFinite ι
  -- A set open in the range of `I` around a point of the range has nonempty interior, since the
  -- range lies in the closure of its interior.
  have hint (v : ι) : (interior (K.linearExtension (p v) '' K.openStarRealization v)).Nonempty := by
    have hv : vertex K v ∈ K.openStarRealization v := by
      simp [mem_openStarRealization, vertex_val]
    obtain ⟨a, ha⟩ := hrange v ⟨vertex K v, hv, rfl⟩
    obtain ⟨T, hT, hTsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp <|
      I.image_mem_nhdsWithin ((hopen v).mem_nhds (by rw [mem_preimage, ha]; exact ⟨_, hv, rfl⟩))
    obtain ⟨z, hzT, hz⟩ := mem_closure_iff_nhds.mp (I.range_subset_closure_interior ⟨a, rfl⟩) _
      (interior_mem_nhds.mpr hT)
    have hzi : z ∈ interior (T ∩ range I) := by
      rw [interior_inter]
      exact ⟨hzT, hz⟩
    refine ⟨z, interior_mono (fun w hw => ?_) hzi⟩
    obtain ⟨b, hb, rfl⟩ := hTsub hw
    exact hb
  choose c hcs hct hc using fun v =>
    exists_openPartialHomeomorph_openStar_linearExtension I.isClosedEmbedding.isEmbedding
      (toFinite _) (hinj v) (hrange v) (hopen v)
  choose g hg hgx using fun v =>
    have := finiteDimensional_of_nonempty_interior_image_openStarRealization (toFinite _) (hint v)
    exists_isPiecewiseAffineOn_inverse_linearExtension_closedStar (hinj v)
  let C := K.starChartedSpace c hcs
  let := C
  refine ⟨C, hasGroupoid_PLGroupoid_of_coordinateFormulas
    (fun x : Realization K => (x.val : ι → ℝ)) fun d hd => ?_, fun v => ?_⟩
  · rw [starChartedSpace_atlas] at hd
    obtain ⟨v, rfl⟩ := hd
    refine ⟨K.closedStarRealization {v},
      ⇑(LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ (p v))), g v,
      (hcs v).trans_subset (K.openStarRealization_subset_closedStarRealization v),
      isPLOn_continuousAffineMap
        (LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ (p v))).toContinuousAffineMap
        _, ?_, fun x hx => ?_, fun y hy => ?_⟩
    · refine ((hg v).isPLOn.mono ?_)
      rintro y ⟨hy, hyI⟩
      rw [mem_preimage, hct v, mem_preimage, I.right_inv hyI] at hy
      exact image_mono (K.openStarRealization_subset_closedStarRealization v) hy
    · rw [hcs v] at hx
      simp only [LinearMap.coe_toContinuousLinearMap']
      rw [hc v x hx, linearExtension_eq_sum, Fintype.linearCombination_apply]
    · have hx : (c v).symm y ∈ K.openStarRealization v := hcs v ▸ (c v).map_target hy
      have hy' : I y = K.linearExtension (p v) ((c v).symm y) := by
        rw [← hc v _ hx, (c v).right_inv hy]
      rw [hy']
      exact hgx v _ (K.openStarRealization_subset_closedStarRealization v hx)
  · rw [extChartAt_coe, starChartedSpace_chartAt_vertex]
    exact ⟨hcs v, fun x hx => hc v x hx⟩

end AbstractSimplicialComplex
