/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Complex
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Glue
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Refinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Subcomplex

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph
import TauCeti.Geometry.Manifold.SmoothTriangulation.Rectification
import TauCeti.Geometry.Manifold.SmoothTriangulation.Refinement

/-!
# Making an embedded complex rectilinear in a chart of a manifold

Let `f : |K| → M` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex on a finite vertex
type into a manifold modelled on a finite-dimensional real normed space, and let `φ` be the
extended chart at a point `x₀`. Let `A` be a compact subset of `E` and `U` an open neighbourhood
of `A` whose points in the range of the model lie in the chart target. Suppose `K` is fine
relative to the chart: every closed simplex whose image meets `φ⁻¹(U)` is mapped into the chart
source. Then for all sufficiently fine edgewise subdivisions of `K` there is an injective star
immersion `G` of the subdivision into `M`, of class `min n ∞`, which

* is uniformly as close to `f ∘ π` as desired in the chart, where `π` is the canonical map from
  the realization of the subdivision onto `|K|`,
* equals `f ∘ π` wherever `f ∘ π` lands outside `φ⁻¹(U)`,
* is rectilinear in the chart on every closed simplex of the subdivision whose image meets
  `φ⁻¹(A)`: such a simplex is mapped into the chart source, and read in the chart `G` is the
  combination of its values at the vertices, with the barycentric coordinates as weights, and
* keeps every set `T ⊆ M` which the chart reads as a convex set, provided `f` meets `T` near
  `φ⁻¹(U)` in whole closed simplices.

The complex is not assumed to lie in one chart. Only the part of it near `φ⁻¹(U)` is moved; it
is read in the chart, straightened there by the Euclidean theorem
`TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_injective_and_eq_sum`, and carried
back. This is the step of Munkres' construction of a smooth triangulation of a manifold in which
an embedded complex is made rectilinear in a coordinate chart, before it is fitted together there
with a rectilinear triangulation of more of the manifold.

## Boundary charts

At a boundary point of a manifold modelled on a closed half-space `{y | c ≤ ℓ y}`, as Mathlib's
`𝓡∂ n`, the chart target is open only relative to the range of the model, so `U` is asked to lie
in the target only there. The Euclidean perturbation stays in the range of the model, which is
convex, so it stays in the target. Every chart reads the boundary `I.boundary M` as the hyperplane
`ℓ = c` (`ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq`), a convex set. So if `f`
sends the closed carrier simplex of every point it maps to the boundary near `φ⁻¹(U)` into the
boundary, then `G` maps every point that `f ∘ π` sends to the boundary to the boundary. This is the
hypothesis under which a perturbation keeps covering at the boundary
(`TauCeti.exists_pos_forall_subset_interior_range_of_range_eq`). If moreover `f` sends a point of
the chart source to the boundary exactly when it sends every vertex of its carrier there, then `G`
meets the boundary exactly where `f ∘ π` does. The condition on `f` is what the
secant maps need: the edge `t ↦ (t, t ^ 2)`, `-1 ≤ t ≤ 1`, meets the boundary of the upper
half-plane only at its midpoint, and its secant map is the segment at height `1`.

## Construction

Let `L` be the subcomplex of the faces of `K` whose closed simplices `f` maps into the chart
source, relabelled onto the vertices which `f` maps there (`TauCeti.chartComplex`). By the
fineness hypothesis, every closed simplex of `K` whose image meets `φ⁻¹(U)` lies in `L`. The
Euclidean theorem gives a perturbation `g` of `φ ∘ f` on the `k`-th edgewise subdivision of `L`,
which is the part of the `k`-th edgewise subdivision of `K` over `|L|`
(`AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE`). Near a
point of a closed simplex of the subdivision of `K` not over `|L|`, the map `φ ∘ f ∘ π` is
outside the closure of the region where `g` moves, so `φ⁻¹ ∘ g` and `f ∘ π` patch together
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_realizationMap_eq`).

The construction uses only that the refinement contains a copy of the edgewise subdivision of `L`
over `|L|`, and that every closed simplex of the refinement whose image meets `φ⁻¹(U)` lies in
that copy. So it applies to any refinement `π : |K'| → |K|` with these properties
(`TauCeti.IsStarMImmersion.eventually_forall_exists_isStarMImmersion_and_injective_and_eq_sum`).

## Localizing the rectification

In the construction of a smooth triangulation of a non-compact manifold (Munkres, proof of
Theorem 10.6), infinitely many chart steps are made, and the embedded complexes must stabilize
near every point. A step may then change the complex only near its chart. Let `L` be a subcomplex
which `f` maps into the chart source and which contains every closed simplex whose image meets
`φ⁻¹(U)`, and `B` a subcomplex with no vertex in common with `L`, for instance the full subcomplex
on the vertices away from the chart. The
refinement `J` of the coordinate complex of `K` which is edgewise over `|L|` and keeps `B`
(`AbstractSimplicialComplex.exists_comp_realizationMap_edgewiseSubdivision_eq_of_disjoint`) is a
refinement of this kind. The rectification on `J` leaves `B` as literally the same simplices with
the same map, since no point of `|B|` is sent into `φ⁻¹(U)`
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_and_injective_and_eq_sum_of_disjoint`).

## Main results

* `TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum`: an
  injective star immersion into a manifold can be made rectilinear in a chart near a compact set,
  on all fine edgewise subdivisions, by a perturbation which is small in the chart, equals
  `f ∘ π` wherever `f ∘ π` lands outside a prescribed open set of the chart, and keeps the sets
  read as convex sets in the chart, such as the boundary, that `f` meets in whole closed simplices.
  It meets the boundary exactly where `f ∘ π` does when `f` meets it in a full subcomplex. The
  chart may be a boundary chart.
* `TauCeti.IsStarMImmersion.eventually_forall_exists_isStarMImmersion_and_injective_and_eq_sum`:
  the same on every refinement of `K` containing a copy of the `k`-th edgewise subdivision of a
  part `L` of `K` over the chart, in which every closed simplex meeting `φ⁻¹(U)` lies.
* `TauCeti.IsStarMImmersion.exists_isStarMImmersion_and_injective_and_eq_sum_of_disjoint`: the
  same on a finite geometric subdivision of the coordinate complex of `K` which, together with the
  perturbation, leaves unchanged a subcomplex with no vertex in common with the part of `K` near
  the chart.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together embedded complexes in coordinate charts, Theorem 10.6 for the
  non-compact case).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter Metric Topology AbstractSimplicialComplex TauCeti.SetLike
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (mem_range_realizationMap_ofMapLE_iff mem_range_realizationMap_ofMapLE_of_forall_face
    realizationMap_ofMapLE_faceInclusion_comap realizationMap_ofMapLE_injective
    support_realizationMap)
open scoped Manifold ContDiff

namespace TauCeti

universe u

variable {ι : Type u}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} {K : AbstractSimplicialComplex ι} {f : Realization K → M} {x₀ : M}
  {U : Set E} {k : ℕ} {α : Type*}

namespace ChartRectification

/-- **Carrier simplices in the chart.** Let the chart read a set `T` on its source as a set `S`,
and let `f` send the closed carrier simplex of every point which it maps into `T ∩ φ⁻¹(U)` into
`T`. Then `f`, read in the chart on a complex `L` relabelled into `K` whose realization `f` maps
into the chart source, sends the closed carrier simplex of every point which it maps into `S ∩ U`
into `S`. -/
private theorem extChartAt_mem_of_support_subset [DecidableEq ι] {L : AbstractSimplicialComplex α}
    {fL : α → ι} {hL : L.toPreAbstractSimplicialComplex.map fL ≤ K.toPreAbstractSimplicialComplex}
    (hLs : ∀ y, f ((SimplicialMap.ofMapLE fL hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {T : Set M} {S : Set E}
    (hTS : ∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S)
    (hfT : ∀ x x' : Realization K,
      f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
        x'.val.support ⊆ x.val.support → f x' ∈ T)
    {z z' : Realization L}
    (hzU : extChartAt I x₀ (f ((SimplicialMap.ofMapLE fL hL).realizationMap z)) ∈ U)
    (hzS : extChartAt I x₀ (f ((SimplicialMap.ofMapLE fL hL).realizationMap z)) ∈ S)
    (hzz' : z'.val.support ⊆ z.val.support) :
    extChartAt I x₀ (f ((SimplicialMap.ofMapLE fL hL).realizationMap z')) ∈ S := by
  refine (hTS _ (hLs z')).mp (hfT _ _ ⟨hLs z, hzU⟩ ((hTS _ (hLs z)).mpr hzS) ?_)
  rw [support_realizationMap, support_realizationMap]
  exact Finset.image_subset_image hzz'

/-- **Rectilinearity along a relabelling.** Let `L` be relabelled into `K` along an injective
vertex map `e`, and let `G` be `φ.symm ∘ g` on the image of the realization of `L`, for a map `g`
into the target of a partial equivalence `φ`. If `g` is linear in barycentric coordinates on the
closed simplex of a face `ρ` of `L`, then `G` maps the closed simplex of its image into the source
of `φ`, and `φ ∘ G` is linear in barycentric coordinates there. -/
private theorem source_and_eq_sum_of_eq_sum {α β X : Type*} [DecidableEq β]
    {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β} {e : α ↪ β}
    (he : L.toPreAbstractSimplicialComplex.map e ≤ K.toPreAbstractSimplicialComplex)
    {φ : PartialEquiv X E} {g : Realization L → E} {G : Realization K → X}
    (hgt : ∀ y, g y ∈ φ.target)
    (hGe : ∀ y, G ((SimplicialMap.ofMapLE e he).realizationMap y) = φ.symm (g y))
    {ρ : Finset α} (hρ : ρ ∈ L)
    (hlin : ∀ x : StandardSimplex ρ,
      g (faceInclusion L ⟨ρ, hρ⟩ x) = ∑ a : ρ, x.val a • g (vertex L a))
    (hρK : ρ.image e ∈ K) (z : StandardSimplex (ρ.image e)) :
    G (faceInclusion K ⟨ρ.image e, hρK⟩ z) ∈ φ.source ∧
      φ (G (faceInclusion K ⟨ρ.image e, hρK⟩ z)) =
        ∑ a : ρ.image e, z.val a • φ (G (vertex K a)) := by
  rw [← realizationMap_ofMapLE_faceInclusion_comap he hρ z, hGe]
  refine ⟨φ.map_target (hgt _), ?_⟩
  rw [φ.right_inv (hgt _), hlin]
  -- Reindex the sum along the relabelling `e`.
  have hv (a : α) : φ (G (vertex K (e a))) = g (vertex L a) := by
    have := SimplicialMap.realizationMap_vertex (SimplicialMap.ofMapLE e he) a
    rw [SimplicialMap.coe_ofMapLE] at this
    rw [← this, hGe, φ.right_inv (hgt _)]
  rw [StandardSimplex.sum_image_smul_eq_sum_comap_smul z fun b => φ (G (vertex K b))]
  simp only [hv]

/-- A compact set `A` in an open set `V` has a thickening of some radius `δ > 0` whose closure lies
in `V`, and all points within `δ` of a point of the thickening lie in `V`. -/
private theorem exists_pos_closure_thickening_subset {X : Type*} [PseudoMetricSpace X]
    {A V : Set X} (hA : IsCompact A) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ δ > 0, closure (thickening δ A) ⊆ V ∧
      ∀ ⦃w w' : X⦄, w ∈ thickening δ A → dist w' w < δ → w' ∈ V := by
  obtain ⟨δ, hδ, hδU⟩ := hA.exists_cthickening_subset_open hV hAV
  refine ⟨δ / 2, half_pos hδ, (closure_thickening_subset_cthickening _ _).trans
    ((cthickening_mono (half_le_self hδ.le) A).trans hδU), fun w w' hw hww' => ?_⟩
  refine hδU (thickening_subset_cthickening _ _ ?_)
  have := thickening_thickening_subset (δ / 2) (δ / 2) A (mem_thickening_iff.mpr ⟨w, hw, hww'⟩)
  rwa [add_halves] at this

/-- **Patching a perturbation made in the chart.** Let `π : |K'| → |K|` be injective with `f ∘ π`
a `Cᵐ` star immersion, and let `L'` be relabelled into `K'`, with realization map `ψ`, such that
`f ∘ π ∘ ψ` lands in the chart source, where it reads as a continuous map `F`, and every closed
simplex of `K'` whose image under `f ∘ π` meets `φ⁻¹(U)` lies over `L'`. Let `g` be an injective
`Cᵐ` star immersion of `L'` into the range of the model which agrees with `F` outside a set `W`
whose closure lies in `U`, and stays in `U` over `W`. Then `g` lands in the chart target, and the
map equal to `φ⁻¹ ∘ g` on the image of `ψ` and to `f ∘ π` elsewhere is an injective `Cᵐ` star
immersion, equal to `f ∘ π` wherever `f ∘ π` lands outside `φ⁻¹(U)`. -/
private theorem exists_isStarMImmersion_injective_of_eq {m : WithTop ℕ∞} [IsManifold I m M]
    [IsManifold I 1 M] {κ β : Type*} [DecidableEq κ] {K' : AbstractSimplicialComplex κ}
    {L' : AbstractSimplicialComplex β} {q : β ↪ κ}
    {hq : L'.toPreAbstractSimplicialComplex.map q ≤ K'.toPreAbstractSimplicialComplex}
    {π : Realization K' → Realization K} (hf : Injective f) (hπi : Injective π)
    (hfπ : IsStarMImmersion I m (f ∘ π))
    (hK' : ∀ ρ : Face K',
      (∃ z, f (π (faceInclusion K' ρ z)) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      ρ.val ∈ L'.toPreAbstractSimplicialComplex.map q)
    (hUt : U ∩ range I ⊆ (extChartAt I x₀).target) {F g : Realization L' → E} (hFc : Continuous F)
    (hψs : ∀ y, f (π ((SimplicialMap.ofMapLE q hq).realizationMap y)) ∈ (extChartAt I x₀).source)
    (hψF : ∀ y, extChartAt I x₀ (f (π ((SimplicialMap.ofMapLE q hq).realizationMap y))) = F y)
    (hg : IsStarImmersion m g) (hgi : Injective g) (hgI : ∀ y, g y ∈ range I) {W : Set E}
    (hWU : closure W ⊆ U) (hout : ∀ y, F y ∉ W → g y = F y) (hgU : ∀ y, F y ∈ W → g y ∈ U) :
    (∀ y, g y ∈ (extChartAt I x₀).target) ∧
    ∃ G : Realization K' → M, IsStarMImmersion I m G ∧ Injective G ∧
      (∀ y, G ((SimplicialMap.ofMapLE q hq).realizationMap y) = (extChartAt I x₀).symm (g y)) ∧
      (∀ x ∉ range (SimplicialMap.ofMapLE q hq).realizationMap, G x = f (π x)) ∧
      ∀ x, f (π x) ∉ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → G x = f (π x) := by
  set φ := extChartAt I x₀
  set ψ := (SimplicialMap.ofMapLE q hq).realizationMap
  have hgt (y) : g y ∈ φ.target := by
    by_cases hy : F y ∈ W
    · exact hUt ⟨hgU y hy, hgI y⟩
    · rw [hout y hy, ← hψF]
      exact φ.map_source (hψs y)
  -- Where `g` is not moved, `φ⁻¹ ∘ g` is `f ∘ π`.
  have hfix (y) (hy : F y ∉ W) : φ.symm (g y) = f (π (ψ y)) := by
    rw [hout y hy, ← hψF, φ.left_inv (hψs y)]
  obtain ⟨G, hG, hGψ, hGout⟩ := hfπ.exists_isStarMImmersion_comp_realizationMap_eq hq
    (hg.isStarMImmersion_extChartAt_symm_comp (range_subset_iff.mpr hgt))
    fun y ⟨σ, hσ, z, hz⟩ => by
      -- Near `y`, the map `F` stays outside the closure of the region where `g` moves.
      have hyW : F y ∉ closure W := fun hyW => hσ (hK' σ ⟨z, by
        rw [hz]
        exact ⟨hψs y, by rw [mem_preimage, hψF]; exact hWU hyW⟩⟩)
      filter_upwards [(isClosed_closure.isOpen_compl.preimage hFc).mem_nhds hyW] with y' hy'
      exact hfix y' fun h' => hy' (subset_closure h')
  have hGψ' (y) : G (ψ y) = φ.symm (g y) := congrFun hGψ y
  -- `φ⁻¹ ∘ g` never takes a value of `f ∘ π` off the image of `ψ`.
  have hsep (y p) (hp : p ∉ range ψ) : φ.symm (g y) ≠ f (π p) := by
    intro hyp
    by_cases hy : F y ∈ W
    · refine hp (mem_range_realizationMap_ofMapLE_of_forall_face hq
        (P := fun p => f (π p) ∈ φ.source ∩ φ ⁻¹' U) hK' ⟨hyp ▸ φ.map_target (hgt y), ?_⟩)
      rw [mem_preimage, ← hyp, φ.right_inv (hgt y)]
      exact hgU y hy
    · rw [hfix y hy] at hyp
      exact hp ⟨y, hπi (hf hyp)⟩
  refine ⟨hgt, G, hG, ?_, hGψ', hGout, fun x hx => ?_⟩
  swap
  · -- Agreement outside `φ⁻¹(U)`.
    by_cases hxψ : x ∈ range ψ
    · obtain ⟨y, rfl⟩ := hxψ
      rw [hGψ', hfix y fun hy =>
        hx ⟨hψs y, by rw [mem_preimage, hψF]; exact hWU (subset_closure hy)⟩]
    · exact hGout x hxψ
  -- Injectivity: compare the two pieces, the image of `ψ` and its complement.
  rw [← injOn_univ, ← union_compl_self (range ψ)]
  refine (injOn_union disjoint_compl_right).mpr ⟨?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ hyy'
    rw [hGψ', hGψ'] at hyy'
    exact congrArg _ (hgi (φ.symm.injOn (hgt y) (hgt y') hyy'))
  · intro p hp p' hp' hpp'
    rw [hGout p hp, hGout p' hp'] at hpp'
    exact hπi (hf hpp')
  · rintro _ ⟨y, rfl⟩ p hp
    rw [hGψ', hGout p hp]
    exact hsep y p hp

/-- **Rectilinearity of a patched perturbation.** In the situation of
`exists_isStarMImmersion_injective_of_eq`, let `g` be linear in barycentric coordinates on every
closed simplex of `L'` whose image meets `A ⊆ U`, and suppose `F` lies in `U` wherever `g` lies in
`A`. Then the patched map `G` lands in the chart source on every closed simplex of `K'` whose image
meets `φ⁻¹(A)`, and is linear in barycentric coordinates there, read in the chart. -/
private theorem source_and_eq_sum_of_forall_face {κ β : Type*} [DecidableEq κ]
    {K' : AbstractSimplicialComplex κ} {L' : AbstractSimplicialComplex β} {q : β ↪ κ}
    {hq : L'.toPreAbstractSimplicialComplex.map q ≤ K'.toPreAbstractSimplicialComplex}
    {π : Realization K' → Realization K}
    (hK' : ∀ ρ : Face K',
      (∃ z, f (π (faceInclusion K' ρ z)) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      ρ.val ∈ L'.toPreAbstractSimplicialComplex.map q)
    {A : Set E} (hAU : A ⊆ U) {F g : Realization L' → E}
    (hψs : ∀ y, f (π ((SimplicialMap.ofMapLE q hq).realizationMap y)) ∈ (extChartAt I x₀).source)
    (hψF : ∀ y, extChartAt I x₀ (f (π ((SimplicialMap.ofMapLE q hq).realizationMap y))) = F y)
    (hgt : ∀ y, g y ∈ (extChartAt I x₀).target) (hAF : ∀ y, g y ∈ A → F y ∈ U)
    (hlin : ∀ ρ : Face L', (∃ x : StandardSimplex ρ.val, g (faceInclusion _ ρ x) ∈ A) →
      ∀ x : StandardSimplex ρ.val, g (faceInclusion _ ρ x) = ∑ a : ρ.val, x.val a • g (vertex _ a))
    {G : Realization K' → M}
    (hGψ : ∀ y, G ((SimplicialMap.ofMapLE q hq).realizationMap y) = (extChartAt I x₀).symm (g y))
    (hGout : ∀ x ∉ range (SimplicialMap.ofMapLE q hq).realizationMap, G x = f (π x))
    (ρ : Face K')
    (hρ : ∃ z, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A)
    (z : StandardSimplex ρ.val) :
    G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∧
      extChartAt I x₀ (G (faceInclusion _ ρ z)) =
        ∑ a : ρ.val, z.val a • extChartAt I x₀ (G (vertex _ a)) := by
  set φ := extChartAt I x₀
  -- Such a simplex lies over `L'`, where `G` is `φ⁻¹ ∘ g` and `g` is rectilinear.
  obtain ⟨z₀, hz₀s, hz₀A⟩ := hρ
  have hz₀ : faceInclusion _ ρ z₀ ∈ range (SimplicialMap.ofMapLE q hq).realizationMap := by
    by_contra hn
    rw [hGout _ hn] at hz₀s hz₀A
    exact hn (mem_range_realizationMap_ofMapLE_of_forall_face hq
      (P := fun p => f (π p) ∈ φ.source ∩ φ ⁻¹' U) hK' ⟨hz₀s, hAU hz₀A⟩)
  obtain ⟨y₀, hy₀⟩ := hz₀
  rw [← hy₀, hGψ, mem_preimage, φ.right_inv (hgt y₀)] at hz₀A
  have hmem := hK' ρ ⟨z₀, by
    rw [← hy₀]
    exact ⟨hψs y₀, by rw [mem_preimage, hψF]; exact hAF y₀ hz₀A⟩⟩
  obtain ⟨ρv, hρK⟩ := ρ
  obtain ⟨ρ', hρ', rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hmem
  have hρ'z₀ := realizationMap_ofMapLE_faceInclusion_comap hq hρ' z₀
  have hlin' := hlin ⟨ρ', hρ'⟩ ⟨StandardSimplex.comap z₀, by
    rw [realizationMap_ofMapLE_injective q.injective hq (hρ'z₀.trans hy₀.symm)]
    exact hz₀A⟩
  exact source_and_eq_sum_of_eq_sum hq hgt hGψ hρ' hlin' hρK z

/-- **Hyperplanes in the chart.** Let the chart read a set `T` on its source as the hyperplane
`ℓ = c`, and let `f` meet `T`, at the points it sends into the chart source, exactly at those all of
whose carrier vertices it sends into `T`. Then `f`, read in the chart on a complex `L` relabelled
into `K` whose realization `f` maps into the chart source, meets the hyperplane exactly at the
points all of whose carrier vertices it sends there. -/
private theorem apply_eq_iff_forall_mem_support [DecidableEq ι] {L : AbstractSimplicialComplex α}
    {fL : α → ι} {hL : L.toPreAbstractSimplicialComplex.map fL ≤ K.toPreAbstractSimplicialComplex}
    (hLs : ∀ y, f ((SimplicialMap.ofMapLE fL hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {T : Set M} {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hTℓ : ∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c)
    (hfT : ∀ x, f x ∈ (extChartAt I x₀).source →
      (f x ∈ T ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ T)) (z : Realization L) :
    ℓ (extChartAt I x₀ (f ((SimplicialMap.ofMapLE fL hL).realizationMap z))) = c ↔
      ∀ v ∈ z.val.support,
        ℓ (extChartAt I x₀ (f ((SimplicialMap.ofMapLE fL hL).realizationMap (vertex L v)))) =
          c := by
  rw [← hTℓ _ (hLs z), hfT _ (hLs z), support_realizationMap, Finset.forall_mem_image]
  refine forall₂_congr fun v _ => ?_
  rw [← SimplicialMap.realizationMap_vertex]
  exact hTℓ _ (hLs _)

/-- **Sets read as convex sets, after patching.** Let `G` be equal to `φ⁻¹ ∘ g` on the image of
`ψ`, for `g` in the chart target, and to `f ∘ π` elsewhere, where `f ∘ π ∘ ψ` lands in the chart
source and reads there as `F`. If the chart reads `T` as `S`, and `g` sends into `S` every point
which `F` sends there, then `G` sends into `T` every point which `f ∘ π` sends there. -/
private theorem mem_of_forall_mem {κ β : Type*} [DecidableEq κ] {K' : AbstractSimplicialComplex κ}
    {L' : AbstractSimplicialComplex β} {q : β ↪ κ}
    {hq : L'.toPreAbstractSimplicialComplex.map q ≤ K'.toPreAbstractSimplicialComplex}
    {π : Realization K' → Realization K} {T : Set M} {S : Set E}
    (hTS : ∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S)
    {F g : Realization L' → E}
    (hψs : ∀ y, f (π ((SimplicialMap.ofMapLE q hq).realizationMap y)) ∈ (extChartAt I x₀).source)
    (hψF : ∀ y, extChartAt I x₀ (f (π ((SimplicialMap.ofMapLE q hq).realizationMap y))) = F y)
    (hgt : ∀ y, g y ∈ (extChartAt I x₀).target) {G : Realization K' → M}
    (hGψ : ∀ y, G ((SimplicialMap.ofMapLE q hq).realizationMap y) = (extChartAt I x₀).symm (g y))
    (hGout : ∀ x ∉ range (SimplicialMap.ofMapLE q hq).realizationMap, G x = f (π x))
    (hgS : ∀ y, F y ∈ S → g y ∈ S) {x : Realization K'} (hx : f (π x) ∈ T) : G x ∈ T := by
  by_cases hxψ : x ∈ range (SimplicialMap.ofMapLE q hq).realizationMap
  · obtain ⟨y, rfl⟩ := hxψ
    rw [hGψ]
    refine (hTS _ ((extChartAt I x₀).map_target (hgt y))).mpr ?_
    rw [(extChartAt I x₀).right_inv (hgt y)]
    exact hgS y (by rw [← hψF]; exact (hTS _ (hψs y)).mp hx)
  · rwa [hGout x hxψ]

/-- **Hyperplanes, after patching.** In the situation of `mem_of_forall_mem`, if the chart reads `T`
as the hyperplane `ℓ = c`, and `g` meets the hyperplane exactly where `F` does, then `G` meets `T`
exactly where `f ∘ π` does. -/
private theorem mem_iff_of_forall_eq_iff {κ β : Type*} [DecidableEq κ]
    {K' : AbstractSimplicialComplex κ} {L' : AbstractSimplicialComplex β} {q : β ↪ κ}
    {hq : L'.toPreAbstractSimplicialComplex.map q ≤ K'.toPreAbstractSimplicialComplex}
    {π : Realization K' → Realization K} {T : Set M} {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hTℓ : ∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c)
    {F g : Realization L' → E}
    (hψs : ∀ y, f (π ((SimplicialMap.ofMapLE q hq).realizationMap y)) ∈ (extChartAt I x₀).source)
    (hψF : ∀ y, extChartAt I x₀ (f (π ((SimplicialMap.ofMapLE q hq).realizationMap y))) = F y)
    (hgt : ∀ y, g y ∈ (extChartAt I x₀).target) {G : Realization K' → M}
    (hGψ : ∀ y, G ((SimplicialMap.ofMapLE q hq).realizationMap y) = (extChartAt I x₀).symm (g y))
    (hGout : ∀ x ∉ range (SimplicialMap.ofMapLE q hq).realizationMap, G x = f (π x))
    (hgT : ∀ y, ℓ (g y) = c ↔ ℓ (F y) = c) (x : Realization K') : G x ∈ T ↔ f (π x) ∈ T := by
  by_cases hxψ : x ∈ range (SimplicialMap.ofMapLE q hq).realizationMap
  · obtain ⟨y, rfl⟩ := hxψ
    rw [hGψ, hTℓ _ ((extChartAt I x₀).map_target (hgt y)), (extChartAt I x₀).right_inv (hgt y),
      hgT y, hTℓ _ (hψs y), hψF]
  · rw [hGout x hxψ]

/-- **Injectivity of the relabelling.** Let `L` be relabelled into `K` along a vertex map, with
realization map `j`, and let the `k`-th edgewise subdivision of `L`, `k ≠ 0`, be relabelled into
a complex `K'` along an injective vertex map, with realization map `ψ`. If `π ∘ ψ = j ∘ π_L` for
an injective map `π : |K'| → |K|`, then the vertex map of `j` is injective, since `π_L` is onto. -/
private theorem injective_of_realizationMap_eq [DecidableEq ι] [LinearOrder α]
    {L : AbstractSimplicialComplex α} {fL : α → ι}
    {hL : L.toPreAbstractSimplicialComplex.map fL ≤ K.toPreAbstractSimplicialComplex}
    (hk : k ≠ 0) {κ : Type*} [DecidableEq κ] {K' : AbstractSimplicialComplex κ}
    {π : Realization K' → Realization K} {q : L.EdgewiseVertex k ↪ κ}
    {hq : (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map q ≤
      K'.toPreAbstractSimplicialComplex} (hπi : Injective π)
    (hπψ : ∀ y, π ((SimplicialMap.ofMapLE q hq).realizationMap y) =
      (SimplicialMap.ofMapLE fL hL).realizationMap (edgewiseSubdivisionRealizationMap L k y)) :
    Injective fL := by
  rw [← SimplicialMap.coe_ofMapLE fL hL, ← SimplicialMap.realizationMap_injective_iff]
  refine Injective.of_comp_right (fun y y' hyy' => realizationMap_ofMapLE_injective q.injective hq
    (hπi ?_)) (edgewiseSubdivisionRealizationMap_surjective hk)
  rw [hπψ, hπψ]
  exact hyy'

end ChartRectification

open ChartRectification in
/-- **Making an embedded complex rectilinear in a chart, on any refinement which is edgewise over
the chart.** Let `f` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex `K` into a `Cⁿ`
manifold modelled on a finite-dimensional real normed space, and let `φ` be the extended chart at
`x₀`. Let `L` be a complex on a finite linearly ordered vertex type, relabelled into `K` along a
vertex map with realization map `j`, such that `f ∘ j` lands in the chart source. The
complex `K` itself may be infinite. Let `A` be a compact set, `U` an open neighbourhood of `A`
whose points in the range of the model lie in the chart target, and `ε > 0`.

Then for all sufficiently large `k` the following holds. Let `π : |K'| → |K|` be an injective map
from the realization of a complex `K'`, on a vertex type in the universe of that of `K`, such
that `f ∘ π` is a `Cⁿ` star immersion, and let the `k`-th edgewise subdivision of `L` be
relabelled into `K'` along an injective vertex map with realization map `ψ`, such that
`π ∘ ψ = j ∘ π_L`, where `π_L` is the canonical map onto `|L|`.
Suppose that every closed simplex of `K'` whose image under `f ∘ π` meets `φ⁻¹(U)` is the image
of a face of the edgewise subdivision of `L`. Then `K'` has an injective star immersion `G` into
`M` of class `min n ∞` with the following properties:

* at every point which `f ∘ π` sends into the chart source, `G` lands in the chart source, within
  `ε` of `f ∘ π` read in the chart;
* `G` agrees with `f ∘ π` at every point that `f ∘ π` sends outside `φ⁻¹(U)`;
* on every closed simplex of `K'` whose image under `G` meets `φ⁻¹(A)`, `G` lands in the chart
  source and, read in the chart, is linear in barycentric coordinates;
* `G` keeps every set `T` which the chart reads as a convex set, as soon as `f` sends the closed
  carrier simplex of each point which it maps into `T ∩ φ⁻¹(U)` into `T`;
* `G` meets a set `T`, which the chart reads as the hyperplane `ℓ = c` bounding a half-space
  containing the chart target, exactly where `f ∘ π` does, as soon as `f` meets `T`, at the points
  it sends into the chart source, exactly at those all of whose carrier vertices it sends into `T`.

The refinement `K'` may be the `k`-th edgewise subdivision of `K` itself, with `L` the part of `K`
over the chart
(`TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum`), or a
geometric subdivision of `K` which is edgewise over `L` only and leaves the part of `K` away from
the chart unchanged
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_and_injective_and_eq_sum_of_disjoint`). -/
theorem IsStarMImmersion.eventually_forall_exists_isStarMImmersion_and_injective_and_eq_sum
    [DecidableEq ι] [FiniteDimensional ℝ E] [IsManifold I n M]
    (h : IsStarMImmersion I n f) (hn : 1 ≤ n) (hf : Injective f) [LinearOrder α] [Finite α]
    {L : AbstractSimplicialComplex α} {fL : α → ι}
    (hL : L.toPreAbstractSimplicialComplex.map fL ≤ K.toPreAbstractSimplicialComplex)
    (hLs : ∀ y, f ((SimplicialMap.ofMapLE fL hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {A : Set E} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hUt : U ∩ range I ⊆ (extChartAt I x₀).target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ {κ : Type u} [DecidableEq κ] {K' : AbstractSimplicialComplex κ}
      {π : Realization K' → Realization K} {q : L.EdgewiseVertex k ↪ κ}
      (hq : (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map q ≤
        K'.toPreAbstractSimplicialComplex),
      Injective π → IsStarMImmersion I n (f ∘ π) →
      (∀ y, π ((SimplicialMap.ofMapLE q hq).realizationMap y) =
        (SimplicialMap.ofMapLE fL hL).realizationMap (edgewiseSubdivisionRealizationMap L k y)) →
      (∀ ρ : Face K',
        (∃ z, f (π (faceInclusion K' ρ z)) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
        ρ.val ∈ (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map q) →
      ∃ G : Realization K' → M,
        IsStarMImmersion I (min n ∞) G ∧ Injective G ∧
        (∀ x, f (π x) ∈ (extChartAt I x₀).source →
          G x ∈ (extChartAt I x₀).source ∧
            ‖extChartAt I x₀ (G x) - extChartAt I x₀ (f (π x))‖ < ε) ∧
        (∀ x, f (π x) ∉ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → G x = f (π x)) ∧
        (∀ ρ : Face K',
          (∃ z, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A) →
          ∀ z : StandardSimplex ρ.val, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∧
            extChartAt I x₀ (G (faceInclusion _ ρ z)) =
              ∑ a : ρ.val, z.val a • extChartAt I x₀ (G (vertex _ a))) ∧
        (∀ (T : Set M) (S : Set E), Convex ℝ S →
          (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S) →
          (∀ x x' : Realization K,
            f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
              x'.val.support ⊆ x.val.support → f x' ∈ T) →
          ∀ x, f (π x) ∈ T → G x ∈ T) ∧
        ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
          (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
          (∀ x, f x ∈ (extChartAt I x₀).source →
            (f x ∈ T ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ T)) →
          ∀ x, G x ∈ T ↔ f (π x) ∈ T := by
  -- Unless the relabelling of `L` is injective, no refinement satisfies the hypotheses.
  by_cases hfL : Injective fL
  swap
  · filter_upwards [eventually_ne_atTop 0] with k hk0 κ _ K' π q hq hπi _ hπψ _
    exact absurd (injective_of_realizationMap_eq hk0 hπi hπψ) hfL
  set φ := extChartAt I x₀
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  -- Read `f` in the chart on `L`.
  set F₀ := φ ∘ f ∘ (SimplicialMap.ofMapLE fL hL).realizationMap
  have hF₀s : IsStarImmersion n F₀ :=
    (h.comp_realizationMap_of_injective _ (by rwa [SimplicialMap.coe_ofMapLE])
      ).isStarImmersion_extChartAt_comp (range_subset_iff.mpr hLs)
  have hF₀i : Injective F₀ := fun y y' hyy' =>
    realizationMap_ofMapLE_injective hfL hL (hf (φ.injOn (hLs y) (hLs y') hyy'))
  -- The Euclidean perturbation moves only points of the `δ`-thickening of `A`, by less than `δ`.
  obtain ⟨δ, hδ, hcl, hnear⟩ := exists_pos_closure_thickening_subset hA hU hAU
  filter_upwards [hF₀s.eventually_exists_isStarImmersion_and_injective_and_eq_sum hn hF₀i hA
    isOpen_thickening (self_subset_thickening hδ A) (lt_min hδ hε)]
    with k ⟨g, hg, hgi, hclose, hout, hlin, hconv, hhyp⟩
  intro κ _ K' π q hq hπi hfπ hπψ hK'
  set ψ := (SimplicialMap.ofMapLE q hq).realizationMap
  have hfψ (y) : f (π (ψ y)) ∈ φ.source := hπψ y ▸ hLs _
  have hφψ (y) : φ (f (π (ψ y))) = F₀ (edgewiseSubdivisionRealizationMap L k y) := by rw [hπψ]; rfl
  have hdist (y) : dist (g y) (F₀ (edgewiseSubdivisionRealizationMap L k y)) < δ :=
    (dist_eq_norm _ _).trans_lt ((hclose y).trans_le (min_le_left _ _))
  -- The perturbation `g` stays in the range of the model, which is convex.
  have hF₀I (z) : F₀ z ∈ range I := extChartAt_target_subset_range x₀ (φ.map_source (hLs z))
  obtain ⟨hgt, G, hG, hGi, hGψ, hGout, hGU⟩ := exists_isStarMImmersion_injective_of_eq hf hπi
    (hfπ.of_le (min_le_left _ _)) hK' hUt
    (hF₀s.continuous.comp continuous_edgewiseSubdivisionRealizationMap) hfψ hφψ hg hgi
    (fun y => hconv _ I.convex_range (fun _ z' _ _ _ => hF₀I z') y (hF₀I _)) hcl hout
    fun y hy => hnear hy (hdist y)
  refine ⟨G, hG, hGi, fun x hx => ?_, hGU,
    source_and_eq_sum_of_forall_face hK' hAU hfψ hφψ hgt (fun y hy => hcl (subset_closure
      (mem_thickening_iff.mpr ⟨g y, hy, by rw [dist_comm]; exact hdist y⟩))) hlin hGψ hGout,
    fun T S hS hTS hfT x hx => mem_of_forall_mem hTS hfψ hφψ hgt hGψ hGout
      (hconv S hS fun _ _ hzA hzS hzz' => extChartAt_mem_of_support_subset hLs hTS hfT
        (hcl (subset_closure hzA)) hzS hzz') hx,
    fun T ℓ c hℓ hTℓ hfT => mem_iff_of_forall_eq_iff hTℓ hfψ hφψ hgt hGψ hGout
      (hhyp ℓ c (fun z => hℓ _ (φ.map_source (hLs z)))
        (apply_eq_iff_forall_mem_support hLs hTℓ hfT))⟩
  -- Closeness in the chart.
  by_cases hxψ : x ∈ range ψ
  · obtain ⟨y, rfl⟩ := hxψ
    rw [hGψ, φ.right_inv (hgt y), hφψ]
    exact ⟨φ.map_target (hgt y), (hclose y).trans_le (min_le_right _ _)⟩
  · rw [hGout x hxψ, sub_self, norm_zero]
    exact ⟨hx, hε⟩

section Edgewise

variable [LinearOrder ι] [DecidableEq (K.EdgewiseVertex k)]

/-- **Fineness.** A closed simplex of the edgewise subdivision of `K` whose image under `f ∘ π`
meets `φ⁻¹(U)` lies over `chartComplex`. -/
private theorem ChartRectification.mem_map_of_mem_preimage
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    (ρ : Face (K.edgewiseSubdivision k))
    (hρ : ∃ z, f (edgewiseSubdivisionRealizationMap K k (faceInclusion _ ρ z)) ∈
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) :
    ρ.val ∈ ((chartComplex I f x₀).edgewiseSubdivision k).toPreAbstractSimplicialComplex.map
      (PreAbstractSimplicialComplex.EdgewiseVertex.map (k := k)
        (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀)))) := by
  refine (PreAbstractSimplicialComplex.mem_map_edgewiseSubdivision_iff _).mpr ⟨ρ.property, ?_⟩
  -- The entries of `ρ` span a face `σ` of `K` whose image meets `φ⁻¹(U)`.
  let σ : Face K := ⟨_, PreAbstractSimplicialComplex.biUnion_image_mem_of_mem_edgewiseSubdivision
    ρ.property⟩
  have hρσ : ∀ u ∈ ρ.val, ∀ l, u.val l ∈ σ.val := fun u hu l =>
    Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  obtain ⟨z, hz⟩ := hρ
  rw [show edgewiseSubdivisionRealizationMap K k (faceInclusion _ ρ z) =
      faceInclusion K σ (edgewiseSubdivisionFaceMap hρσ z) from
    congrFun (edgewiseSubdivisionRealizationMap_comp_faceInclusion ρ σ hρσ) z] at hz
  refine (mem_map_chartComplex_iff (OrderEmbedding.coe_subtype _)).mpr
    ⟨σ.property, fun x hx => ?_⟩
  obtain ⟨w, rfl⟩ := (mem_range_faceInclusion_iff K σ x).mpr hx
  exact hfine σ ⟨_, hz⟩ ⟨w, rfl⟩

end Edgewise

open ChartRectification in
/-- **Making an embedded complex rectilinear in a chart.** Let `f` be an injective `Cⁿ` star
immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into a `Cⁿ` manifold modelled on a
finite-dimensional real normed space, and let `φ` be the extended chart at `x₀`. Let `A` be a
compact set and `U` an open neighbourhood of `A` whose points in the range of the model lie in
the chart target, and suppose that every closed simplex of `K` whose image meets `φ⁻¹(U)` is
mapped into the chart source. Let `ε > 0`. For all sufficiently large `k`, the `k`-th edgewise
subdivision of `K` has an injective star immersion `G` into `M` of class `min n ∞` with the
following properties, where `π` is the canonical map onto `|K|`:

* at every point which `f ∘ π` sends into the chart source, `G` lands in the chart source, within
  `ε` of `f ∘ π` read in the chart;
* `G` agrees with `f ∘ π` at every point that `f ∘ π` sends outside `φ⁻¹(U)`;
* on every closed simplex of the subdivision whose image under `G` meets `φ⁻¹(A)`, `G` lands in
  the chart source and, read in the chart, is linear in barycentric coordinates: it is the
  combination of the values of `φ ∘ G` at the vertices of the simplex, with the barycentric
  coordinates as weights;
* `G` keeps every set `T` which the chart reads as a convex set `S`, on its source, as soon as
  `f` sends the closed carrier simplex of each point which it maps into `T ∩ φ⁻¹(U)` into `T`
  (every point whose barycentric support lies in the support of that point): it maps every point
  that `f ∘ π` sends into `T` into `T`.

* `G` meets a set `T`, which the chart reads as the hyperplane `ℓ = c` bounding a half-space
  containing the chart target, exactly where `f ∘ π` does, as soon as `f` meets `T`, at the points
  it sends into the chart source, exactly at those all of whose carrier vertices it sends into `T`.

For a model with range a closed half-space `{y | c ≤ ℓ y}` and `ℓ ≠ 0`, the boundary
`I.boundary M` is such a set, with `S` the hyperplane `ℓ = c`
(`ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq`). -/
theorem IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum [Finite ι]
    [LinearOrder ι] [FiniteDimensional ℝ E] [IsManifold I n M] (h : IsStarMImmersion I n f)
    (hn : 1 ≤ n) (hf : Injective f) {A : Set E} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ⊆ U) (hUt : U ∩ range I ⊆ (extChartAt I x₀).target)
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ G : Realization (K.edgewiseSubdivision k) → M,
      IsStarMImmersion I (min n ∞) G ∧ Injective G ∧
      (∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ (extChartAt I x₀).source →
        G x ∈ (extChartAt I x₀).source ∧
          ‖extChartAt I x₀ (G x) - extChartAt I x₀ (f (edgewiseSubdivisionRealizationMap K k x))‖ <
            ε) ∧
      (∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∉
          (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U →
        G x = f (edgewiseSubdivisionRealizationMap K k x)) ∧
      (∀ ρ : Face (K.edgewiseSubdivision k),
        (∃ z, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A) →
        ∀ z : StandardSimplex ρ.val, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∧
          extChartAt I x₀ (G (faceInclusion _ ρ z)) =
            ∑ a : ρ.val, z.val a • extChartAt I x₀ (G (vertex _ a))) ∧
      (∀ (T : Set M) (S : Set E), Convex ℝ S →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S) →
        (∀ x x' : Realization K,
          f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
            x'.val.support ⊆ x.val.support → f x' ∈ T) →
        ∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ T → G x ∈ T) ∧
      ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
        (∀ x, f x ∈ (extChartAt I x₀).source →
          (f x ∈ T ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ T)) →
        ∀ x, G x ∈ T ↔ f (edgewiseSubdivisionRealizationMap K k x) ∈ T := by
  -- The part `chartComplex` of `K` over the chart, with its edgewise subdivisions relabelled into
  -- those of `K`, satisfies the hypotheses of the general theorem.
  have hle := map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀))
  filter_upwards [h.eventually_forall_exists_isStarMImmersion_and_injective_and_eq_sum hn hf hle
    (apply_realizationMap_chartComplex_mem_extChartAt_source (OrderEmbedding.coe_subtype _))
    hA hU hAU hUt hε] with k hk
  exact hk (PreAbstractSimplicialComplex.map_edgewiseSubdivision_le hle)
    edgewiseSubdivisionRealizationMap_injective (h.comp_edgewiseSubdivisionRealizationMap k)
    (edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE _) (mem_map_of_mem_preimage hfine)

section Disjoint

attribute [local instance] Classical.decEq

/-- **Making an embedded complex rectilinear in a chart, keeping a subcomplex away from the
chart.** Let `f` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex `K` on a finite vertex
type into a `Cⁿ` manifold modelled on a finite-dimensional real normed space, and let `φ` be the
extended chart at `x₀`. Let `A` be a compact set, `U` an open neighbourhood of `A` whose points in
the range of the model lie in the chart target, and `ε > 0`. Let `L` and `B` be complexes
relabelled into `K` along injective vertex maps with disjoint ranges, with realization maps `j_L`
and `j_B`, such that `f ∘ j_L` lands in the chart source and every closed simplex of `K` whose
image meets `φ⁻¹(U)` is the image of a face of `L`.

Then the coordinate complex of `K` has a finite geometric subdivision `J`, with refinement
homeomorphism `e : |J| → |K|`, which keeps `B` unchanged: there is an injective map `g'` from the
vertices of `B` to those of `J`, relabelling `B` into `J`, such that `e ∘ g' = j_B`, the vertices
of `J` in the image of `g'` are those that `e` sends into the image of `j_B`, and every face of `J`
with vertices in the image of `g'` is the image of a face of `B`. And `J` has an injective star
immersion `G` into `M` of class `min n ∞` which

* agrees with `f` on `B`: `G ∘ g' = f ∘ j_B`;
* at every point which `f ∘ e` sends into the chart source, lands in the chart source, within `ε`
  of `f ∘ e` read in the chart;
* agrees with `f ∘ e` at every point that `f ∘ e` sends outside `φ⁻¹(U)`;
* on every closed simplex of `J` whose image meets `φ⁻¹(A)`, lands in the chart source and, read in
  the chart, is linear in barycentric coordinates;
* keeps every set `T` which the chart reads as a convex set, as soon as `f` sends the closed
  carrier simplex of each point which it maps into `T ∩ φ⁻¹(U)` into `T`;
* meets a set `T`, which the chart reads as the hyperplane `ℓ = c` bounding a half-space containing
  the chart target, exactly where `f ∘ e` does, as soon as `f` meets `T`, at the points it sends
  into the chart source, exactly at those all of whose carrier vertices it sends into `T`.

The subdivision `J` is edgewise over `|L|`, where the rectification is made, and leaves `B`, the
part of the complex away from the chart, as literally the same simplices with the same map. This is
the rectification of one chart step of the construction of a smooth triangulation of a non-compact
manifold, in which the embedded complex must stabilize near every point. -/
theorem IsStarMImmersion.exists_isStarMImmersion_and_injective_and_eq_sum_of_disjoint [Finite ι]
    [FiniteDimensional ℝ E] [IsManifold I n M] (h : IsStarMImmersion I n f) (hn : 1 ≤ n)
    (hf : Injective f) {L : AbstractSimplicialComplex α} {fL : α ↪ ι}
    (hL : L.toPreAbstractSimplicialComplex.map fL ≤ K.toPreAbstractSimplicialComplex)
    (hLs : ∀ y, f ((SimplicialMap.ofMapLE fL hL).realizationMap y) ∈ (extChartAt I x₀).source)
    (hLU : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map fL)
    {β : Type*} {B : AbstractSimplicialComplex β} {fB : β ↪ ι}
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    (hLB : Disjoint (range fL) (range fB)) {A : Set E} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ⊆ U) (hUt : U ∩ range I ⊆ (extChartAt I x₀).target) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (g' : β ↪ J.vertices)
      (hg' : B.toPreAbstractSimplicialComplex.map g' ≤
        J.vertexScheme.toPreAbstractSimplicialComplex),
      hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g' hg').realizationMap =
          (SimplicialMap.ofMapLE fB hB).realizationMap ∧
      (∀ v, v ∈ range g' ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
          range (SimplicialMap.ofMapLE fB hB).realizationMap) ∧
      (∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g' →
          ρ ∈ B.toPreAbstractSimplicialComplex.map g') ∧
      ∃ G : Realization J.vertexScheme → M,
        IsStarMImmersion I (min n ∞) G ∧ Injective G ∧
        G ∘ (SimplicialMap.ofMapLE g' hg').realizationMap =
          f ∘ (SimplicialMap.ofMapLE fB hB).realizationMap ∧
        (∀ x, f (hJ.coordinateRealizationHomeomorph hJf x) ∈ (extChartAt I x₀).source →
          G x ∈ (extChartAt I x₀).source ∧
            ‖extChartAt I x₀ (G x) -
              extChartAt I x₀ (f (hJ.coordinateRealizationHomeomorph hJf x))‖ < ε) ∧
        (∀ x, f (hJ.coordinateRealizationHomeomorph hJf x) ∉
            (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U →
          G x = f (hJ.coordinateRealizationHomeomorph hJf x)) ∧
        (∀ ρ : Face J.vertexScheme,
          (∃ z, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A) →
          ∀ z : StandardSimplex ρ.val, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∧
            extChartAt I x₀ (G (faceInclusion _ ρ z)) =
              ∑ a : ρ.val, z.val a • extChartAt I x₀ (G (vertex _ a))) ∧
        (∀ (T : Set M) (S : Set E), Convex ℝ S →
          (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S) →
          (∀ x x' : Realization K,
            f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
              x'.val.support ⊆ x.val.support → f x' ∈ T) →
          ∀ x, f (hJ.coordinateRealizationHomeomorph hJf x) ∈ T → G x ∈ T) ∧
        ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
          (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
          (∀ x, f x ∈ (extChartAt I x₀).source →
            (f x ∈ T ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ T)) →
          ∀ x, G x ∈ T ↔ f (hJ.coordinateRealizationHomeomorph hJf x) ∈ T := by
  -- The edgewise subdivision of `L` needs an order on its vertices; any one will do.
  have : Finite α := Finite.of_injective fL fL.injective
  have := Fintype.ofFinite α
  let : LinearOrder α := LinearOrder.lift' _ (Fintype.equivFin α).injective
  obtain ⟨k, hk, hk0⟩ := ((h.eventually_forall_exists_isStarMImmersion_and_injective_and_eq_sum
    hn hf hL hLs hA hU hAU hUt hε).and (eventually_ne_atTop 0)).exists
  obtain ⟨J, hJ, hJf, ⟨q, hq, hsq, hqv, hqf⟩, g', hg', hsq', hv', hface'⟩ :=
    exists_comp_realizationMap_edgewiseSubdivision_eq_of_disjoint hL hB hLB hk0
  -- A closed simplex of `J` whose image meets `φ⁻¹(U)` lies in a closed simplex `σ` of `K` meeting
  -- it, which lies over `L`; so its vertices lie over `L`, and it is a face of the copy of the
  -- edgewise subdivision of `L`.
  have hJU (ρ : Face J.vertexScheme)
      (hρ : ∃ z, f (hJ.coordinateRealizationHomeomorph hJf (faceInclusion _ ρ z)) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) :
      ρ.val ∈ (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map q := by
    obtain ⟨σ, φσ, hφσ, -, -⟩ :=
      hJ.exists_faceInclusion_eq_and_isSimplexImmersion_comp (I := I) (M := M) (n := n) hJf ρ
    obtain ⟨z, hz⟩ := hρ
    have hσ := hLU σ ⟨φσ z, by rwa [hφσ]⟩
    refine hqf ρ.val ρ.property fun v hv => (hqv v).mpr ?_
    obtain ⟨w, hw⟩ := (mem_range_faceInclusion_iff _ ρ (vertex _ v)).mpr (by
      simpa only [vertex_val, Finsupp.support_single _ one_ne_zero,
        Finset.singleton_subset_iff, Finset.mem_coe] using hv)
    rw [← hw, ← hφσ, mem_range_realizationMap_ofMapLE_iff]
    exact ((L.toPreAbstractSimplicialComplex.map fL).isRelLowerSet_faces hσ).2
      ((mem_range_faceInclusion_iff K σ _).mp ⟨_, rfl⟩) (support_nonempty K _)
  obtain ⟨G, hG, hGi, hclose, hout, hlin, hconv, hhyp⟩ := hk hq
    (hJ.coordinateRealizationHomeomorph hJf).injective
    (hJ.isStarMImmersion_comp_coordinateRealizationHomeomorph hJf h) (congrFun hsq) hJU
  refine ⟨J, hJ, hJf, g', hg', hsq', hv', hface', G, hG, hGi, funext fun y => ?_, hclose, hout,
    hlin, hconv, hhyp⟩
  -- No point of `|B|` is sent into `φ⁻¹(U)`: its closed carrier simplex would lie over `L`, but its
  -- vertices are vertices of `B`.
  have hyU : f ((SimplicialMap.ofMapLE fB hB).realizationMap y) ∉
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U := fun hyU => by
    obtain ⟨z, hz⟩ :=
      mem_range_faceInclusion_carrier _ ((SimplicialMap.ofMapLE fB hB).realizationMap y)
    have hc := hLU _ ⟨z, by rwa [hz]⟩
    rw [carrier_val, support_realizationMap, SimplicialMap.coe_ofMapLE] at hc
    obtain ⟨s, -, hs⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hc
    obtain ⟨b, hb⟩ := support_nonempty B y
    have hb' : fB b ∈ s.image fL := hs ▸ Finset.mem_image_of_mem fB hb
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hb'
    exact hLB.ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩ ha
  have hy : hJ.coordinateRealizationHomeomorph hJf
      ((SimplicialMap.ofMapLE g' hg').realizationMap y) =
        (SimplicialMap.ofMapLE fB hB).realizationMap y := congrFun hsq' y
  rw [comp_apply, hout _ (by rwa [hy]), hy, comp_apply]

end Disjoint

end TauCeti
