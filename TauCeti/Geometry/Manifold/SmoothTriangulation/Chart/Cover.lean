/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Neighborhood
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.ShrinkingLemma
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Locally finite covers by chart polyhedra

A Hausdorff sigma-compact manifold modelled on a finite-dimensional closed half-space has a
countable cover by the interiors of finite polyhedra in extended charts. Each polyhedron comes
with a bounded open coordinate neighbourhood and a positive thickening radius. The inverse
images of the thickened neighbourhoods form a locally finite family.

The enlargement is essential when building a smooth triangulation by successive chart steps:
rectification can move the old image a little beyond the coordinate neighbourhood. Local
finiteness of the enlarged neighbourhoods ensures that each point has a neighbourhood affected
by only finitely many steps. The conclusions supply the neighbourhood and localization data of
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_disjoint`.

No differentiability is used in choosing the cover. Boundary charts are treated relative to the
range of the model, so their targets need not be open in the ambient vector space.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10, Theorem 10.6 (the locally finite construction of a smooth triangulation).
-/

public section

open Set Function Filter Metric Topology

namespace TauCeti

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ℓ : E →L[ℝ] ℝ} {c : ℝ}

/-- Every neighbourhood of a point in a manifold modelled on a closed half-space contains
a chart polyhedron around that point, together with a bounded open coordinate neighbourhood
whose closure stays in the chart target relative to the model range. A positive thickening of
the coordinate neighbourhood still pulls back into the prescribed open set. -/
theorem exists_chartPolyhedron_thickening_subset (hI : range I = {y | c ≤ ℓ y})
    {O : Set M} {x : M} (hO : O ∈ 𝓝 x) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (U : Set E) (δ : ℝ),
      P.faces.Finite ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      P.space ⊆ U ∩ range I ∧ closure U ∩ range I ⊆ (extChartAt I x).target ∧
      0 < δ ∧ (extChartAt I x).source ∩ extChartAt I x ⁻¹' thickening δ U ⊆ O ∧
      (extChartAt I x).symm '' P.space ∈ 𝓝 x := by
  obtain ⟨V, hVO, hV, hxV⟩ := mem_nhds_iff.mp hO
  set φ := extChartAt I x
  -- Read the prescribed neighbourhood as the trace of an ambient open set on the model range.
  set W := I.symm ⁻¹' ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' V)
  have hW : IsOpen W := ((chartAt H x).isOpen_inter_preimage_symm hV).preimage I.continuous_symm
  have hWt : W ∩ range I = φ.target ∩ φ.symm ⁻¹' V := by
    ext y
    simp only [W, φ, extChartAt_target, extChartAt_coe_symm, mem_inter_iff, mem_preimage,
      comp_apply]
    tauto
  have hxWt : φ x ∈ φ.target ∩ φ.symm ⁻¹' V :=
    ⟨mem_extChartAt_target x, by simpa [φ] using hxV⟩
  have hxW : φ x ∈ W := (hWt.symm ▸ hxWt).1
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hxW)
  obtain ⟨P, hP, hPx, hPr⟩ :=
    Geometry.SimplicialComplex.exists_finite_space_mem_nhdsWithin_subset
      (hI ▸ extChartAt_target_subset_range x (mem_extChartAt_target x))
      (ball_mem_nhds (φ x) (half_pos (half_pos hr)))
  rw [← hI] at hPx hPr
  refine ⟨P, ball (φ x) (r / 2 / 2), r / 2 / 2, hP, isOpen_ball, isBounded_ball,
    hPr, ?_, half_pos (half_pos hr), ?_, ?_⟩
  · intro y hy
    have hyball : y ∈ ball (φ x) r :=
      lt_of_le_of_lt (mem_closedBall.mp (closure_ball_subset_closedBall hy.1)) (by linarith)
    exact ((hWt.subset) ⟨hrW hyball, hy.2⟩).1
  · rintro y ⟨hys, hyU⟩
    have hyball := thickening_ball (φ x) (r / 2 / 2) (r / 2 / 2) hyU
    have hyW := hrW (Metric.ball_subset_ball (by linarith) hyball)
    have hyO := (hWt.subset ⟨hyW, extChartAt_target_subset_range x (φ.map_source hys)⟩).2
    exact hVO (by simpa only [mem_preimage, φ.left_inv hys] using hyO)
  · rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x]
    exact Filter.image_mem_map hPx

/-- A Hausdorff sigma-compact manifold modelled on a finite-dimensional closed half-space admits
a countable cover by the interiors of chart polyhedra with locally finite enlarged coordinate
neighbourhoods. Each bounded open `U i` contains the corresponding polyhedron; its closure lies
in the chart target relative to the model range. The positive radius `δ i` can therefore be used
in a chart step while keeping all enlargements in a locally finite family. -/
theorem exists_locallyFinite_chartPolyhedron_cover_of_range_eq [T2Space M] [SigmaCompactSpace M]
    (hI : range I = {y | c ≤ ℓ y}) :
    ∃ (α : Type u) (a : α → M) (P : α → Geometry.SimplicialComplex ℝ E)
      (U : α → Set E) (δ : α → ℝ), Countable α ∧
      (∀ i, (P i).faces.Finite ∧ IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧
        (P i).space ⊆ U i ∩ range I ∧
        closure (U i) ∩ range I ⊆ (extChartAt I (a i)).target ∧ 0 < δ i) ∧
      (⋃ i, interior ((extChartAt I (a i)).symm '' (P i).space)) = univ ∧
      LocallyFinite fun i =>
        (extChartAt I (a i)).source ∩ extChartAt I (a i) ⁻¹' thickening (δ i) (U i) := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  -- First choose a locally finite open cover with compact closures.
  have hb (x : M) : (𝓝 x).HasBasis
      (fun O : Set M => x ∈ O ∧ IsOpen O ∧ IsCompact (closure O)) id := by
    refine Filter.hasBasis_iff.mpr fun S => ⟨fun hS => ?_, ?_⟩
    · obtain ⟨K, hxK, hKS, hK⟩ := local_compact_nhds hS
      exact ⟨interior K, ⟨mem_interior_iff_mem_nhds.mpr hxK, isOpen_interior,
        hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed)⟩,
        interior_subset.trans hKS⟩
    · rintro ⟨O, ⟨hxO, hO, -⟩, hOS⟩
      exact mem_of_superset (hO.mem_nhds hxO) hOS
  obtain ⟨β, b, O, hO, hOc, hOf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hb
  have : Countable β := Set.countable_univ_iff.mp
    (hOf.countable_univ fun i => ⟨b i, (hO i).1⟩)
  obtain ⟨V, hVc, -, hVO⟩ :=
    exists_iUnion_eq_closure_subset (fun i => (hO i).2.1) hOf.point_finite hOc
  have hVcompact (i : β) : IsCompact (closure (V i)) :=
    (hO i).2.2.of_isClosed_subset isClosed_closure ((hVO i).trans subset_closure)
  -- Cover each compact shrinking by finitely many polyhedra, with all perturbations inside `O i`.
  choose P U δ hP hU hUb hPU hUt hδ hsub hPx using fun (i : β) (x : closure (V i)) =>
    exists_chartPolyhedron_thickening_subset hI ((hO i).2.1.mem_nhds (hVO i x.property))
  choose t ht using fun i => (hVcompact i).elim_nhds_subcover'
    (fun x hx => interior ((extChartAt I x).symm '' (P i ⟨x, hx⟩).space))
    (fun x hx => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hPx i ⟨x, hx⟩)))
  let α := Σ i, (t i : Set (closure (V i)))
  let a (j : α) : M := j.2.val
  let S (j : α) := (extChartAt I (a j)).source ∩
    extChartAt I (a j) ⁻¹' thickening (δ j.1 j.2.val) (U j.1 j.2.val)
  have hSf : LocallyFinite S := hOf.comp_sigma_fst.subset fun j => hsub j.1 j.2.val
  refine ⟨α, a, fun j => P j.1 j.2.val, fun j => U j.1 j.2.val,
    fun j => δ j.1 j.2.val, inferInstance,
    fun j => ⟨hP _ _, hU _ _, hUb _ _, hPU _ _, hUt _ _, hδ _ _⟩, ?_, hSf⟩
  apply iUnion_eq_univ_iff.mpr
  intro x
  obtain ⟨i, hxi⟩ := iUnion_eq_univ_iff.mp hVc x
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht i (subset_closure hxi))
  exact ⟨⟨i, y, hyt⟩, hxy⟩

end TauCeti
