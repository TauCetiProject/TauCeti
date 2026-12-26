/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Step
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.ExtChartAt.Perturbation

/-!
# Enlarging an embedded complex in a boundary chart

Let `f : |K| → M` be an injective star immersion of a finite complex into a manifold modelled on
a closed half-space. Suppose that `f` meets the boundary in whole closed carrier simplices near
the perturbation region. Then one chart step enlarges the embedded complex over a finite
polyhedron `P` in the chart target, while keeping a prescribed compact subset of the interior of
its image covered.

The rectification keeps the boundary because the chart reads it as a hyperplane. The half-space
covering theorem then keeps the compact set covered, and the extension glues in the polyhedron.
The region gained is the interior in `M` of the inverse chart image of `P`, which can contain
boundary points even though the Euclidean interior of `P` does not.

The theorem assumes the input complex is fine enough over the chart and meets the boundary in
whole carrier simplices. It does not assert that the enlarged complex again satisfies the latter
condition; that is an additional requirement for iterating the construction.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together triangulations, Theorems 10.5–10.6).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter AbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold ContDiff

namespace TauCeti

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {K : AbstractSimplicialComplex ι} {f : Realization K → M} {x₀ : M}

/-- **One half-space chart step keeps the covered region.** Let `f` be an injective `Cⁿ` star
immersion of a complex with finitely many vertices into a Hausdorff manifold modelled on a closed
half-space. Let `P` be a finite polyhedron in the chart target, and `U` a bounded
open neighbourhood of it whose closure, within the model range, lies in the chart target. If
every closed simplex meeting the inverse chart image of `U` is mapped into the chart source,
and `f` sends the closed carrier simplex of each point mapped into the boundary over `U` to the
boundary, then one can enlarge the embedded complex to cover the interior of the inverse chart
image of `P` while keeping any prescribed compact subset `C` of the interior of the old image
covered. -/
theorem IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq
    [Finite ι] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I n M]
    (h : IsStarMImmersion I n f) (hn : 1 ≤ n) (hf : Injective f)
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y})
    {C : Set M} (hC : IsCompact C) (hCf : C ⊆ interior (range f))
    {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    {U : Set E} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPU : P.space ⊆ U ∩ range I)
    (hUt : closure U ∩ range I ⊆ (extChartAt I x₀).target)
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    (hfbd : ∀ x x' : Realization K,
      f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U →
      f x ∈ I.boundary M → x'.val.support ⊆ x.val.support → f x' ∈ I.boundary M) :
    ∃ (V : Set M) (K' : AbstractSimplicialComplex V) (F : Realization K' → M),
      Finite V ∧ IsStarMImmersion I (min n ∞) F ∧ Injective F ∧
        C ∪ interior ((extChartAt I x₀).symm '' P.space) ⊆ interior (range F) := by
  set φ := extChartAt I x₀
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have : CompactSpace (Realization K) := K.compactSpace_realization_of_finite_faces (Set.toFinite _)
  -- Only the part of the perturbation support within the model range matters.
  obtain ⟨ε, hε, hcover⟩ := exists_pos_forall_subset_interior_range_of_range_eq hI x₀
    (h.continuous.isClosedEmbedding hf).isInducing hC hCf
    (hUb.isCompact_closure.inter_right I.isClosed_range) hUt
  obtain ⟨k, ⟨G, hG, -, hclose, hout, hconv, V, K', F, hV, hF, hFi, hFr⟩, hk⟩ :=
    ((h.eventually_exists_isStarMImmersion_range_eq_union hn hf hP hU hPU
      ((inter_subset_inter_left _ subset_closure).trans hUt) hfine hε).and
        (eventually_ne_atTop 0)).exists
  -- Rectification keeps the boundary; for a proper half-space it reads as `ℓ = c`.
  have hbd : ∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ I.boundary M →
      G x ∈ I.boundary M := by
    by_cases hℓ : ℓ = 0
    · obtain ⟨y, hy⟩ := I.nonempty_interior
      have hc : c ≤ 0 := by simpa [hI, hℓ] using (interior_subset hy : y ∈ range I)
      have : I.Boundaryless := ⟨by rw [hI, hℓ]; simp [hc]⟩
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
    · exact hconv (I.boundary M) {y | ℓ y = c}
        (convex_hyperplane ℓ.toLinearMap.isLinear c)
        (fun y hy => I.mem_boundary_iff_extChartAt_eq_of_range_eq hℓ hI hy) hfbd
  set e := edgewiseSubdivisionRealizationHomeomorph K hk
  have he (x) : edgewiseSubdivisionRealizationMap K k (e.symm x) = x := by
    rw [← edgewiseSubdivisionRealizationHomeomorph_apply hk, Homeomorph.apply_symm_apply]
  have hCG := hcover (G ∘ e.symm) (hG.continuous.comp e.symm.continuous)
    (fun x hx => by simpa only [comp_apply, he] using hclose (e.symm x) (by rwa [he]))
    (fun x hx => by
      simpa only [comp_apply, he] using hout (e.symm x) fun hx' => hx (by
        rw [he] at hx'
        exact ⟨hx'.1, subset_closure hx'.2,
          extChartAt_target_subset_range x₀ (φ.map_source hx'.1)⟩))
    (fun x hx => hbd (e.symm x) (by rwa [he]))
  rw [e.symm.surjective.range_comp] at hCG
  refine ⟨V, K', F, hV, hF, hFi, union_subset
    (hCG.trans (interior_mono (hFr ▸ subset_union_left))) ?_⟩
  exact interior_mono (hFr ▸ subset_union_right)

end TauCeti
