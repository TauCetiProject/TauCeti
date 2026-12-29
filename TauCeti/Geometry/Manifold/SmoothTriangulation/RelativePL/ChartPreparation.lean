/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Approximation
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Match
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL.Refinement
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Immersion

/-!
# Preparation by edgewise subdivision
-/

section

public section

open Set Filter Function AbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti.AbstractSimplicialComplex

variable {ι κ M : Type*} [LinearOrder ι] [LinearOrder κ] [TopologicalSpace M]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}

/-- At a common positive depth, every refined face of either parametrization meeting
the closed chart neighbourhood lies entirely in the open chart. -/
theorem eventually_edgewise_subdivision_pair_lies_in_open_of_meets_closed
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : Realization K → M} {g : Realization L → M}
    (hf : Continuous f) (hg : Continuous g)
    {V U : Set M} (hV : IsClosed V) (hU : IsOpen U) (hVU : V ⊆ U) :
    ∀ᶠ k in atTop, k ≠ 0 ∧
      (∀ ρ : Face (K.edgewiseSubdivision k),
        (∃ z, f (edgewiseSubdivisionRealizationMap K k (faceInclusion _ ρ z)) ∈ V) →
        range (f ∘ edgewiseSubdivisionRealizationMap K k ∘ faceInclusion _ ρ) ⊆ U) ∧
      (∀ ρ : Face (L.edgewiseSubdivision k),
        (∃ z, g (edgewiseSubdivisionRealizationMap L k (faceInclusion _ ρ z)) ∈ V) →
        range (g ∘ edgewiseSubdivisionRealizationMap L k ∘ faceInclusion _ ρ) ⊆ U) := by
  filter_upwards [eventually_ne_atTop (0 : ℕ),
    eventually_forall_range_subset_edgewiseSubdivision_of_mem hK (hV.preimage hf)
      (hU.preimage hf) (preimage_mono hVU),
    eventually_forall_range_subset_edgewiseSubdivision_of_mem hL (hV.preimage hg)
      (hU.preimage hg) (preimage_mono hVU)] with k hk hfk hgk
  refine ⟨hk, ?_, ?_⟩
  · rintro ρ ⟨z, hz⟩ _ ⟨w, rfl⟩
    exact hfk ρ z hz (mem_range_self w)
  · rintro ρ ⟨z, hz⟩ _ ⟨w, rfl⟩
    exact hgk ρ z hz (mem_range_self w)

end TauCeti.AbstractSimplicialComplex

end

end

section

public section

open Set Filter Function AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold

namespace TauCeti

variable {α ι κ E H M : Type*} [LinearOrder α] [LinearOrder ι] [LinearOrder κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {B : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}

open TauCeti.AbstractSimplicialComplex
  (eventually_edgewise_subdivision_pair_lies_in_open_of_meets_closed)

/-- The preparatory edgewise refinement makes both parametrizations fine relative to one
compact chart region and preserves the pointwise matching on the refined shared domain. -/
theorem eventually_chart_fine_and_matched (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : Realization K → M} {g : Realization L → M} (hf : Continuous f) (hg : Continuous g)
    {i : α ↪o ι} {j : α ↪o κ}
    (hi : B.toPreAbstractSimplicialComplex.map i ≤ K.toPreAbstractSimplicialComplex)
    (hj : B.toPreAbstractSimplicialComplex.map j ≤ L.toPreAbstractSimplicialComplex)
    (hmatch : ∀ x, f ((SimplicialMap.ofMapLE i hi).realizationMap x) =
      g ((SimplicialMap.ofMapLE j hj).realizationMap x))
    (x₀ : M) {U : Set E} (hUc : IsCompact U) (hUt : U ⊆ (extChartAt I x₀).target) :
    ∀ᶠ k in atTop, let φ := extChartAt I x₀
      let F := f ∘ edgewiseSubdivisionRealizationMap K k
      let G := g ∘ edgewiseSubdivisionRealizationMap L k
      k ≠ 0 ∧
        (∀ ρ : Face (K.edgewiseSubdivision k),
          (∃ z, F (faceInclusion _ ρ z) ∈ φ.source ∩ φ ⁻¹' U) →
          range (F ∘ faceInclusion _ ρ) ⊆ φ.source) ∧
        (∀ ρ : Face (L.edgewiseSubdivision k),
          (∃ z, G (faceInclusion _ ρ z) ∈ φ.source ∩ φ ⁻¹' U) →
          range (G ∘ faceInclusion _ ρ) ⊆ φ.source) ∧
        ∀ z : Realization (B.edgewiseSubdivision k),
          F ((SimplicialMap.ofMapLE (EdgewiseVertex.map (k := k) (e := i) hi)
            (map_edgewiseSubdivision_le (k := k) (e := i) hi)).realizationMap z) =
          G ((SimplicialMap.ofMapLE (EdgewiseVertex.map (k := k) (e := j) hj)
            (map_edgewiseSubdivision_le (k := k) (e := j) hj)).realizationMap z) := by
  let φ := extChartAt I x₀
  have hpre : φ.source ∩ φ ⁻¹' U = φ.symm '' U := by
    ext x
    constructor
    · intro hx
      exact ⟨φ x, hx.2, φ.left_inv hx.1⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ.map_target (hUt hz), by simpa only [mem_preimage, φ.right_inv (hUt hz)] using hz⟩
  have hclosed : IsClosed (φ.source ∩ φ ⁻¹' U) := by
    rw [hpre]
    exact (hUc.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hUt)).isClosed
  filter_upwards [eventually_edgewise_subdivision_pair_lies_in_open_of_meets_closed
      hK hL hf hg hclosed (isOpen_extChartAt_source x₀) inter_subset_left] with k ⟨hk, hF, hG⟩
  refine ⟨hk, hF, hG, fun z => ?_⟩
  simpa only [comp_apply, edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE] using
    hmatch (edgewiseSubdivisionRealizationMap B k z)

end TauCeti

end

end

section

public section

open Set Filter Function AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold

namespace TauCeti

variable {α ι κ E H M : Type*} [LinearOrder α] [LinearOrder ι] [LinearOrder κ]
  [Finite ι] [Finite κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {B : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}

/-- Refining both triangulations around a compact subset of a chart preserves the image of
the matched subcomplex. The canonical reparametrizations are bi-PL, and the new maps are
still star immersions that agree on the subdivided matching. -/
theorem exists_prepared_matched_edgewise_subdivision {n : WithTop ℕ∞}
    {f : Realization K ≃ₜ M} {g : Realization L ≃ₜ M}
    (hf : IsStarMImmersion I n f) (hg : IsStarMImmersion I n g)
    {i : α ↪o ι} {j : α ↪o κ}
    (hi : B.toPreAbstractSimplicialComplex.map i ≤ K.toPreAbstractSimplicialComplex)
    (hj : B.toPreAbstractSimplicialComplex.map j ≤ L.toPreAbstractSimplicialComplex)
    (hmatch : ∀ z, f ((SimplicialMap.ofMapLE i hi).realizationMap z) =
      g ((SimplicialMap.ofMapLE j hj).realizationMap z))
    (x₀ : M) {U : Set E} (hUc : IsCompact U) (hUt : U ⊆ (extChartAt I x₀).target) :
    ∃ (k : ℕ) (hk : k ≠ 0),
      let φ := extChartAt I x₀
      let q := edgewiseSubdivisionRealizationHomeomorph K hk
      let q' := edgewiseSubdivisionRealizationHomeomorph L hk
      let F := q.trans f
      let G := q'.trans g
      let i' := SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hi)
      let j' := SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hj)
      IsStarMImmersion I n F ∧ IsStarMImmersion I n G ∧
      TauCeti.AbstractSimplicialComplex.IsPLHomeomorph q ∧
      TauCeti.AbstractSimplicialComplex.IsPLHomeomorph q' ∧
      range (q ∘ i'.realizationMap) = range (SimplicialMap.ofMapLE i hi).realizationMap ∧
      (∀ ρ : Face (K.edgewiseSubdivision k),
        (∃ z, F (faceInclusion _ ρ z) ∈ φ.source ∩ φ ⁻¹' U) →
        range (F ∘ faceInclusion _ ρ) ⊆ φ.source) ∧
      (∀ ρ : Face (L.edgewiseSubdivision k),
        (∃ z, G (faceInclusion _ ρ z) ∈ φ.source ∩ φ ⁻¹' U) →
        range (G ∘ faceInclusion _ ρ) ⊆ φ.source) ∧
      ∀ z : Realization (B.edgewiseSubdivision k), F (i'.realizationMap z) =
        G (j'.realizationMap z) := by
  obtain ⟨k, hk, hF, hG, hm⟩ := (eventually_chart_fine_and_matched (toFinite K.faces)
    (toFinite L.faces) f.continuous g.continuous hi hj hmatch x₀ hUc hUt).exists
  have hql : ⇑(edgewiseSubdivisionRealizationHomeomorph K hk) =
    edgewiseSubdivisionRealizationMap K k :=
    funext (edgewiseSubdivisionRealizationHomeomorph_apply hk)
  have hfl : ⇑((edgewiseSubdivisionRealizationHomeomorph K hk).trans f) =
      f ∘ edgewiseSubdivisionRealizationMap K k := by
    funext z
    simp only [Homeomorph.trans_apply, edgewiseSubdivisionRealizationHomeomorph_apply, comp_apply]
  have hgl : ⇑((edgewiseSubdivisionRealizationHomeomorph L hk).trans g) =
      g ∘ edgewiseSubdivisionRealizationMap L k := by
    funext z
    simp only [Homeomorph.trans_apply, edgewiseSubdivisionRealizationHomeomorph_apply, comp_apply]
  refine ⟨k, hk, ?_, ?_,
    AbstractSimplicialComplex.isPLHomeomorph_edgewiseSubdivisionRealizationHomeomorph hk,
    AbstractSimplicialComplex.isPLHomeomorph_edgewiseSubdivisionRealizationHomeomorph hk,
      ?_, ?_, ?_, ?_⟩
  · simpa only [hfl] using hf.comp_edgewiseSubdivisionRealizationMap k
  · simpa only [hgl] using hg.comp_edgewiseSubdivisionRealizationMap k
  · simpa only [hql, id_comp] using
      range_comp_edgewiseSubdivisionRealizationMap_ofMapLE hi hk
        (id : Realization K → Realization K)
  · simpa only [hfl] using hF
  · simpa only [hgl] using hG
  · simpa only [hfl, hgl] using hm

end TauCeti

end

end
