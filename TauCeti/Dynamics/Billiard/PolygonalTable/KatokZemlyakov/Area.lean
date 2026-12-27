/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Surface
public import TauCeti.Geometry.Manifold.Translation.Area
import TauCeti.Dynamics.Billiard.PolygonalTable.Frontier

/-!
# The area of the Katok–Zemlyakov surface

Let `P` be a polygonal table with finite reflection group `G`. The Katok–Zemlyakov surface `S_P` is
glued from `|G|` copies of `P`, and each copy carries the flat area to the area of the plane. The
points over the sides have area zero, so the area of `S_P` is `|G|` times the area of `P`.

## Main results

* `TauCeti.PolygonalTable.area_translationSurface_image_point`: the flat area of a part of a copy of
  the table is its area in the plane.
* `TauCeti.PolygonalTable.area_translationSurface_univ`: the area of the surface is `|G|` times the
  area of the table.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set Topology MeasureTheory

namespace TauCeti.PolygonalTable

/-- Adding a null set does not change the measure. -/
private theorem measure_union_of_null {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : Set X}
    (hB : μ B = 0) : μ (A ∪ B) = μ A :=
  le_antisymm ((measure_union_le A B).trans (by rw [hB, add_zero])) (measure_mono subset_union_left)

/-- The area of a set in the plane does not change under the reflection group. -/
private theorem volume_image_reflectionGroup {T : PolygonalTable} (g : T.reflectionGroup)
    (A : Set ℂ) : volume ((g : ℂ ≃ₗᵢ[ℝ] ℂ) '' A) = volume A := by
  rw [show (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' A = (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm ⁻¹' A from
    (g : ℂ ≃ₗᵢ[ℝ] ℂ).toEquiv.image_eq_preimage_symm A]
  exact (LinearIsometryEquiv.measurePreserving _).measure_preimage_emb
    (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm.toHomeomorph.measurableEmbedding A

variable {T : PolygonalTable} [Finite T.reflectionGroup] [MeasurableSpace T.KatokZemlyakovSurface]
  [BorelSpace T.KatokZemlyakovSurface]

/-- The flat area of a subset of the domain of a regular chart is the area of its image. -/
theorem area_translationSurface_of_subset_source
    {e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ} (he : e ∈ T.regularCharts)
    {A : Set T.KatokZemlyakovSurface} (hA : A ⊆ e.source) :
    T.translationSurface.area A = volume (e '' A) := by
  obtain ⟨e', he', hsource, heq⟩ := exists_mem_maximalAtlas_translationSurface he
  rw [T.translationSurface.area_apply_of_subset he' (hsource ▸ hA), (heq.mono hA).image_eq]

variable (T) in
/-- **The points over the frontier of the table have area zero.** -/
theorem area_translationSurface_setOf_mem_frontier :
    T.translationSurface.area
      {p | (T.mirrorStructure.proj p : ℂ) ∈ frontier T.carrier} = 0 := by
  have := T.translationSurface.secondCountableTopology
  have hv : T.translationSurface.area T.vertexPoints = 0 := by
    rw [← conePoints_translationSurface, TranslationSurface.area_conePoints]
  suffices h : T.translationSurface.area
      ({p | (T.mirrorStructure.proj p : ℂ) ∈ frontier T.carrier} \ T.vertexPoints) = 0 by
    refine measure_mono_null (fun p hp => ?_) (measure_union_null hv h)
    by_cases hpv : p ∈ T.vertexPoints
    · exact .inl hpv
    · exact .inr ⟨hp, hpv⟩
  -- Near such a point, the chart at the side maps the set into the image of the frontier.
  refine measure_null_of_locally_null _ fun q hq => ?_
  induction q using MirrorStructure.Unfolding.induction_on with
  | point g x =>
    obtain ⟨hf, hqv⟩ := hq
    rw [mem_ofPred_eq, MirrorStructure.proj_point] at hf
    rw [point_mem_vertexPoints] at hqv
    obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hf hqv
    obtain ⟨r, hr, hW⟩ := exists_isSideNhd_ball hs
    have hmem : T.mirrorStructure.point g x ∈ (sideChart g hW).source :=
      (point_mem_source_sideChart hW).2 (.inl ⟨rfl, Metric.mem_ball_self hr⟩)
    refine ⟨_, inter_mem_nhdsWithin _ ((sideChart g hW).open_source.mem_nhds hmem), ?_⟩
    rw [area_translationSurface_of_subset_source (sideChart_mem_regularCharts g hW)
      inter_subset_right]
    refine measure_mono_null (t := (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' frontier T.carrier) ?_ ?_
    · rintro _ ⟨p, ⟨⟨hpf, -⟩, hp⟩, rfl⟩
      induction p using MirrorStructure.Unfolding.induction_on with
      | point k y =>
        rw [mem_ofPred_eq, MirrorStructure.proj_point] at hpf
        have hi : (y : ℂ) ∉ interior T.carrier := fun hi =>
          Set.disjoint_left.1 disjoint_interior_frontier hi hpf
        refine ⟨y, hpf, ?_⟩
        obtain ⟨rfl, -⟩ | ⟨rfl, h⟩ := (point_mem_source_sideChart hW).1 hp
        · rw [sideChart_point]
        · have hys := (hW.mem_interior_or_mem_sideInterior_of_reflection h
            y.property).resolve_left hi
          rw [(point_eq_point_iff_of_mem_sideInterior hys (h := g)).2
            ⟨rfl, .inr (by rw [mul_assoc, ← pow_two, reflection_mirrorStructure_sq, mul_one])⟩,
            sideChart_point]
    · rw [volume_image_reflectionGroup]
      exact T.volume_frontier_carrier

/-- **On each copy of the table the flat area is the area of the plane.** -/
theorem area_translationSurface_image_point (g : T.reflectionGroup) (A : Set T.carrier) :
    T.translationSurface.area (T.mirrorStructure.point g '' A) = volume (Subtype.val '' A) := by
  set I : Set T.carrier := {x | (x : ℂ) ∈ interior T.carrier}
  -- Both sides do not change if `A` is replaced by its points in the interior of the table.
  have hfr {x : T.carrier} (hx : x ∉ I) : (x : ℂ) ∈ frontier T.carrier := by
    rw [T.isClosed_carrier.frontier_eq]
    exact ⟨x.property, hx⟩
  have h₁ : T.translationSurface.area (T.mirrorStructure.point g '' (A \ I)) = 0 := by
    refine measure_mono_null ?_ T.area_translationSurface_setOf_mem_frontier
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, MirrorStructure.proj_point]
    exact hfr hx.2
  have h₂ : volume (Subtype.val '' (A \ I) : Set ℂ) = 0 := by
    refine measure_mono_null ?_ T.volume_frontier_carrier
    rintro _ ⟨x, hx, rfl⟩
    exact hfr hx.2
  rw [← inter_union_sdiff A I, image_union, image_union, measure_union_of_null h₁,
    measure_union_of_null h₂]
  have hsub : T.mirrorStructure.point g '' (A ∩ I) ⊆ (interiorChart g).source := by
    rintro _ ⟨x, hx, rfl⟩
    exact point_mem_source_interiorChart.2 ⟨rfl, hx.2⟩
  rw [area_translationSurface_of_subset_source (interiorChart_mem_regularCharts g) hsub,
    image_image]
  simp only [interiorChart_point]
  rw [← image_image (fun z => (g : ℂ ≃ₗᵢ[ℝ] ℂ) z) Subtype.val, volume_image_reflectionGroup]

variable (T) in
/-- **The area of the Katok–Zemlyakov surface** of a table with finite reflection group `G` is `|G|`
times the area of the table. -/
theorem area_translationSurface_univ :
    T.translationSurface.area univ = Nat.card T.reflectionGroup * volume T.carrier := by
  have := Fintype.ofFinite T.reflectionGroup
  set F := {p : T.KatokZemlyakovSurface | (T.mirrorStructure.proj p : ℂ) ∈ frontier T.carrier}
  -- Up to a null set, the surface is the disjoint union of the copies of the interior.
  have hcover : (univ : Set T.KatokZemlyakovSurface) =
      (⋃ g : T.reflectionGroup, (interiorChart g).source) ∪ F := by
    refine (eq_univ_of_forall fun p => ?_).symm
    induction p using MirrorStructure.Unfolding.induction_on with
    | point g x =>
      by_cases hx : (x : ℂ) ∈ interior T.carrier
      · exact .inl (mem_iUnion.2 ⟨g, point_mem_source_interiorChart.2 ⟨rfl, hx⟩⟩)
      · refine .inr ?_
        rw [mem_ofPred_eq, MirrorStructure.proj_point, T.isClosed_carrier.frontier_eq]
        exact ⟨x.property, hx⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun g : T.reflectionGroup => (interiorChart g).source) := by
    refine fun g k hgk => Set.disjoint_left.2 fun p hp hp' => hgk ?_
    induction p using MirrorStructure.Unfolding.induction_on with
    | point l x =>
      exact (point_mem_source_interiorChart.1 hp).1.symm.trans
        (point_mem_source_interiorChart.1 hp').1
  have hcopy (g : T.reflectionGroup) :
      T.translationSurface.area (interiorChart g).source = volume T.carrier := by
    rw [source_interiorChart, area_translationSurface_image_point,
      show (Subtype.val '' {x : T.carrier | (x : ℂ) ∈ interior T.carrier} : Set ℂ) =
        interior T.carrier from ?_]
    · refine le_antisymm (measure_mono interior_subset) ?_
      calc volume T.carrier ≤ volume (interior T.carrier ∪ frontier T.carrier) :=
            measure_mono (by rw [← closure_eq_interior_union_frontier]; exact subset_closure)
        _ = volume (interior T.carrier) := measure_union_of_null T.volume_frontier_carrier
    · ext z
      exact ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ hx, fun hz => ⟨⟨z, interior_subset hz⟩, hz, rfl⟩⟩
  rw [hcover, measure_union_of_null T.area_translationSurface_setOf_mem_frontier,
    measure_iUnion hdisj fun g => (interiorChart g).open_source.measurableSet]
  simp only [hcopy, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]

end TauCeti.PolygonalTable
