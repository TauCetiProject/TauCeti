/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Realization of subdivided simplex boundaries

The barycentric homeomorphism identifies each realized subdivided facet with the
points with the corresponding zero barycentric weight. It therefore identifies
the image of the entire subdivided boundary with the boundary of the topological simplex.
-/

public section

universe u

open CategoryTheory Convexity
open scoped Simplicial

namespace SSet

/-- Every point of the subdivided simplex boundary lies on a subdivided facet. -/
lemma exists_toTop_map_sd_boundary_ι_eq {n : ℕ}
    (x : toTop.obj (sd.obj (∂Δ[n + 1] : SSet.{u}))) :
    ∃ (j : Fin (n + 2)) (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))),
      toTop.map (sd.map (boundary.ι j)) z = x :=
  exists_map_stdSimplex_boundary_ι_eq (sd ⋙ toTop ⋙ forget TopCat) x

end SSet

namespace TauCeti.SSet.stdSimplex

open _root_.SSet

/-- A subdivided facet followed by the subdivided boundary inclusion realizes
as the corresponding facet of the subdivided simplex. -/
theorem toTop_map_sd_boundary_ι_ι {n : ℕ} (i : Fin (n + 2))
    (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    toTop.map (sd.map ∂Δ[n + 1].ι) (toTop.map (sd.map (boundary.ι i)) z) =
      toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i))) z := by
  rw [← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp, boundary.ι_ι]
  simp only [CosimplicialObject.δ]

/-- The barycentric homeomorphism sends each subdivided facet to the
corresponding locus of zero barycentric weight. -/
theorem sdRealizationHomeomorph_image_facet {n : ℕ} (i : Fin (n + 2)) :
    sdRealizationHomeomorph.{u} (n + 1) ''
        Set.range (toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i)))) =
      {w | w.weights i = 0} := by
  rw [← Set.range_comp]
  have h : (sdRealizationHomeomorph.{u} (n + 1) : _ → _) ∘
      toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i))) =
        (fun w : StdSimplex ℝ (Fin (n + 1)) ↦ w.map i.succAbove) ∘
          sdRealizationHomeomorph.{u} n :=
    funext (sdRealizationHomeomorph_face i)
  rw [h, (sdRealizationHomeomorph n).surjective.range_comp]
  exact Set.ext (StdSimplex.mem_range_map_succAbove_iff i)

/-- The inverse barycentric homeomorphism carries the zero-weight facet
into the corresponding realized subdivided facet. -/
theorem mapsTo_sdRealizationHomeomorph_symm_facet {n : ℕ} (i : Fin (n + 2)) :
    Set.MapsTo (sdRealizationHomeomorph.{u} (n + 1)).symm
      {w | w.weights i = 0}
      (Set.range (toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i))))) := by
  rw [← sdRealizationHomeomorph_image_facet i, ← Homeomorph.preimage_symm]
  exact Set.mapsTo_preimage _ _

/-- The realized subdivided boundary is the union of the realized subdivided facets. -/
theorem range_toTop_map_sd_boundary_ι (n : ℕ) :
    Set.range (toTop.map (sd.{u}.map ∂Δ[n + 1].ι)) =
      ⋃ i, Set.range (toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i)))) := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, w, rfl⟩ := exists_toTop_map_sd_boundary_ι_eq y
    exact ⟨i, w, (toTop_map_sd_boundary_ι_ι i w).symm⟩
  · rintro ⟨i, w, rfl⟩
    exact ⟨toTop.map (sd.map (boundary.ι i)) w, toTop_map_sd_boundary_ι_ι i w⟩

/-- The barycentric homeomorphism identifies the actual subdivided boundary
image with the boundary in barycentric coordinates. -/
theorem sdRealizationHomeomorph_preimage_boundary (n : ℕ) :
    (sdRealizationHomeomorph.{u} (n + 1)) ⁻¹'
        (Set.ofPred fun w : StdSimplex ℝ (Fin (n + 2)) ↦ ∃ i, w.weights i = 0) =
      Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)) := by
  have hImage : sdRealizationHomeomorph.{u} (n + 1) ''
      Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)) =
        {w | ∃ i, w.weights i = 0} := by
    rw [range_toTop_map_sd_boundary_ι, Set.image_iUnion]
    simp_rw [sdRealizationHomeomorph_image_facet]
    ext w
    exact Set.mem_iUnion
  rw [← hImage, Homeomorph.preimage_image]

end TauCeti.SSet.stdSimplex
