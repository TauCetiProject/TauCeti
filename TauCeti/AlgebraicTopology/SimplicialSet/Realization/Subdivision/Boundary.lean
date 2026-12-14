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
  rfl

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

/-- The barycentric homeomorphism identifies the actual subdivided boundary
image with the boundary in barycentric coordinates. -/
theorem sdRealizationHomeomorph_preimage_boundary (n : ℕ) :
    (sdRealizationHomeomorph.{u} (n + 1)) ⁻¹'
        (Set.ofPred fun w : StdSimplex ℝ (Fin (n + 2)) ↦ ∃ i, w.weights i = 0) =
      Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)) := by
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨w, hw⟩ := (StdSimplex.mem_range_map_succAbove_iff i _).2 hi
    let y := (sdRealizationHomeomorph.{u} n).symm w
    have hz : toTop.map (sd.map (_root_.SSet.stdSimplex.δ i)) y = z := by
      apply (sdRealizationHomeomorph (n + 1)).injective
      simp only [CosimplicialObject.δ]
      rw [sdRealizationHomeomorph_face, Homeomorph.apply_symm_apply, hw]
    refine ⟨toTop.map (sd.map (boundary.ι i)) y, ?_⟩
    rw [toTop_map_sd_boundary_ι_ι]
    exact hz
  · rintro ⟨y, rfl⟩
    obtain ⟨i, w, rfl⟩ := exists_toTop_map_sd_boundary_ι_eq y
    rw [toTop_map_sd_boundary_ι_ι, sdRealizationHomeomorph_face]
    exact ⟨i, StdSimplex.weights_map_succAbove_self i _⟩

end TauCeti.SSet.stdSimplex
