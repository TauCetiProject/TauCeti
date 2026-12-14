/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Homotopy
public import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Last-vertex precomposition with prescribed facet values

Last-vertex precomposition gives a bijection on continuous homotopy classes of
standard-simplex maps relative to the boundary, with a prescribed constant value
on each facet. Prescribing the same value on every facet gives the pointed
comparison. The inverse precomposes with the inverse barycentric homeomorphism.

The comparison uses the barycentre/last-vertex homotopy of J. F. Jardine,
*Simplicial approximation* (2004), with the actual realization images as the
relative loci.
-/

public noncomputable section

universe u v

open CategoryTheory Convexity
open scoped Simplicial

namespace TauCeti.SSet.stdSimplex

open _root_.SSet

open ContinuousMap

variable {X : Type v} [TopologicalSpace X]

private def sdBoundaryMapEquiv (n : ℕ) (b : Fin (n + 2) → X) :
    {g : C(StdSimplex ℝ (Fin (n + 2)), X) // ∀ i,
      Set.EqOn g (fun _ ↦ b i) {w | w.weights i = 0}} ≃
    {F : C(toTop.obj (sd.obj (Δ[n + 1] : SSet.{u})), X) // ∀ i,
      Set.EqOn F (fun _ ↦ b i)
        (Set.range (toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i)))))} :=
  Equiv.subtypeEquiv
    (((sdRealizationHomeomorph.{u} (n + 1)).symm.arrowCongr (Homeomorph.refl X)).toEquiv)
    fun g ↦ by
      let e := sdRealizationHomeomorph.{u} (n + 1)
      -- Expose precomposition by the domain homeomorphism in both functions.
      change _ ↔ ∀ i, Set.EqOn (g ∘ e) ((fun _ ↦ b i) ∘ e) _
      simp_rw [Set.eqOn_comp_right_iff, e, sdRealizationHomeomorph_image_facet]

private theorem sdBoundaryMapEquiv_apply {n : ℕ} {b : Fin (n + 2) → X} (g) :
    (sdBoundaryMapEquiv.{u} n b g).val =
      g.val.comp (sdRealizationHomeomorph (n + 1)).toContinuousMap := rfl

private theorem sdBoundaryMapEquiv_symm_apply {n : ℕ} {b : Fin (n + 2) → X} (F) :
    ((sdBoundaryMapEquiv.{u} n b).symm F).val =
      F.val.comp (sdRealizationHomeomorph (n + 1)).symm.toContinuousMap := rfl

/-- Last-vertex precomposition gives a bijection on continuous homotopy classes
relative to the boundary, for maps with a prescribed constant value on each
facet. Its inverse uses the inverse barycentric homeomorphism. -/
def lastVertexRelativeHomotopyClassEquiv (n : ℕ) (b : Fin (n + 2) → X) :
    Quot (fun g h : {g : C(StdSimplex ℝ (Fin (n + 2)), X) // ∀ i,
        Set.EqOn g (fun _ ↦ b i) {w | w.weights i = 0}} ↦
      g.val.HomotopicRel h.val {w | ∃ i, w.weights i = 0}) ≃
    Quot (fun F G : {F : C(toTop.obj (sd.obj (Δ[n + 1] : SSet.{u})), X) // ∀ i,
        Set.EqOn F (fun _ ↦ b i)
          (Set.range (toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i)))))} ↦
      F.val.HomotopicRel G.val (Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)))) :=
  Quot.congr (sdBoundaryMapEquiv n b) fun g h ↦ by
    have e := homotopicRel_comp_homeomorph_iff (f₀ := g.val) (f₁ := h.val)
      (S := {w | ∃ i, w.weights i = 0}) (sdRealizationHomeomorph.{u} (n + 1))
    rw [sdRealizationHomeomorph_preimage_boundary] at e
    simpa only [sdBoundaryMapEquiv_apply] using e.symm

/-- On representatives the class bijection is precomposition with the realized
last-vertex map, preserving the prescribed values on each facet. -/
@[simp]
theorem lastVertexRelativeHomotopyClassEquiv_mk (n : ℕ) (b : Fin (n + 2) → X)
    (g : C(StdSimplex ℝ (Fin (n + 2)), X))
    (hg : ∀ i, Set.EqOn g (fun _ ↦ b i) {w | w.weights i = 0}) :
    lastVertexRelativeHomotopyClassEquiv.{u} n b (Quot.mk _ ⟨g, hg⟩) =
      Quot.mk _ ⟨g.comp (lastVertexRealization (n + 1)), by
        rintro i _ ⟨z, rfl⟩
        rw [ContinuousMap.comp_apply, lastVertexRealization_naturality]
        exact hg i (StdSimplex.weights_map_succAbove_self i _)⟩ := by
  rw [lastVertexRelativeHomotopyClassEquiv, Quot.congr_mk]
  apply Quot.sound
  rw [sdBoundaryMapEquiv_apply]
  exact ⟨g.sdRealizationHomotopyRel b (fun i w ↦
    hg i (StdSimplex.weights_map_succAbove_self i w))⟩

/-- The inverse bijection precomposes a subdivided representative with the
inverse barycentric homeomorphism. -/
@[simp]
theorem lastVertexRelativeHomotopyClassEquiv_symm_mk (n : ℕ) (b : Fin (n + 2) → X)
    (F : C(toTop.obj (sd.obj (Δ[n + 1] : SSet.{u})), X))
    (hF : ∀ i, Set.EqOn F (fun _ ↦ b i)
      (Set.range (toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i)))))) :
    (lastVertexRelativeHomotopyClassEquiv.{u} n b).symm (Quot.mk _ ⟨F, hF⟩) =
      Quot.mk _ ⟨F.comp (sdRealizationHomeomorph (n + 1)).symm.toContinuousMap, by
        intro i
        have h := congrArg (Set.preimage (sdRealizationHomeomorph.{u} (n + 1)))
          (sdRealizationHomeomorph_image_facet i).symm
        rw [Homeomorph.preimage_image, ← Homeomorph.image_symm] at h
        refine (hF i).comp_right ?_
        rw [← h]
        exact Set.mapsTo_image _ _⟩ := by
  rw [lastVertexRelativeHomotopyClassEquiv, Equiv.symm_apply_eq, Quot.congr_mk]
  apply congrArg (Quot.mk _)
  rw [← Equiv.symm_apply_eq]
  exact Subtype.ext (sdBoundaryMapEquiv_symm_apply ⟨F, hF⟩)

end TauCeti.SSet.stdSimplex
