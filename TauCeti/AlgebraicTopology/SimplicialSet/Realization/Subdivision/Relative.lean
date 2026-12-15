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

private theorem eqOn_facets_iff {n : ℕ} (b : Fin (n + 2) → X)
    (g : C(StdSimplex ℝ (Fin (n + 2)), X)) :
    (∀ i, Set.EqOn g (fun _ ↦ b i) {w | w.weights i = 0}) ↔
      ∀ i, Set.EqOn (g.comp (sdRealizationHomeomorph.{u} (n + 1)).toContinuousMap) (fun _ ↦ b i)
        (Set.range (toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i))))) := by
  let e := sdRealizationHomeomorph.{u} (n + 1)
  -- Write both maps as precompositions, including the constant map, to apply the image criterion.
  change _ ↔ ∀ i, Set.EqOn (g ∘ e) ((fun _ ↦ b i) ∘ e) _
  simp_rw [Set.eqOn_comp_right_iff, e, sdRealizationHomeomorph_image_facet]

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
  (sdRealizationHomeomorph.{u} (n + 1)).homotopicRelQuotCongr
    (sdRealizationHomeomorph_preimage_boundary n) (eqOn_facets_iff b)

/-- On representatives the class bijection is precomposition with the realized
last-vertex map, preserving the prescribed values on each facet. -/
@[simp]
theorem lastVertexRelativeHomotopyClassEquiv_mk (n : ℕ) (b : Fin (n + 2) → X)
    (g : C(StdSimplex ℝ (Fin (n + 2)), X))
    (hg : ∀ i, Set.EqOn g (fun _ ↦ b i) {w | w.weights i = 0}) :
    lastVertexRelativeHomotopyClassEquiv.{u} n b (Quot.mk _ ⟨g, hg⟩) =
      Quot.mk _ ⟨g.comp (lastVertexRealization (n + 1)),
        fun i ↦ (hg i).comp_right (mapsTo_lastVertexRealization_facet i)⟩ := by
  rw [lastVertexRelativeHomotopyClassEquiv, Homeomorph.homotopicRelQuotCongr_mk]
  apply Quot.sound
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
      Quot.mk _ ⟨F.comp (sdRealizationHomeomorph (n + 1)).symm.toContinuousMap,
        fun i ↦ (hF i).comp_right (mapsTo_sdRealizationHomeomorph_symm_facet i)⟩ := by
  rw [lastVertexRelativeHomotopyClassEquiv, Homeomorph.homotopicRelQuotCongr_symm_mk]

end TauCeti.SSet.stdSimplex
