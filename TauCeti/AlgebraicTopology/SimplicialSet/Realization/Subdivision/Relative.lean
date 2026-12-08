/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Homotopy
public import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Last-vertex precomposition with constant boundary values

The barycentric homeomorphism of a subdivided standard simplex carries the image
of its subdivided boundary exactly onto the points with a zero barycentric weight.
Consequently last-vertex precomposition preserves and detects homotopy relative
to a constant boundary, and every continuous relative homotopy class on the
subdivided simplex has a representative obtained by this precomposition.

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
    rw [← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp, boundary.ι_ι]
    exact hz
  · rintro ⟨y, rfl⟩
    obtain ⟨i, w, rfl⟩ := exists_toTop_map_sd_boundary_ι_eq y
    rw [← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp, boundary.ι_ι]
    simp only [CosimplicialObject.δ]
    rw [sdRealizationHomeomorph_face]
    exact ⟨i, StdSimplex.weights_map_succAbove_self i _⟩

/-- The realized last-vertex map carries the subdivided boundary into the
boundary of the original simplex. -/
theorem mapsTo_lastVertexRealization_boundary (n : ℕ) :
    Set.MapsTo (lastVertexRealization.{u} (n + 1))
      (Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)))
      {w | ∃ i, w.weights i = 0} := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨i, w, rfl⟩ := exists_toTop_map_sd_boundary_ι_eq y
  rw [← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp, boundary.ι_ι]
  simp only [CosimplicialObject.δ]
  rw [lastVertexRealization_naturality]
  exact ⟨i, StdSimplex.weights_map_succAbove_self i _⟩

open ContinuousMap

variable {X : Type v} [TopologicalSpace X]

private def sdBoundaryMapEquiv (n : ℕ) (x : X) :
    {g : C(StdSimplex ℝ (Fin (n + 2)), X) //
      Set.EqOn g (fun _ ↦ x) {w | ∃ i, w.weights i = 0}} ≃
    {F : C(toTop.obj (sd.obj (Δ[n + 1] : SSet.{u})), X) //
      Set.EqOn F (fun _ ↦ x) (Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)))} :=
  Equiv.subtypeEquiv
    (((sdRealizationHomeomorph.{u} (n + 1)).symm.arrowCongr (Homeomorph.refl X)).toEquiv)
    fun g ↦ by
      constructor
      · intro hg z hz
        apply hg
        rwa [← sdRealizationHomeomorph_preimage_boundary] at hz
      · intro hg w hw
        have hz : (sdRealizationHomeomorph.{u} (n + 1)).symm w ∈
            Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)) := by
          rw [← sdRealizationHomeomorph_preimage_boundary]
          simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hw
        simpa only [Homeomorph.arrowCongr, Equiv.coe_fn_mk, id_eq,
          ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
          Homeomorph.symm_symm, Homeomorph.apply_symm_apply, Homeomorph.refl_apply] using hg hz

/-- Last-vertex precomposition gives a bijection on continuous homotopy classes
of maps with a prescribed constant boundary. Its inverse uses the barycentric
homeomorphism. The target is an arbitrary topological space. -/
def lastVertexHomotopyClassEquiv (n : ℕ) (x : X) :
    Quot (fun g h : {g : C(StdSimplex ℝ (Fin (n + 2)), X) //
        Set.EqOn g (fun _ ↦ x) {w | ∃ i, w.weights i = 0}} ↦
      g.val.HomotopicRel h.val {w | ∃ i, w.weights i = 0}) ≃
    Quot (fun F G : {F : C(toTop.obj (sd.obj (Δ[n + 1] : SSet.{u})), X) //
        Set.EqOn F (fun _ ↦ x) (Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)))} ↦
      F.val.HomotopicRel G.val (Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)))) :=
  Quot.congr (sdBoundaryMapEquiv n x) fun g h ↦ by
    have e := homotopicRel_comp_homeomorph_iff (f₀ := g.val) (f₁ := h.val)
      (S := {w | ∃ i, w.weights i = 0}) (sdRealizationHomeomorph.{u} (n + 1))
    rw [sdRealizationHomeomorph_preimage_boundary] at e
    exact e.symm

/-- On representatives the class bijection is precomposition with the realized
last-vertex map, with the same prescribed boundary value. -/
@[simp]
theorem lastVertexHomotopyClassEquiv_mk (n : ℕ) (x : X)
    (g : C(StdSimplex ℝ (Fin (n + 2)), X))
    (hg : Set.EqOn g (fun _ ↦ x) {w | ∃ i, w.weights i = 0}) :
    lastVertexHomotopyClassEquiv.{u} n x (Quot.mk _ ⟨g, hg⟩) =
      Quot.mk _ ⟨g.comp (lastVertexRealization (n + 1)),
        fun _ hz ↦ hg (mapsTo_lastVertexRealization_boundary n hz)⟩ := by
  apply Quot.sound
  exact ⟨g.sdRealizationHomotopyRel (fun _ ↦ x) (fun i w ↦
    hg ⟨i, StdSimplex.weights_map_succAbove_self i w⟩)⟩

/-- The inverse bijection evaluates a subdivided representative through the
inverse barycentric homeomorphism. -/
@[simp]
theorem lastVertexHomotopyClassEquiv_symm_mk (n : ℕ) (x : X)
    (F : C(toTop.obj (sd.obj (Δ[n + 1] : SSet.{u})), X))
    (hF : Set.EqOn F (fun _ ↦ x)
      (Set.range (toTop.map (sd.map ∂Δ[n + 1].ι)))) :
    (lastVertexHomotopyClassEquiv.{u} n x).symm (Quot.mk _ ⟨F, hF⟩) =
      Quot.mk _ ⟨F.comp (sdRealizationHomeomorph (n + 1)).symm.toContinuousMap, by
        intro w hw
        apply hF
        rw [← sdRealizationHomeomorph_preimage_boundary]
        simpa only [Set.mem_preimage, Homeomorph.coe_toContinuousMap,
          Homeomorph.apply_symm_apply] using hw⟩ := (rfl)

end TauCeti.SSet.stdSimplex
