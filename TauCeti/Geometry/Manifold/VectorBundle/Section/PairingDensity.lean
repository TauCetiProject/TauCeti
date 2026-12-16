/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.DualDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocallyIntegrable
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Pairing locally integrable sections with continuous dual densities

On a `C¹` manifold with corners, a continuous dual-density section paired with a locally
integrable section of a real vector bundle with normed model fibre gives an integrable density
if their pairing has compact support
(`TauCeti.LocallyIntegrableSection.integrableDensity_of_continuous`).
-/

public noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]

variable [MeasurableSpace E] [BorelSpace E] {u : (x : M) → W x} in
/-- Pairing a locally integrable section with a continuous dual-density section gives an
integrable density whenever the pairing has compact support. Only the pairing itself needs
compact support, so either factor may supply it. -/
theorem LocallyIntegrableSection.integrableDensity_of_continuous
    (hu : LocallyIntegrableSection I G u) (φ : (x : M) → W x →L[ℝ] DensityBundle I M x)
    (hφ : Continuous fun x ↦ TotalSpace.mk' (G →L[ℝ] ℝ) x (φ x))
    (hc : IsCompact (_root_.tsupport (α := Density E (Module.finrank ℝ E))
      fun x ↦ φ x (u x))) : IntegrableDensity fun x ↦ φ x (u x) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  choose U K hU hx _ hs hK ht hb hUK using fun α : M ↦
    exists_precompact_extChartAt_neighborhood_of_isOpen (I := I)
      (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).open_baseSet
      (FiberBundle.mem_baseSet_trivializationAt _ _ α)
  refine RoughDensity.integrableDensity_of_open_cover _ hc (Module.finBasis ℝ E) id U hU
    (fun α ↦ by simpa only [id, extChartAt_source] using hs α)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hx x⟩) fun α ↦ ?_
  have hW : K α ⊆ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet := by
    intro y hy
    have h := hb α hy
    rw [mem_preimage, hom_trivializationAt_baseSet] at h
    exact h.1
  have hi := (hu.locallyIntegrableOn α).integrableOn_compact_subset (subset_inter (ht α) hW)
    (hK α)
  have hcoord := (hφ.continuousOn_localRep I α).mono
    (subset_inter (ht α) (hb α))
  refine IntegrableOn.mono_set ?_ (hUK α)
  refine (hi.continuousOn_clm_apply hcoord (hK α)).congr_fun ?_ (hK α).measurableSet
  intro y hy
  simp only [FirstJetBundle.localRep_apply]
  exact (RoughDensity.inChartAt_pairing φ u α (ht α hy) (hW hy)).symm

end TauCeti
