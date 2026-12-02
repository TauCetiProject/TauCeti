/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.PartialHomeomorph.Defs
public import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Local `Lᵖ` classes under partial homeomorphisms and positive densities

This file transports local `Lᵖ` classes along changes of the measure: restriction to the set
itself (`TauCeti.memLpLoc_restrict_iff`), reweighting, and image measures. The last two are the
steps that read a local `Lᵖ` class of a manifold in a chart.

A partial homeomorphism `e` carries the local `Lᵖ` class of its source for `μ` to the local `Lᵖ`
class of its target for the image measure `(μ.restrict e.source).map e`
(`PartialHomeomorph.memLpLoc_source_iff`): compact subsets of the source and of the target
correspond under `e`, and on each of them `Lᵖ` membership transfers along `e`. A density that is
continuous and positive on the set is bounded above and below by positive constants on each of
its compact subsets, so reweighting the measure by it does not change the local `Lᵖ` class
(`TauCeti.memLpLoc_withDensity_iff`).

Neither the partial homeomorphism nor the density needs to be bounded, and the target need not be
open: compact subsets of the target may reach its boundary, as for charts of manifolds with
boundary.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {p : ℝ≥0∞} {U : Set X} {f : X → F}

/-- Restricting the measure to `U` does not change the local `Lᵖ` class of `U`. -/
@[simp]
theorem memLpLoc_restrict_iff : MemLpLoc p U f (μ.restrict U) ↔ MemLpLoc p U f μ := by
  simp only [memLpLoc_iff]
  exact forall₂_congr fun _ hKU ↦ by rw [Measure.restrict_restrict_of_subset hKU]

/-- **Positive continuous densities.** Reweighting `μ` by a density that is continuous and
positive on `U` does not change the local `Lᵖ` class of `U`. No bound on the density, or on its
inverse, is needed on the whole of `U`. -/
theorem memLpLoc_withDensity_iff [OpensMeasurableSpace X] [T2Space X] {w : X → ℝ}
    (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) :
    MemLpLoc p U f (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) ↔ MemLpLoc p U f μ := by
  simp only [memLpLoc_iff]
  refine forall₂_congr fun K hKU ↦ forall_congr' fun hK ↦ ?_
  rw [restrict_withDensity hK.measurableSet]
  -- On the compact set `K` the density lies between `c⁻¹` and `C` for positive constants.
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.mono hKU)
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn
    ((hw.mono hKU).inv₀ fun x hx ↦ (hpos x (hKU hx)).ne')
  constructor
  · refine MemLp.of_measure_le_smul (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top ?_
    calc μ.restrict K = (μ.restrict K).withDensity 1 := withDensity_one.symm
      _ ≤ (μ.restrict K).withDensity (ENNReal.ofReal c • fun x ↦ ENNReal.ofReal (w x)) := by
        refine withDensity_mono (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
        have hwx := hpos x (hKU hx)
        have hcx : (w x)⁻¹ ≤ c := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hc x hx)
        have h1 : 1 ≤ c * w x := by rwa [inv_le_iff_one_le_mul₀' hwx, mul_comm] at hcx
        simpa [← ENNReal.ofReal_mul ((inv_nonneg.2 hwx.le).trans hcx)] using
          ENNReal.ofReal_le_ofReal h1
      _ = _ := withDensity_smul' _ _ ENNReal.ofReal_ne_top
  · refine MemLp.of_measure_le_smul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
    rw [← withDensity_const]
    exact withDensity_mono (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC x hx)))

end TauCeti

namespace PartialHomeomorph

open TauCeti

variable {X Y F : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [NormedAddCommGroup F]
  {μ : Measure X} {p : ℝ≥0∞} {f : X → F}

/-- On a compact subset `K` of the source of a partial homeomorphism `e`, `f` is `Lᵖ` exactly when
`f ∘ e.symm` is `Lᵖ` for the image of `μ` restricted to `K`. -/
theorem memLp_restrict_iff_map (e : PartialHomeomorph X Y) {K : Set X} (hK : IsCompact K)
    (hKs : K ⊆ e.source) :
    MemLp f p (μ.restrict K) ↔ MemLp (f ∘ e.symm) p ((μ.restrict K).map e) := by
  have hKm := hK.measurableSet
  have he : AEMeasurable e (μ.restrict K) := (e.continuousOn.mono hKs).aemeasurable hKm
  have hL : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  -- The image measure lives on the compact set `e '' K`, where `e.symm` is continuous.
  have hconc : ∀ᵐ y ∂(μ.restrict K).map e, y ∈ e '' K :=
    (ae_map_iff he hL.measurableSet).2 <|
      ae_restrict_of_forall_mem hKm fun x hx ↦ mem_image_of_mem e hx
  have hsymm : AEMeasurable e.symm ((μ.restrict K).map e) := by
    have := (e.continuousOn_symm.mono (e.image_source_eq_target ▸ image_mono hKs)).aemeasurable
      hL.measurableSet (μ := (μ.restrict K).map e)
    rwa [Measure.restrict_eq_self_of_ae_mem hconc] at this
  have hleft : e.symm ∘ e =ᵐ[μ.restrict K] id :=
    ae_restrict_of_forall_mem hKm fun x hx ↦ e.left_inv (hKs hx)
  have hback : ((μ.restrict K).map e).map e.symm = μ.restrict K := by
    rw [AEMeasurable.map_map_of_aemeasurable hsymm he, Measure.map_congr hleft, Measure.map_id]
  constructor
  · intro h
    rw [← hback] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable hsymm).1 h
  · intro h
    refine ((memLp_map_measure_iff h.aestronglyMeasurable he).1 h).ae_eq ?_
    filter_upwards [hleft] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [hx, id]

/-- **Transport by a partial homeomorphism.** A partial homeomorphism `e` with measurable source
carries the local `Lᵖ` class of its source for `μ` to the local `Lᵖ` class of its target for the
image measure `(μ.restrict e.source).map e`. -/
theorem memLpLoc_source_iff (e : PartialHomeomorph X Y) (hs : MeasurableSet e.source) :
    MemLpLoc p e.source f μ ↔
      MemLpLoc p e.target (f ∘ e.symm) ((μ.restrict e.source).map e) := by
  have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable hs
  -- On a compact subset `L` of the target, the image measure is the image of `μ` restricted to
  -- the compact set `e.symm '' L`.
  have hrestr {L : Set Y} (hL : IsCompact L) (hLt : L ⊆ e.target) :
      ((μ.restrict e.source).map e).restrict L = (μ.restrict (e.symm '' L)).map e := by
    rw [Measure.restrict_map_of_aemeasurable he hL.measurableSet, Measure.restrict_restrict' hs,
      e.symm_image_eq_source_inter_preimage hLt, inter_comm]
  have hsymmL {L : Set Y} (hL : IsCompact L) (hLt : L ⊆ e.target) : IsCompact (e.symm '' L) :=
    hL.image_of_continuousOn (e.continuousOn_symm.mono hLt)
  simp only [memLpLoc_iff]
  constructor
  · intro h L hLt hL
    rw [hrestr hL hLt, ← e.memLp_restrict_iff_map (hsymmL hL hLt)
      (e.symm_image_target_eq_source ▸ image_mono hLt)]
    exact h _ (e.symm_image_target_eq_source ▸ image_mono hLt) (hsymmL hL hLt)
  · intro h K hKs hK
    have hLt : e '' K ⊆ e.target := e.image_source_eq_target ▸ image_mono hKs
    have hL : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
    have := h _ hLt hL
    have hKe : e.symm '' (e '' K) = K := e.toPartialEquiv.symm_image_image_of_subset_source hKs
    rwa [hrestr hL hLt, hKe,
      ← e.memLp_restrict_iff_map hK hKs] at this

end PartialHomeomorph
