/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Analytic.Submanifold.Basic

/-!
# Analyticity within an analytic submanifold

On an analytic submanifold, analyticity in straightening charts agrees with both
`AnalyticOn` and `ContDiffOn` of order `ω`. This lets one use the calculus of derivatives
within sets even on submanifolds of positive codimension, where ambient derivatives within
the set need not be unique. No completeness of the target is needed.

The forward implication uses the local ambient extensions of
`TauCeti.AnalyticOnSubmanifold.exists_analyticOnNhd_eqOn`. In the other direction one
restricts a power series within the set along the parametrization of a straightening chart.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n d : ℕ} {S : Set (Fin n → 𝕜)} {f : (Fin n → 𝕜) → F}

/-- A map analytic in submanifold charts is `C^ω` within the set. -/
theorem AnalyticOnSubmanifold.contDiffOn (hf : AnalyticOnSubmanifold d f S) :
    ContDiffOn 𝕜 ω f S := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨U, hU, hxU, g, hg, hfg⟩ := hf.exists_analyticOnNhd_eqOn hx
  exact ⟨U, hU, hxU, (hg.contDiffOn hU.uniqueDiffOn).congr_mono
    (fun _ hy ↦ hfg hy) inter_subset_right⟩

/-- A chart straightens to the same coordinate plane if its dimension parameter is capped
at the ambient dimension. -/
@[simp]
theorem isAnalyticChart_min_iff {e : OpenPartialHomeomorph (Fin n → 𝕜) (Fin n → 𝕜)} :
    IsAnalyticChart (min d n) S e ↔ IsAnalyticChart d S e := by
  have h : {y : Fin n → 𝕜 | ∀ i, min d n ≤ i.val → y i = 0} =
      {y : Fin n → 𝕜 | ∀ i, d ≤ i.val → y i = 0} := by
    ext y
    simp [min_le_iff, not_le.mpr (Fin.isLt _)]
  constructor <;> intro he <;>
    exact ⟨he.analyticOnNhd, he.analyticOnNhd_symm, by simpa only [h] using he.isImage⟩

/-- On a nonempty domain, analyticity in charts supplies the submanifold structure.
The chart convention for `d > n` is that there are no transverse coordinates. -/
theorem AnalyticOnSubmanifold.isAnalyticSubmanifold (hf : AnalyticOnSubmanifold d f S)
    (hne : S.Nonempty) : IsAnalyticSubmanifold (min d n) S := by
  refine ⟨hne, min_le_right _ _, fun x hx ↦ ?_⟩
  obtain ⟨e, he, hc, -⟩ := analyticOnSubmanifold_iff.mp hf x hx
  exact ⟨e, he, isAnalyticChart_min_iff.mpr hc⟩

/-- Analyticity in charts is exactly analyticity within the set together with the existence
of the required charts. This also covers the empty set and redundant parameters `d > n`. -/
theorem analyticOnSubmanifold_iff_analyticOn :
    AnalyticOnSubmanifold d f S ↔
      AnalyticOn 𝕜 f S ∧ (S.Nonempty → IsAnalyticSubmanifold (min d n) S) := by
  refine ⟨fun hf ↦ ⟨hf.contDiffOn.analyticOn, hf.isAnalyticSubmanifold⟩, ?_⟩
  rintro ⟨hf, hS⟩
  refine analyticOnSubmanifold_iff.mpr fun x hx ↦ ?_
  obtain ⟨e, hxe, he⟩ := (hS ⟨x, hx⟩).exists_isAnalyticChart x hx
  have hc := isAnalyticChart_min_iff.mp he
  refine ⟨e, hxe, hc, ?_⟩
  let φ := fun u ↦ e.symm (firstCoords 𝕜 d n u)
  have hm : φ ⁻¹' S ∈ 𝓝 (firstCoords 𝕜 n d (e x)) :=
    (hc.eventually_symm_firstCoords_mem hxe hx).mono fun _ hu ↦ hu.2
  rw [← analyticWithinAt_univ]
  exact ((hf x hx).comp_of_eq (hc.analyticAt_symm_firstCoords hxe hx).analyticWithinAt
    (mapsTo_preimage φ S) (hc.symm_firstCoords_firstCoords_apply hxe hx)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hm)

/-- Characterization by `C^ω` regularity within the set and the geometry of the domain. -/
theorem analyticOnSubmanifold_iff_contDiffOn :
    AnalyticOnSubmanifold d f S ↔
      ContDiffOn 𝕜 ω f S ∧ (S.Nonempty → IsAnalyticSubmanifold (min d n) S) :=
  ⟨fun hf ↦ ⟨hf.contDiffOn, hf.isAnalyticSubmanifold⟩,
    fun ⟨hf, hs⟩ ↦ analyticOnSubmanifold_iff_analyticOn.mpr ⟨hf.analyticOn, hs⟩⟩

/-- On an analytic submanifold, analyticity in charts agrees with analyticity within the set. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifold_iff_analyticOn
    (hs : IsAnalyticSubmanifold d S) : AnalyticOnSubmanifold d f S ↔ AnalyticOn 𝕜 f S := by
  rw [TauCeti.analyticOnSubmanifold_iff_analyticOn, min_eq_left hs.le]
  exact and_iff_left (fun _ ↦ hs)

/-- On an analytic submanifold, analyticity in charts agrees with `C^ω` within the set. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifold_iff_contDiffOn
    (hs : IsAnalyticSubmanifold d S) : AnalyticOnSubmanifold d f S ↔ ContDiffOn 𝕜 ω f S := by
  rw [TauCeti.analyticOnSubmanifold_iff_contDiffOn, min_eq_left hs.le]
  exact and_iff_left (fun _ ↦ hs)

end TauCeti
