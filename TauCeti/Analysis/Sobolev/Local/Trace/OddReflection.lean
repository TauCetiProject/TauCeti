/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Trace.FlatSegment
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.Sets.Opens

/-!
# Zero real-axis trace of odd Sobolev functions

A real local Sobolev function odd across the real axis has zero native flat trace. On each
admissible half-disc, first localize the odd function to a whole-space Sobolev function and
take its odd part. Its restriction to the half-space lies in `W^{1,p}_0`. Restricting the
approximating test functions to the half-disc preserves their vanishing along the flat edge.

## Main declarations

* `TauCeti.MemWkpLoc.hasZeroRealAxisTrace_of_odd`: local Sobolev functions odd under
  conjugation have zero real-axis trace.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

local notation "Plane" => WithLp 2 (ℝ × ℝ)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Localize to the doubled compact disc, retaining the scalar value almost everywhere. -/
private theorem exists_wholePlane_eq_on_closedBall_of_conjInvariant {Ω : Opens ℂ} {f : ℂ → ℝ}
    (hf : MemWkpLoc p Ω 1 f) (hp : p ≠ ∞) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {x : ℂ} (hx : x.im = 0) {r : ℝ}
    (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    closedBall x r ⊆ (Ω : Set ℂ) ∧
      ∃ w : W1p (volume : Measure ℂ) ⊤ p,
        ∀ᵐ z ∂volume, z ∈ closedBall x r → W1p.value w z = f z := by
  let K := closedBall x r
  have hKΩ : K ⊆ (Ω : Set ℂ) := by
    intro z hz
    by_cases hz' : 0 ≤ z.im
    · exact (hxr ⟨hz, hz'⟩).1
    · have hzbar : starRingEnd ℂ z ∈ Ω := (hxr ⟨conj_mem_closedBall_of_im_eq_zero hx hz,
        by simpa using (lt_of_not_ge hz').le⟩).1
      simpa using hΩ hzbar
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure
    (isCompact_closedBall x r) hKΩ
  obtain ⟨u, hu⟩ := hf.exists_wkp hWc hWΩ
  rw [Wkp.value_one] at hu
  obtain ⟨w, hw, -⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact hp u
    (isCompact_closedBall x r) hKW
  refine ⟨hKΩ, w, ?_⟩
  filter_upwards [hw, (ae_restrict_iff' W.isOpen.measurableSet).1 hu] with z ha hb hz
  exact (ha hz).trans (hb (hKW hz))

/-- A real local `W^{1,p}` function on a conjugation-invariant open set which is odd across the
real axis has zero flat trace on every admissible upper half-disc. This includes `p = 1`. -/
theorem MemWkpLoc.hasZeroRealAxisTrace_of_odd {Ω : Opens ℂ} {f : ℂ → ℝ}
    (hf : MemWkpLoc p Ω 1 f) (hp : p ≠ ∞) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hodd : ∀ z ∈ (Ω : Set ℂ), f (starRingEnd ℂ z) = -f z) :
    HasZeroRealAxisTrace hp ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) f := by
  refine (hasZeroRealAxisTrace_def _ _).2 fun x hx r _ hxr => ?_
  obtain ⟨hKΩ, w, hmatch⟩ := exists_wholePlane_eq_on_closedBall_of_conjInvariant hf hp hΩ hx hxr
  let e := (halfDiscChart x).symm
  let a : W1p (volume : Measure Plane) ⊤ p := W1p.compAffineIsometryEquivL e (by simp) w
  have ha : ∀ᵐ y ∂(volume : Measure Plane), W1p.value a y = W1p.value w (e y) := by
    simpa only [a, Opens.coe_top, Measure.restrict_univ, Filter.EventuallyEq] using
      W1p.value_compAffineIsometryEquivL_ae e (U := ⊤) (by simp) w
  let ρ := normalReflection ℝ 0
  have hρ : MeasurePreserving ρ (volume : Measure Plane) volume :=
    measurePreserving_normalReflection 0
  have hconj (y : Plane) : e (ρ y) = starRingEnd ℂ (e y) := by
    apply Complex.ext <;> simp [e, ρ, hx]
  let v := W1p.normalReflectionOddPart 0 a
  have hv := W1p.value_normalReflectionOddPart_ae 0 a
  have hvodd := W1p.value_normalReflectionOddPart_normalReflection_ae 0 a
  let H := normalHalfSpace (E := ℝ) 0
  have hle : halfDisc r ≤ H := fun y hy => (mem_normalHalfSpace 0 y).2 (mem_halfDisc.1 hy).2
  let vH : W1p volume H p := W1p.restrictL le_top v
  have hvH : vH ∈ w1p0Submodule volume H p :=
    W1p.restrictL_mem_w1p0Submodule_normalHalfSpace_of_odd hp 0 v hvodd
  refine ⟨W1p.restrictL hle vH,
    W1p.restrictL_mem_halfDiscFlatTraceZeroSubmodule_of_mem_w1p0Submodule hp hle hvH, ?_⟩
  have h2 := W1p.value_restrictL_ae (le_top : H ≤ ⊤) v
  have hw2 : ∀ᵐ y ∂(volume : Measure Plane), e y ∈ closedBall x r → W1p.value a y = f (e y) := by
    filter_upwards [ha, e.measurePreserving.quasiMeasurePreserving.ae hmatch] with y hy hwy hyK
    exact hy.trans (hwy hyK)
  have hw3 := hρ.quasiMeasurePreserving.ae hw2
  filter_upwards [W1p.value_restrictL_ae hle vH,
    h2.filter_mono (ae_mono (Measure.restrict_mono_set _ hle)),
    ae_restrict_of_ae hv, ae_restrict_of_ae hw2, ae_restrict_of_ae hw3,
    ae_restrict_mem (halfDisc r).isOpen.measurableSet] with y h₁ h₂ h₃ h₄ h₅ hy
  have hyK : e y ∈ closedBall x r :=
    (halfDiscChart_symm_mapsTo_closure hx (subset_closure hy)).1
  rw [h₁, h₂, h₃, h₄ hyK, h₅ (hconj y ▸ conj_mem_closedBall_of_im_eq_zero hx hyK),
    hconj, hodd _ (hKΩ hyK)]
  ring

end TauCeti
