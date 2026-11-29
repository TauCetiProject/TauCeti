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

* `TauCeti.W1p.restrictL_mem_halfDiscFlatTraceZeroSubmodule_of_mem_w1p0Submodule`:
  half-space `W^{1,p}_0` functions have zero flat trace after restriction to a half-disc.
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

/-- A zero-boundary-value Sobolev function on the upper half-space has zero flat trace after
restriction to a half-disc. -/
theorem W1p.restrictL_mem_halfDiscFlatTraceZeroSubmodule_of_mem_w1p0Submodule
    (hp : p ≠ ∞) {r : ℝ} (hle : halfDisc r ≤ normalHalfSpace (E := ℝ) 0)
    {u : W1p volume (normalHalfSpace (E := ℝ) 0) p}
    (hu : u ∈ w1p0Submodule volume (normalHalfSpace (E := ℝ) 0) p) :
    W1p.restrictL hle u ∈ W1p.halfDiscFlatTraceZeroSubmodule hp r := by
  refine w1p0Submodule_subset_of_isClosed
    ((W1p.isClosed_halfDiscFlatTraceZeroSubmodule hp r).preimage
      (W1p.restrictL hle).continuous) (fun φ => ?_) hu
  change W1p.restrictL hle (W1p.ofTestFunctionₗ volume _ p φ) ∈
    W1p.halfDiscFlatTraceZeroSubmodule hp r
  apply (W1p.mem_halfDiscFlatTraceZeroSubmodule_iff_halfDiscFlatTrace_eq_zero hp).2
  apply Lp.eq_zero_iff_ae_eq_zero.2
  have hTr := W1p.halfDiscFlatTrace_ae_eq_of_continuousOn hp φ.continuous.continuousOn
    (W1p.value_restrictL_ofTestFunctionₗ_ae hle φ)
  have hzero : φ =ᵐ[(μHE[1] : Measure Plane).restrict (halfDiscFlatSegment r)] (fun _ => 0) :=
    (ae_restrict_mem (measurableSet_halfDiscFlatSegment r)).mono fun w hw =>
      image_eq_zero_of_notMem_tsupport fun hs =>
        ((mem_normalHalfSpace 0 w).1 (φ.tsupport_subset hs)).ne' (mem_halfDiscFlatSegment.1 hw).2
  exact (hTr.trans hzero).filter_mono
    (le_of_eq (congrArg ae (restrict_frontier_restrict_halfDiscFlatSegment r)))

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

/-- Antisymmetrize a planar Sobolev function across the normal hyperplane. -/
private theorem exists_normalReflection_oddPart (a : W1p (volume : Measure Plane) ⊤ p) :
    ∃ v : W1p (volume : Measure Plane) ⊤ p,
      (W1p.value v =ᵐ[volume] fun y =>
        (W1p.value a y - W1p.value a (normalReflection ℝ 0 y)) / 2) ∧
      (∀ᵐ y ∂(volume : Measure Plane),
        W1p.value v (normalReflection ℝ 0 y) = -W1p.value v y) := by
  let ρ := normalReflection ℝ 0
  have hρ : MeasurePreserving ρ (volume : Measure Plane) volume :=
    measurePreserving_normalReflection 0
  let b : W1p (volume : Measure Plane) ⊤ p := W1p.compAffineIsometryEquivL ρ (by simp) a
  have hb : ∀ᵐ y ∂(volume : Measure Plane), W1p.value b y = W1p.value a (ρ y) := by
    simpa only [b, Opens.coe_top, Measure.restrict_univ, Filter.EventuallyEq] using
      W1p.value_compAffineIsometryEquivL_ae ρ (U := ⊤) (by simp) a
  let v : W1p (volume : Measure Plane) ⊤ p := (2⁻¹ : ℝ) • (a - b)
  have hv : W1p.value v =ᵐ[volume] fun y =>
      (W1p.value a y - W1p.value a (ρ y)) / 2 := by
    have hs := W1p.value_smul_ae (2⁻¹ : ℝ) (a - b)
    have hd := W1p.value_sub_ae a b
    rw [Measure.ae_restrict_coe_opens_top] at hs hd
    filter_upwards [hs, hd, hb] with y hy hsub hby
    rw [hy, Pi.smul_apply, hsub, Pi.sub_apply, hby, smul_eq_mul]
    ring
  refine ⟨v, hv, ?_⟩
  filter_upwards [hv, hρ.quasiMeasurePreserving.ae_eq_comp hv] with y h₁ h₂
  change W1p.value v (ρ y) =
    (W1p.value a (ρ y) - W1p.value a (ρ (ρ y))) / 2 at h₂
  rw [normalReflection_normalReflection] at h₂
  rw [h₂, h₁]
  ring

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
  obtain ⟨v, hv, hvodd⟩ := exists_normalReflection_oddPart a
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
  have hyK : e y ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, show e = (halfDiscChart x).symm from rfl,
      norm_halfDiscChart_symm_sub]
    exact (mem_halfDisc.1 hy).1.le
  rw [h₁, h₂, h₃, h₄ hyK, h₅ (hconj y ▸ conj_mem_closedBall_of_im_eq_zero hx hyK),
    hconj, hodd _ (hKΩ hyK)]
  ring

end TauCeti
