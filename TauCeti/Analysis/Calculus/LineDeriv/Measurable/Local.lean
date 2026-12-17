/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Defs
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.TypeStar

/-!
# Local measurability of almost-everywhere line derivatives

An almost-everywhere line derivative on a set is almost-everywhere strongly measurable if the
original function is almost-everywhere strongly measurable on a set that is a
neighbourhood of almost every point in question. The measure is translation invariant.
Zero extension makes every translated slice almost-everywhere strongly measurable; the existing
parameter-derivative theorem then applies on the set where the derivative exists.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s t : Set E} {v : E} {u u' : E → F}
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousConstVAdd E E]
  [ContinuousSMul 𝕜 E] [OpensMeasurableSpace E] [MeasurableAdd E] [μ.IsAddRightInvariant]

/-- An almost-everywhere line derivative on `t` is almost-everywhere strongly measurable if the
source is almost-everywhere strongly measurable on a set that is a neighbourhood of almost
every point of `t`. Neither set needs to be open or measurable. -/
theorem MeasureTheory.AEStronglyMeasurable.of_ae_hasLineDerivAt_of_mem_nhds
    (hu : AEStronglyMeasurable u (μ.restrict s))
    (hst : ∀ᵐ x ∂μ.restrict t, s ∈ 𝓝 x)
    (h : ∀ᵐ x ∂μ.restrict t, HasLineDerivAt 𝕜 u (u' x) x v) :
    AEStronglyMeasurable u' (μ.restrict t) := by
  have hw : AEStronglyMeasurable ((interior s).indicator u) μ :=
    (aestronglyMeasurable_indicator_iff isOpen_interior.measurableSet).2
      (hu.mono_set interior_subset)
  have hD : ∀ᵐ x ∂μ.restrict t,
      HasDerivAt (fun r : 𝕜 ↦ (interior s).indicator u (x + r • v)) (u' x) 0 := by
    filter_upwards [h, hst] with x hx hxs
    apply HasDerivAt.congr_of_eventuallyEq hx
    have hlim : Tendsto (fun r : 𝕜 ↦ x + r • v) (𝓝 0) (𝓝 x) :=
      ((continuous_id.smul continuous_const).const_vadd x).tendsto' 0 x (by simp)
    exact (hlim.eventually (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.2 hxs))).mono fun r hr ↦ indicator_of_mem hr u
  refine (TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt
    (fun r ↦ (hw.comp_quasiMeasurePreserving
      (measurePreserving_add_right μ (r • v)).quasiMeasurePreserving).restrict)
    (hD.mono fun _ hx ↦ hx.differentiableAt)).congr (hD.mono fun _ hx ↦ hx.deriv)
