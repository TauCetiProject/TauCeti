/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Linear coordinate equations for sections along a curve

The Dyson series solves a continuous linear coordinate equation in a bundle trivialization.
Lifting the solution from the model fibre gives a section through the prescribed fibre vector.
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B] [ContMDiffVectorBundle 1 F B I]

/-- A linear equation for the chart reading has a `C¹` section through a prescribed fibre value
at `t₀`. The curve need only be `C¹` at points of `s` and only those points must stay in the
chosen chart. The coefficient is continuous on the whole parameter line. -/
theorem exists_hasDerivAt_sectionCoord {γ : ℝ → M} {x : M} {s : Set ℝ} {t₀ : ℝ}
    {A : ℝ → F →L[ℝ] F} (ht₀ : t₀ ∈ s) (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 1 γ t)
    (hx : MapsTo γ s (trivializationAt F B x).baseSet) (hA : Continuous A) (v : B (γ t₀)) :
    ∃ W : ∀ t, B (γ t), W t₀ = v ∧ ∀ t ∈ s,
      ContMDiffAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) 1 (fun r ↦ TotalSpace.mk' F (γ r) (W r)) t ∧
        HasDerivAt (sectionCoord ℝ (F := F) γ W x) (A t (sectionCoord ℝ γ W x t)) t := by
  let e := trivializationAt F B x
  let D : ℝ → F →L[ℝ] F := fun t ↦ A (t + t₀)
  have hD : Continuous D := hA.comp (continuous_id.add continuous_const)
  let u := e.continuousLinearMapAt ℝ (γ t₀) v
  let w (t : ℝ) := dysonSeriesLeft D (t - t₀) u
  have hw₀ : w t₀ = u := by simp [w]
  have hwC : ContDiff ℝ 1 w :=
    ((contDiff_dysonSeriesLeft (n := 0) (contDiff_zero.2 hD)).comp
      (contDiff_id.sub contDiff_const)).clm_apply contDiff_const
  let W : ∀ t, B (γ t) := fun t ↦ e.symmL ℝ (γ t) (w t)
  refine ⟨W, (congrArg (e.symmL ℝ (γ t₀)) hw₀).trans
      (e.symmL_continuousLinearMapAt (hx ht₀) v), fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact e.contMDiffAt_symmL_comp (hγ t ht) (hwC.contMDiff.contMDiffAt) (hx ht)
  · have hnear := (hγ t ht).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds (hx ht))
    have hread : sectionCoord ℝ (F := F) γ W x =ᶠ[𝓝 t] w := by
      filter_upwards [hnear] with r hr
      rw [sectionCoord_apply, e.continuousLinearMapAt_symmL (R := ℝ) hr]
    have hw : HasDerivAt w (A t (w t)) t := by
      simpa only [w, D, sub_add_cancel] using
        (hasDerivAt_dysonSeriesLeft_apply hD u (t - t₀)).comp_sub_const t t₀
    rw [hread.self_of_nhds]
    exact hw.congr_of_eventuallyEq hread

end TauCeti.Manifold
