/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Mollification in local `Lᵖ` classes

Let `f` be locally `Lᵖ` and locally integrable on an open subset `U` of a finite-dimensional real
normed space, with values in a Banach space and `p < ∞`. The mollifications of `f` by normalized
smooth bumps whose outer radii tend to `0` converge to `f` in `Lᵖ(s)`, for every set `s` with
compact closure in `U` (`TauCeti.MemLpLoc.tendsto_eLpNorm_normed_convolution_sub`). No condition is
imposed on `f` off `U`. For `1 ≤ p` local integrability follows from local `Lᵖ` membership
(`TauCeti.MemLpLoc.locallyIntegrableOn`); for `p < 1` it is what makes the mollifications defined.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ENNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} {U s : Set E} {f : E → F}
  {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : E)}

/-- **Local `Lᵖ` convergence of mollifications.** For `p < ∞` and `f` locally `Lᵖ` and locally
integrable on an open set `U`, the mollifications of `f` by bumps whose outer radii tend to `0`
converge to `f` in `Lᵖ(s)`, for every set `s` with compact closure in `U`. -/
theorem MemLpLoc.tendsto_eLpNorm_normed_convolution_sub (hf : MemLpLoc p U f μ)
    (hfi : LocallyIntegrableOn f U μ) (hp : p ≠ ∞) (hU : IsOpen U)
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hs : IsCompact (closure s))
    (hsU : closure s ⊆ U) :
    Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f - f) p (μ.restrict s)) l
      (𝓝 0) := by
  -- For `1 ≤ q`, apply the convergence on a set whose thickening is in a compact subset of `U`.
  have key {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞) (hfq : MemLpLoc q U f μ) :
      Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f - f) q (μ.restrict s)) l
        (𝓝 0) := by
    have : Fact (1 ≤ q) := ⟨hq⟩
    obtain ⟨δ, hδ, hδU⟩ := hs.exists_cthickening_subset_open hU hsU
    refine tendsto_eLpNorm_normed_convolution_sub_restrict hq' hφ hδ
      ((memLpLoc_iff.1 hfq _ hδU hs.cthickening).mono_measure (Measure.restrict_mono ?_ le_rfl))
    exact (thickening_subset_of_subset δ subset_closure).trans (thickening_subset_cthickening δ _)
  rcases le_total 1 p with hp1 | hp1
  · exact key hp1 hp hf
  -- For `p ≤ 1`, convergence in `L¹(s)` suffices, since `s` has finite measure.
  · have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2
      ((measure_mono subset_closure).trans_lt hs.measure_lt_top).ne
    exact MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_one hp1 (key le_rfl ENNReal.one_ne_top
      ((memLpLoc_one_iff_locallyIntegrableOn hU.isLocallyClosed).2 hfi))

end TauCeti
