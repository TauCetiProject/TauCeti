/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.MeasureTheory.Measure.Portmanteau.Filter

/-!
# Smooth test-function criteria for weak and vague convergence

Smooth compactly supported functions suffice as test functions for weak convergence of
probability measures on finite-dimensional real normed spaces and for asymptotic equality of
vague integrals on arbitrary real normed spaces. Separating these criteria from
`TauCeti.MeasureTheory.Measure.Portmanteau.Basic` avoids pulling smooth cutoff and
derivative-approximation machinery into general Portmanteau clients.

## Main statements

* `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_tendsto_integral_contDiff_hasCompactSupport`
  — on a finite-dimensional real normed space, smooth compactly supported test functions determine
  weak convergence of probability measures along an arbitrary filter.
* `ProbabilityMeasure.tendsto_integral_sub_integral_of_forall_contDiff_hasCompactSupport`
  — on a real normed space, if the integrals of two families of probability measures against every
  smooth compactly supported function become asymptotically equal, so do their integrals against
  every continuous compactly supported function.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Smooth compactly supported test functions determine weak convergence of probability measures
on a finite-dimensional real normed space along an arbitrary filter. -/
theorem tendsto_of_forall_tendsto_integral_contDiff_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E)) l (𝓝 (∫ x, f x ∂(μ : Measure E)))) :
    Tendsto μs l (𝓝 μ) := by
  rcases eq_or_neBot l with rfl | hl
  · simp
  refine tendsto_of_forall_isOpen_le_liminf_of_filter fun U hU ↦ ENNReal.coe_le_coe.1 ?_
  rw [ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.ofNNReal_liminf
    (isBoundedUnder_of ⟨1, fun _ ↦ apply_le_one _ _⟩).isCoboundedUnder_ge]
  simp_rw [ennreal_coeFn_eq_coeFn_toMeasure]
  rw [hU.measure_eq_iSup_isCompact (μ : Measure E)]
  refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f, hf, h01, h1, hc, hsub⟩ := hK.exists_contDiff_cutoff hU hKU
  have htest := ENNReal.tendsto_ofReal (h f hf hc)
  have hl : ENNReal.ofReal (∫ x, f x ∂(μ : Measure E)) =
      l.liminf (fun i ↦ ENNReal.ofReal (∫ x, f x ∂(μs i : Measure E))) :=
    htest.liminf_eq.symm
  calc
    (μ : Measure E) K ≤ ENNReal.ofReal (∫ x, f x ∂(μ : Measure E)) :=
      (hf.continuous.integrable_of_hasCompactSupport hc).measure_le_integral
        (ae_of_all _ fun x ↦ (h01 (mem_range_self x)).1) fun x hx ↦ by
          have hfx : f x = 1 := interior_subset (h1 hx)
          exact hfx.ge
    _ = _ := hl
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun i ↦
      integral_le_measure (fun x _ ↦ (h01 (mem_range_self x)).2) fun x hx ↦
        (Function.notMem_support.mp (fun hs ↦ hx (hsub (subset_tsupport f hs)))).le)

/-- Smooth compactly supported test functions control vague convergence of differences: if the
integrals of `μs i` and `νs i` against every smooth compactly supported function become
asymptotically equal, then so do their integrals against every continuous compactly supported
function. No tightness is needed. -/
theorem tendsto_integral_sub_integral_of_forall_contDiff_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ι : Type*} {l : Filter ι}
    {μs νs : ι → ProbabilityMeasure E}
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E) - ∫ x, f x ∂(νs i : Measure E)) l (𝓝 0))
    {f : E → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E) - ∫ x, f x ∂(νs i : Measure E)) l (𝓝 0) := by
  -- On an infinite-dimensional space a continuous compactly supported function vanishes.
  rcases hc.eq_zero_or_finiteDimensional ℝ hf with rfl | hE
  · simpa using tendsto_const_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- A smooth compactly supported `g` with `|g - f| < ε / 4` everywhere.
  obtain ⟨u, K, hK, -, hu, hlim⟩ :=
    (contDiff_zero.2 hf).exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hc
      isOpen_univ (subset_univ _)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 (hlim 0 le_rfl) (ε / 4) (by positivity)).exists
  let g := u n
  have hg : ContDiff ℝ ∞ g := (hu n).1
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport _) (hu n).2
  have hgf (x : E) : dist (g x) (f x) < ε / 4 := by
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.dist_map,
      dist_comm (f x)] using hn x
  have hclose (σ : ProbabilityMeasure E) :
      |∫ x, f x ∂(σ : Measure E) - ∫ x, g x ∂(σ : Measure E)| ≤ ε / 4 := by
    rw [← integral_sub (hf.integrable_of_hasCompactSupport hc)
      (hg.continuous.integrable_of_hasCompactSupport hgc), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε / 4) (.of_forall fun x ↦ ?_)).trans ?_
    · rw [← dist_eq_norm, dist_comm]
      exact (hgf x).le
    · simp
  filter_upwards [Metric.tendsto_nhds.1 (h g hg hgc) (ε / 4) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero] at hi ⊢
  calc |∫ x, f x ∂(μs i : Measure E) - ∫ x, f x ∂(νs i : Measure E)|
      = |(∫ x, g x ∂(μs i : Measure E) - ∫ x, g x ∂(νs i : Measure E)) +
          (∫ x, f x ∂(μs i : Measure E) - ∫ x, g x ∂(μs i : Measure E)) -
          (∫ x, f x ∂(νs i : Measure E) - ∫ x, g x ∂(νs i : Measure E))| := by
        congr 1
        ring
    _ ≤ ε / 4 + ε / 4 + ε / 4 := (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hi.le (hclose _))) (hclose _))
    _ < ε := by linarith

end MeasureTheory.ProbabilityMeasure
