/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DysonBrownianMotion.Burgers
public import TauCeti.Probability.FreeProbability.Law.Pastur
import Mathlib.Analysis.Complex.HalfPlane
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Burgers flows, the Pastur equation and free convolution with semicircle laws

A Burgers flow (`TauCeti.Probability.IsBurgersFlow`) is a family `(μ_t)_{t ≥ 0}` of measures on `ℝ`
whose resolvent transforms `m_t` solve `∂_t m_t(z) = m_t(z) ∂_z m_t(z)` in the upper half-plane.
This file identifies the flows of probability measures. They are the families whose transforms
solve the Pastur equation `m_t(z) = m_0(z + t m_t(z))` at every time, there is exactly one flow
started at a given probability measure `ν`, and for a compactly supported `ν` it is
`t ↦ ν ⊞ semicircleReal 0 t`, the free convolution of `ν` with the semicircle law of variance `t`.

These statements concern the flow alone. The convergence of the empirical measures of Dyson
Brownian motion to it is not proved here.

## Main results

* `TauCeti.Probability.IsBurgersFlow.of_isPasturSolution`: solutions of the Pastur equation of a
  finite measure form a Burgers flow.
* `TauCeti.Probability.isBurgersFlow_iff_isPasturSolution`: a family of probability measures is a
  Burgers flow if and only if its transforms solve the Pastur equation of its initial measure.
* `TauCeti.Probability.existsUnique_isBurgersFlow`: from every probability measure there starts
  exactly one Burgers flow of probability measures.
* `TauCeti.Probability.isBurgersFlow_freeConv_semicircleReal`: the measures
  `ν ⊞ semicircleReal 0 t` form a Burgers flow.
* `TauCeti.Probability.IsBurgersFlow.eq_freeConv_semicircleReal`: a Burgers flow of probability
  measures started at a compactly supported measure `ν` is `t ↦ ν ⊞ semicircleReal 0 t`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.3.2.
* P. Biane, *On the free convolution with a semi-circular distribution*, Indiana Univ. Math. J.
  46 (1997), 705–718.
* L. A. Pastur, *On the spectrum of random matrices*, Theoret. and Math. Phys. 10 (1972), 67–74.
-/

public section

open MeasureTheory Filter Set Complex
open scoped NNReal Topology

namespace TauCeti.Probability

variable {μ : ℝ≥0 → Measure ℝ}

/-- **Solutions of the Pastur equation form a Burgers flow.** Let `ν` be a finite measure. If for
every `t ≥ 0` the resolvent transform `m_t` of `μ t` solves the Pastur equation
`m_t(z) = m_ν(z + t m_t(z))` at every `z` in the upper half-plane, then `μ` is a Burgers flow. -/
theorem IsBurgersFlow.of_isPasturSolution {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∀ (t : ℝ≥0) (z : ℂ), 0 < z.im → IsPasturSolution ν t z (resolventTransform (μ t) z)) :
    IsBurgersFlow μ := by
  have hderiv {z : ℂ} (hz : 0 < z.im) (t : ℝ≥0) := (IsPasturSolution.hasDerivAt hz
    (((isOpen_im_gt 0).eventually_mem hz).mono fun w hw ↦ h t w hw)).deriv
  have hc (z : ℂ) (hz : 0 < z.im) : Continuous fun t : ℝ≥0 ↦ resolventTransform (μ t) z :=
    continuous_iff_continuousAt.2 fun t ↦ (h t z hz).tendsto (ν := ⟨ν, inferInstance⟩) hz
      tendsto_const_nhds tendsto_id tendsto_const_nhds (.of_forall fun s ↦ h s z hz)
  have hd (z : ℂ) (hz : 0 < z.im) :
      Continuous fun t : ℝ≥0 ↦ deriv (resolventTransform (μ t)) z := by
    have hw : Continuous fun t : ℝ≥0 ↦
        deriv (resolventTransform ν) (z + t * resolventTransform (μ t) z) :=
      analyticOnNhd_resolventTransform_setOf_im_pos.deriv.continuousOn.comp_continuous
        (by have := hc z hz; fun_prop)
        fun t ↦ hz.trans_le (h t z hz).im_le_im_add_mul
    simp only [hderiv hz]
    exact hw.div (by fun_prop)
      fun t ↦ (h t z hz).one_sub_mul_deriv_ne_zero hz
  refine .of_hasDerivWithinAt hc (fun z hz _ ↦ (((hc z hz).mul (hd z hz)).comp
    continuous_real_toNNReal).intervalIntegrable _ _) fun z hz t ht ↦ ?_
  have hv := IsPasturSolution.hasDerivWithinAt_variance (t := t.toNNReal) hz
    (.of_forall fun s ↦ h s z hz)
  rw [← hderiv hz, Real.coe_toNNReal t ht] at hv
  exact hv.mono (Ici_subset_Ici.2 ht)

/-- **Burgers flows and the Pastur equation.** A family of probability measures is a Burgers flow if
and only if at every time `t` and every `z` in the upper half-plane its resolvent transform `m_t`
solves the Pastur equation `m_t(z) = m_0(z + t m_t(z))` of the initial measure. -/
theorem isBurgersFlow_iff_isPasturSolution [∀ t, IsProbabilityMeasure (μ t)] :
    IsBurgersFlow μ ↔
      ∀ (t : ℝ≥0) (z : ℂ), 0 < z.im → IsPasturSolution (μ 0) t z (resolventTransform (μ t) z) :=
  ⟨fun h t _ hz ↦ ⟨im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz,
    h.resolventTransform_eq_resolventTransform_add_mul t hz⟩, .of_isPasturSolution⟩

/-- **Existence and uniqueness of the Burgers flow.** For every probability measure `ν` on `ℝ`,
without assumption on its support, there is exactly one Burgers flow of probability measures with
initial measure `ν`. -/
theorem existsUnique_isBurgersFlow (ν : ProbabilityMeasure ℝ) :
    ∃! μ : ℝ≥0 → ProbabilityMeasure ℝ,
      μ 0 = ν ∧ IsBurgersFlow fun t ↦ (μ t : Measure ℝ) := by
  choose μ hμ _ using fun t : ℝ≥0 ↦
    existsUnique_forall_isPasturSolution_resolventTransform (ν : Measure ℝ) t
  have h₀ : μ 0 = ν := ProbabilityMeasure.toMeasure_injective <|
    Measure.ext_of_resolventTransform fun z hz ↦
      (isPasturSolution_zero_variance_iff (IsProbabilityMeasure.ne_zero _) hz).1 (hμ 0 z hz)
  have hflow : IsBurgersFlow fun t ↦ (μ t : Measure ℝ) := .of_isPasturSolution hμ
  refine ⟨μ, ⟨h₀, hflow⟩, fun μ' ⟨h₀', hflow'⟩ ↦ funext fun t ↦
    ProbabilityMeasure.toMeasure_injective ?_⟩
  exact congrFun (hflow'.eq hflow (by rw [h₀, h₀'])) t

/-- **The free convolution flow.** The measures `ν ⊞ semicircleReal 0 t` form a Burgers flow. For a
compactly supported probability measure `ν` they are probability measures and the flow starts at
`ν` (`MeasureTheory.Measure.freeConv_dirac_zero`); for every other `ν` they are all `0` by
convention. -/
theorem isBurgersFlow_freeConv_semicircleReal (ν : Measure ℝ) :
    IsBurgersFlow fun t ↦ ν.freeConv (semicircleReal 0 t) := by
  by_cases hν : IsProbabilityMeasure ν ∧ IsCompact ν.support
  · have := hν.1
    exact .of_isPasturSolution fun t _ hz ↦
      isPasturSolution_resolventTransform_freeConv_semicircleReal hν.2 t hz
  · simp [Measure.freeConv_of_not_left hν, isBurgersFlow_iff]

/-- **Identification of the Burgers flow with free convolution.** A Burgers flow of probability
measures whose initial measure `μ 0` is compactly supported is `t ↦ μ 0 ⊞ semicircleReal 0 t`. -/
theorem IsBurgersFlow.eq_freeConv_semicircleReal [∀ t, IsProbabilityMeasure (μ t)]
    (hμ : IsBurgersFlow μ) (h₀ : IsCompact (μ 0).support) (t : ℝ≥0) :
    μ t = (μ 0).freeConv (semicircleReal 0 t) :=
  eq_freeConv_semicircleReal_of_isPasturSolution h₀ (isBurgersFlow_iff_isPasturSolution.1 hμ t)

end TauCeti.Probability
