/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Bilinear pairings with local mollifications

Let `t ⊆ s` be subsets of a finite-dimensional real normed space with an additive Haar measure,
with `s` null-measurable and `t` measurable. Let `c ∈ L^q(s)` with `q < ∞`, extend `c` by zero
outside `s`, and mollify it with normalized bumps `ρᵢ` whose supports shrink to `0`. For a
continuous bilinear map `B` and `a ∈ Lᵖ(s)` with `1 / p + 1 / q = 1`, the pairings
`B (a x) ((ρᵢ ⋆ c) x)` converge to `B (a x) (c x)` in `L¹(t)`, by Hölder's inequality and the
`L^q` approximate identity `TauCeti.tendsto_normedBumpLp`.

## Main declarations

* `TauCeti.tendsto_setLIntegral_enorm_bilin_normed_convolution_indicator_sub`: the convergence.
* `ContinuousLinearMap.aemeasurable_enorm_bilin_normed_convolution_indicator_sub`: the integrands
  are almost-everywhere measurable with respect to `mu.restrict t`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

variable {E F G K : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p q : ℝ≥0∞} {s t : Set E}

namespace TauCeti

/-- **Bilinear pairings with local mollifications converge in `L¹`.** Let `t ⊆ s`, with `s`
null-measurable and `t` measurable, let `a ∈ Lᵖ(s)` and `c ∈ L^q(s)` with `1 / p + 1 / q = 1` and
`q < ∞`, and let `ρᵢ` be normalized bumps whose supports shrink to `0`. Then
`B (a x) ((ρᵢ ⋆ c) x) → B (a x) (c x)` in `L¹(t)`, where `c` is extended by zero outside `s` before
it is mollified. -/
theorem tendsto_setLIntegral_enorm_bilin_normed_convolution_indicator_sub [CompleteSpace G]
    [ENNReal.HolderTriple p q 1] (hq : q ≠ ∞) (B : F →L[ℝ] G →L[ℝ] K)
    (hs : NullMeasurableSet s mu) (ht : MeasurableSet t) (hts : t ⊆ s)
    {I : Type*} {l : Filter I} {φ : I → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) {a : E → F} {c : E → G}
    (ha : MemLp a p (mu.restrict s)) (hc : MemLp c q (mu.restrict s)) :
    Tendsto (fun i ↦ ∫⁻ x in t, ‖B (a x) (((φ i).normed mu ⋆[lsmul ℝ ℝ, mu] s.indicator c) x) -
      B (a x) (c x)‖ₑ ∂mu) l (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hA := (memLp_indicator_iff_restrict hs).2 ha
  have hC := (memLp_indicator_iff_restrict hs).2 hc
  -- Hölder's inequality on the whole space: the pairings converge in `L¹`, so on `t` too.
  set P := B.holderL mu p q 1 (hA.toLp _)
  have hP := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    ((P.continuous.tendsto _).comp (tendsto_normedBumpLp hq hφ (hC.toLp _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP (fun _ ↦ zero_le)
    fun i ↦ ?_
  rw [Function.comp_apply,
    eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (setLIntegral_le_lintegral t _)
  filter_upwards [ae_restrict_of_ae (B.coeFn_holder (r := 1) (hA.toLp _)
      (normedBumpLp hq (φ i) mu (hC.toLp _))),
    ae_restrict_of_ae (B.coeFn_holder (r := 1) (hA.toLp _) (hC.toLp _)),
    hA.coeFn_toLp_indicator_restrict ht hts,
    ae_restrict_of_ae (normedBumpLp_ae_eq_convolution hq (φ i) hC),
    hC.coeFn_toLp_indicator_restrict ht hts] with x h₁ h₂ h₃ h₄ h₅
  simp only [P, holderL_apply_apply, Pi.sub_apply, h₁, h₂, h₃, h₄, h₅]

end TauCeti

namespace ContinuousLinearMap

/-- The integrands in `TauCeti.tendsto_setLIntegral_enorm_bilin_normed_convolution_indicator_sub`
are almost-everywhere measurable with respect to `mu.restrict t`, for `t ⊆ s` with `s`
null-measurable, `a` almost-everywhere strongly measurable with respect to `mu.restrict t`,
`c ∈ L^q(s)` with `1 ≤ q`, and any normalized bump. -/
theorem aemeasurable_enorm_bilin_normed_convolution_indicator_sub [Fact (1 ≤ q)]
    (B : F →L[ℝ] G →L[ℝ] K) (hs : NullMeasurableSet s mu) (hts : t ⊆ s) {a : E → F} {c : E → G}
    (ha : AEStronglyMeasurable a (mu.restrict t)) (hc : MemLp c q (mu.restrict s))
    (φ : ContDiffBump (0 : E)) :
    AEMeasurable (fun x ↦ ‖B (a x) ((φ.normed mu ⋆[lsmul ℝ ℝ, mu] s.indicator c) x) -
      B (a x) (c x)‖ₑ) (mu.restrict t) := by
  have hcl := ((memLp_indicator_iff_restrict hs).2 hc).locallyIntegrable (Fact.out : 1 ≤ q)
  exact ((B.aestronglyMeasurable_comp₂ ha
    ((φ.hasCompactSupport_normed (μ := mu)).continuous_convolution_left _
      φ.continuous_normed hcl).aestronglyMeasurable).sub
    (B.aestronglyMeasurable_comp₂ ha
      (hc.aestronglyMeasurable.mono_measure (Measure.restrict_mono hts le_rfl)))).eNorm

end ContinuousLinearMap
