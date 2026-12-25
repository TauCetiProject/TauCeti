/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.FisherInformation.Relative
public import TauCeti.Probability.Distributions.Gibbs.Potential

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Exp
import TauCeti.Analysis.Calculus.LineDeriv.Divergence
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Exp.StrongConvex

/-!
# Entropy dissipation along classical Fokker–Planck flows

For a potential `V : E → ℝ` on a finite-dimensional real inner product space `E`, let
`π = gibbsMeasure V` be its Gibbs law with density proportional to `exp (-V)` against an additive
Haar measure `volume`. The Fokker–Planck equation in density-against-`π` form is

`∂ₜ h = Δ h - ⟪∇ V, ∇ h⟫`,

whose generator `Δ - ⟪∇ V, ∇ ·⟫` is symmetric in `L²(π)`. A classical solution on an open set of
times `I` (`TauCeti.IsClassicalFokkerPlanckFlow V h I`) is a positive, jointly `C²` family of
probability densities `h t` against `π` solving this equation pointwise and satisfying explicit
integrability conditions: `h log h`, `‖∇ h‖ |log h + 1|`, and `‖∇ h‖² / h` are `π`-integrable at
each `t ∈ I`, and `|(Δ h - ⟪∇ V, ∇ h⟫) (log h + 1)|` is dominated near each `t ∈ I` by a
`π`-integrable function.

Under these hypotheses, if `V` is differentiable, the relative entropy `t ↦ KL(h t π ‖ π)` is
finite and differentiable on `I`, with derivative equal to minus the relative Fisher information:

`d/dt KL(h t π ‖ π) = -I(h t π ‖ π)`

(`TauCeti.hasDerivAt_klDiv_of_isClassicalFokkerPlanckFlow`). The local domination justifies
differentiating `∫ h t log (h t) dπ` under the integral sign to obtain
`∫ (Δ h - ⟪∇ V, ∇ h⟫) (log h + 1) dπ`. The vector field `G = exp (-V) (log h + 1) ∇ h` is
differentiable and integrable with divergence
`div G = exp (-V) ((Δ h - ⟪∇ V, ∇ h⟫) (log h + 1) + ‖∇ h‖² / h)`, so `∫ div G = 0` by
`TauCeti.integral_trace_fderiv_eq_zero_of_integrable`, identifying the derivative with
`-∫ ‖∇ h‖² / h dπ = -I(h t π ‖ π)`.

The stationary flow `h = 1` (`TauCeti.isClassicalFokkerPlanckFlow_const_one`) and the Gaussian
translate flow `h t x = exp (κ ⟪e^{-κ t} a, x⟫ - (κ / 2) ‖e^{-κ t} a‖²)` for the quadratic
potential `V x = (κ / 2) ‖x‖²` (`TauCeti.isClassicalFokkerPlanckFlow_gaussianTranslate`) give
concrete examples of classical flows.

## Main definitions

* `TauCeti.IsClassicalFokkerPlanckFlow`: classical positive probability-density solutions of
  `∂ₜ h = Δ h - ⟪∇ V, ∇ h⟫` with the integrability and local domination hypotheses needed for
  entropy dissipation.

## Main results

* `TauCeti.hasDerivAt_klDiv_of_isClassicalFokkerPlanckFlow`: along a classical Fokker–Planck flow
  for a differentiable potential `V`, `t ↦ KL(h t π ‖ π)` has derivative `-I(h t π ‖ π)`.
* `TauCeti.isClassicalFokkerPlanckFlow_const_one`: the stationary flow `h = 1`.
* `TauCeti.isClassicalFokkerPlanckFlow_gaussianTranslate`: the translating Gaussian flow for the
  quadratic potential `V x = (κ / 2) ‖x‖²` (`κ > 0`).

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Theorem 3.20, p. 63.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Definition

variable [MeasureSpace E]

/-- A classical solution, on an open set of times `I`, of the Fokker–Planck equation for a
potential `V : E → ℝ`, written for the density `h t` against `π = gibbsMeasure V`:
`∂ₜ h = Δ h - ⟪∇ V, ∇ h⟫`, with `h` jointly `C²` and positive, each `h t π` of total mass `1`,
and the integrability and local domination conditions justifying differentiation of the relative
entropy under the integral and integration by parts. -/
structure IsClassicalFokkerPlanckFlow (V : E → ℝ) (h : ℝ → E → ℝ) (I : Set ℝ) : Prop where
  /-- The time domain `I` is open. -/
  isOpen : IsOpen I
  /-- The density `(t, x) ↦ h t x` is jointly twice continuously differentiable on `I × E`. -/
  contDiffOn : ContDiffOn ℝ 2 (Function.uncurry h) (I ×ˢ univ)
  /-- The density is strictly positive at every time in `I` and every point of `E`. -/
  pos : ∀ t ∈ I, ∀ x, 0 < h t x
  /-- Each time slice `h t` integrates to `1` against `gibbsMeasure V`. -/
  integral_eq_one : ∀ t ∈ I, ∫ x, h t x ∂gibbsMeasure V = 1
  /-- Pointwise Fokker–Planck equation `∂ₜ h = Δ h - ⟪∇ V, ∇ h⟫`. -/
  hasDerivAt : ∀ t ∈ I, ∀ x,
    HasDerivAt (fun s ↦ h s x) (Δ (h t) x - ⟪∇ V x, ∇ (h t) x⟫) t
  /-- `h log h` is `gibbsMeasure V`-integrable at every `t ∈ I`. -/
  integrable_mul_log : ∀ t ∈ I,
    Integrable (fun x ↦ h t x * Real.log (h t x)) (gibbsMeasure V)
  /-- The entropy flux magnitude `‖∇ h‖ |log h + 1|` is `gibbsMeasure V`-integrable. -/
  integrable_flux : ∀ t ∈ I,
    Integrable (fun x ↦ ‖∇ (h t) x‖ * |Real.log (h t x) + 1|) (gibbsMeasure V)
  /-- The Fisher information integrand `‖∇ h‖² / h` is `gibbsMeasure V`-integrable. -/
  integrable_fisher : ∀ t ∈ I,
    Integrable (fun x ↦ ‖∇ (h t) x‖ ^ 2 / h t x) (gibbsMeasure V)
  /-- Local integrable domination of `|(Δ h - ⟪∇ V, ∇ h⟫) (log h + 1)|` near each `t ∈ I`. -/
  dominated : ∀ t ∈ I, ∃ g : E → ℝ, Integrable g (gibbsMeasure V) ∧ ∀ᶠ s in 𝓝 t, ∀ x,
    |(Δ (h s) x - ⟪∇ V x, ∇ (h s) x⟫) * (Real.log (h s x) + 1)| ≤ g x

namespace IsClassicalFokkerPlanckFlow

variable {V : E → ℝ} {h : ℝ → E → ℝ} {I J : Set ℝ}

/-- Restricting a classical Fokker–Planck flow to an open subset of its time domain yields a
classical Fokker–Planck flow. -/
theorem mono (hh : IsClassicalFokkerPlanckFlow V h I) (hJ : IsOpen J) (hJI : J ⊆ I) :
    IsClassicalFokkerPlanckFlow V h J where
  isOpen := hJ
  contDiffOn := hh.contDiffOn.mono (Set.prod_mono_left hJI)
  pos t ht := hh.pos t (hJI ht)
  integral_eq_one t ht := hh.integral_eq_one t (hJI ht)
  hasDerivAt t ht := hh.hasDerivAt t (hJI ht)
  integrable_mul_log t ht := hh.integrable_mul_log t (hJI ht)
  integrable_flux t ht := hh.integrable_flux t (hJI ht)
  integrable_fisher t ht := hh.integrable_fisher t (hJI ht)
  dominated t ht := hh.dominated t (hJI ht)

/-- At each time `t ∈ I`, the spatial slice `h t` is twice continuously differentiable on `E`. -/
theorem contDiff_space (hh : IsClassicalFokkerPlanckFlow V h I) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 2 (h t) := by
  have hcomp : ContDiffOn ℝ 2 ((Function.uncurry h) ∘ fun x : E ↦ (t, x)) univ :=
    hh.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨ht, trivial⟩
  exact contDiffOn_univ.1 hcomp

/-- A classical Fokker–Planck flow on a nonempty time domain forces `exp (-V)` to be integrable
against `volume`. -/
theorem integrable_exp_neg (hh : IsClassicalFokkerPlanckFlow V h I) (hI : I.Nonempty) :
    Integrable fun x ↦ Real.exp (-V x) := by
  -- Otherwise `gibbsMeasure V = 0`, contradicting `∫ h t dπ = 1`.
  obtain ⟨t, ht⟩ := hI
  by_contra hnot
  have h1 := hh.integral_eq_one t ht
  rw [gibbsMeasure_of_not_integrable hnot, integral_zero_measure] at h1
  exact zero_ne_one h1

/-- For a classical Fokker–Planck flow on a nonempty time domain, `gibbsMeasure V` is a probability
measure. -/
theorem isProbabilityMeasure_gibbsMeasure (hh : IsClassicalFokkerPlanckFlow V h I)
    (hI : I.Nonempty) : IsProbabilityMeasure (gibbsMeasure V) := by
  -- `gibbsMeasure V` cannot be the zero measure because `∫ h t dπ = 1`.
  obtain ⟨t, ht⟩ := hI
  exact (eq_zero_or_isProbabilityMeasure (gibbsMeasure V)).resolve_left fun h0 ↦ by
    simpa [h0] using hh.integral_eq_one t ht

/-- At each `t ∈ I`, the density `h t` is integrable against `gibbsMeasure V`. -/
theorem integrable (hh : IsClassicalFokkerPlanckFlow V h I) {t : ℝ} (ht : t ∈ I) :
    Integrable (h t) (gibbsMeasure V) :=
  Integrable.of_integral_ne_zero (by rw [hh.integral_eq_one t ht]; exact one_ne_zero)

/-- At each `t ∈ I`, the measure with density `h t` against `gibbsMeasure V` is a probability
measure. -/
theorem isProbabilityMeasure_withDensity (hh : IsClassicalFokkerPlanckFlow V h I) {t : ℝ}
    (ht : t ∈ I) :
    IsProbabilityMeasure ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h t x)) :=
  TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (.of_forall fun x ↦ (hh.pos t ht x).le) (hh.integral_eq_one t ht)

/-- At each `t ∈ I`, the relative entropy `KL(h t π ‖ π)` is finite. -/
theorem klDiv_ne_top (hh : IsClassicalFokkerPlanckFlow V h I) {t : ℝ} (ht : t ∈ I) :
    klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h t x)) (gibbsMeasure V) ≠ ⊤ :=
  Measure.klDiv_withDensity_ofReal_ne_top (hh.integrable ht).aemeasurable
    (hh.integrable_mul_log t ht)

/-- At each `t ∈ I`, the real-valued relative entropy `KL(h t π ‖ π)` equals
`∫ h t log (h t) dπ`. -/
theorem toReal_klDiv (hh : IsClassicalFokkerPlanckFlow V h I) {t : ℝ} (ht : t ∈ I) :
    (klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h t x))
        (gibbsMeasure V)).toReal =
      ∫ x, h t x * Real.log (h t x) ∂gibbsMeasure V := by
  have : IsProbabilityMeasure (gibbsMeasure V) := hh.isProbabilityMeasure_gibbsMeasure ⟨t, ht⟩
  rw [Measure.toReal_klDiv_withDensity_ofReal (.of_forall fun x ↦ (hh.pos t ht x).le)
      (hh.integrable ht),
    integral_klFun_comp (hh.integrable ht).aestronglyMeasurable (hh.integrable_mul_log t ht),
    probReal_univ, hh.integral_eq_one t ht, add_sub_cancel_right]

/-- At each `t ∈ I`, the relative Fisher information `I(h t π ‖ π)` is finite. -/
theorem relativeFisherInformation_ne_top (hh : IsClassicalFokkerPlanckFlow V h I)
    {t : ℝ} (ht : t ∈ I) :
    (gibbsMeasure V).relativeFisherInformation (h t) ≠ ⊤ :=
  Measure.relativeFisherInformation_ne_top _ (hh.integrable_fisher t ht)

/-- At each `t ∈ I`, the real-valued relative Fisher information `I(h t π ‖ π)` equals
`∫ ‖∇ (h t)‖² / h t dπ`. -/
theorem toReal_relativeFisherInformation (hh : IsClassicalFokkerPlanckFlow V h I)
    {t : ℝ} (ht : t ∈ I) :
    ((gibbsMeasure V).relativeFisherInformation (h t)).toReal =
      ∫ x, ‖∇ (h t) x‖ ^ 2 / h t x ∂gibbsMeasure V :=
  Measure.toReal_relativeFisherInformation _ (.of_forall fun x ↦ (hh.pos t ht x).le)
    (hh.integrable_fisher t ht)

end IsClassicalFokkerPlanckFlow

end Definition

section Dissipation

/-- Pointwise divergence identity for the entropy-dissipation flux
`G x = exp (-V x) • ((log (h x) + 1) • ∇ h x)`:
`div G = ((Δ h - ⟪∇ V, ∇ h⟫) (log h + 1) + ‖∇ h‖² / h) exp (-V)`. -/
private theorem trace_fderiv_entropyFlux {V h : E → ℝ} {x : E}
    (hV : DifferentiableAt ℝ V x) (hh : ContDiff ℝ 2 h) (hpos : 0 < h x) :
    LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ Real.exp (-V y) • ((Real.log (h y) + 1) • ∇ h y)) x : E →ₗ[ℝ] E) =
      ((Δ h x - ⟪∇ V x, ∇ h x⟫) * (Real.log (h x) + 1) + ‖∇ h x‖ ^ 2 / h x) *
        Real.exp (-V x) := by
  have hgh : ContDiff ℝ 1 (∇ h) := hh.gradient_right le_rfl
  have hlog : DifferentiableAt ℝ (fun y ↦ Real.log (h y) + 1) x :=
    ((hh.differentiable two_ne_zero x).log hpos.ne').add_const 1
  have hX : DifferentiableAt ℝ (fun y ↦ (Real.log (h y) + 1) • ∇ h y) x :=
    hlog.smul (hgh.differentiable one_ne_zero x)
  have hflog : fderiv ℝ (fun y ↦ Real.log (h y) + 1) x (∇ h x) = ‖∇ h x‖ ^ 2 / h x := by
    have hd : HasFDerivAt (fun y ↦ Real.log (h y) + 1) ((h x)⁻¹ • fderiv ℝ h x) x := by
      simpa using ((hh.differentiable two_ne_zero x).hasFDerivAt.log hpos.ne').add_const (1 : ℝ)
    rw [hd.fderiv, smul_apply, smul_eq_mul, inv_mul_eq_div, ← inner_gradient_left,
      real_inner_self_eq_norm_sq]
  have hfV : fderiv ℝ V x ((Real.log (h x) + 1) • ∇ h x) =
      (Real.log (h x) + 1) * ⟪∇ V x, ∇ h x⟫ := by
    rw [map_smul, smul_eq_mul, ← inner_gradient_left]
  rw [trace_fderiv_exp_neg_smul hV hX,
    trace_fderiv_smul hlog (hgh.differentiable one_ne_zero x), hflog, hfV,
    ← laplacian_eq_trace_fderiv_gradient]
  ring

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Spatial integration by parts for the entropy derivative: along a classical Fokker–Planck flow
for a differentiable potential `V`, the integral `∫ (Δ h - ⟪∇ V, ∇ h⟫) (log h + 1) dπ` equals
`-I(h t π ‖ π)`. -/
private theorem integral_fokkerPlanck_mul_log_add_one_eq_neg_fisher {V : E → ℝ}
    (hV : Differentiable ℝ V) {h : ℝ → E → ℝ} {I : Set ℝ}
    (hh : IsClassicalFokkerPlanckFlow V h I) {t : ℝ} (ht : t ∈ I)
    (hint : Integrable
      (fun x ↦ (Δ (h t) x - ⟪∇ V x, ∇ (h t) x⟫) * (Real.log (h t x) + 1)) (gibbsMeasure V)) :
    ∫ x, (Δ (h t) x - ⟪∇ V x, ∇ (h t) x⟫) * (Real.log (h t x) + 1) ∂gibbsMeasure V =
      -((gibbsMeasure V).relativeFisherInformation (h t)).toReal := by
  have hZ : Integrable fun x ↦ Real.exp (-V x) := hh.integrable_exp_neg ⟨t, ht⟩
  have hht : ContDiff ℝ 2 (h t) := hh.contDiff_space ht
  let G : E → E := fun x ↦ Real.exp (-V x) • ((Real.log (h t x) + 1) • ∇ (h t) x)
  have hGd : Differentiable ℝ G := fun x ↦
    (hV x).neg.exp.smul
      ((((hht.differentiable two_ne_zero x).log (hh.pos t ht x).ne').add_const 1).smul
        ((hht.gradient_right le_rfl).differentiable one_ne_zero x))
  have hGi : Integrable G := by
    have hflux : Integrable fun x ↦
        Real.exp (-V x) * (‖∇ (h t) x‖ * |Real.log (h t x) + 1|) := by
      simpa only [smul_eq_mul] using (integrable_gibbsMeasure_iff hZ).1 (hh.integrable_flux t ht)
    refine hflux.mono' hGd.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp only [G, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring)
  have hdiv_eq (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) =
        ((Δ (h t) x - ⟪∇ V x, ∇ (h t) x⟫) * (Real.log (h t x) + 1) +
          ‖∇ (h t) x‖ ^ 2 / h t x) * Real.exp (-V x) :=
    trace_fderiv_entropyFlux (hV x) hht (hh.pos t ht x)
  have hzero := integral_trace_fderiv_eq_zero_of_integrable hGd hGi
  have hgibbs_zero :
      ∫ x, ((Δ (h t) x - ⟪∇ V x, ∇ (h t) x⟫) * (Real.log (h t x) + 1) +
        ‖∇ (h t) x‖ ^ 2 / h t x) ∂gibbsMeasure V = 0 := by
    rw [integral_gibbsMeasure]
    have hfactor :
        (fun x ↦ (Real.exp (-V x) / ∫ y, Real.exp (-V y)) •
          ((Δ (h t) x - ⟪∇ V x, ∇ (h t) x⟫) * (Real.log (h t x) + 1) +
            ‖∇ (h t) x‖ ^ 2 / h t x)) =
          fun x ↦ (∫ y, Real.exp (-V y))⁻¹ *
            LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) := by
      funext x
      rw [hdiv_eq, smul_eq_mul]
      ring
    rw [hfactor, integral_const_mul, hzero, mul_zero]
  rw [integral_add hint (hh.integrable_fisher t ht)] at hgibbs_zero
  rw [hh.toReal_relativeFisherInformation ht]
  linarith

/-- **Entropy dissipation along a classical Fokker–Planck flow.** Let `V : E → ℝ` be a
differentiable potential on a finite-dimensional real inner product space with an additive Haar
measure `volume`, and let `h` be a classical Fokker–Planck flow for `V` on an open set `I`. Then
at every `t ∈ I`, the real-valued relative entropy `s ↦ KL(h s π ‖ π)` is differentiable with
derivative `-I(h t π ‖ π)`. -/
theorem hasDerivAt_klDiv_of_isClassicalFokkerPlanckFlow {V : E → ℝ} (hV : Differentiable ℝ V)
    {h : ℝ → E → ℝ} {I : Set ℝ} (hh : IsClassicalFokkerPlanckFlow V h I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt
      (fun s ↦ (klDiv ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (h s x))
        (gibbsMeasure V)).toReal)
      (-((gibbsMeasure V).relativeFisherInformation (h t)).toReal) t := by
  let F : ℝ → E → ℝ := fun s x ↦ h s x * Real.log (h s x)
  let F' : ℝ → E → ℝ := fun s x ↦ (Δ (h s) x - ⟪∇ V x, ∇ (h s) x⟫) * (Real.log (h s x) + 1)
  obtain ⟨g, hg_int, hg_dom⟩ := hh.dominated t ht
  have hdiff : ∀ s ∈ I, ∀ x, HasDerivAt (F · x) (F' s x) s := fun s hs x ↦ by
    have hcomp := (Real.hasDerivAt_mul_log (hh.pos s hs x).ne').comp s (hh.hasDerivAt s hs x)
    simpa only [F, F', Function.comp_def, mul_comm] using hcomp
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (gibbsMeasure V) := by
    filter_upwards [hh.isOpen.mem_nhds ht] with s hs
    exact (Real.continuous_mul_log.comp (hh.contDiff_space hs).continuous).aestronglyMeasurable
  have hht : ContDiff ℝ 2 (h t) := hh.contDiff_space ht
  have hF'_meas : AEStronglyMeasurable (F' t) (gibbsMeasure V) :=
    ((hht.continuous_laplacian.measurable.sub
      ((measurable_gradient V).inner (measurable_gradient (h t)))).mul
      (hht.continuous.measurable.log.add_const 1)).aestronglyMeasurable
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gibbsMeasure V)
    (Filter.inter_mem (hh.isOpen.mem_nhds ht) hg_dom) hF_meas (hh.integrable_mul_log t ht) hF'_meas
    (.of_forall fun x s hs ↦ by simpa only [Real.norm_eq_abs] using hs.2 x)
    hg_int (.of_forall fun x s hs ↦ hdiff s hs.1 x)
  rw [integral_fokkerPlanck_mul_log_add_one_eq_neg_fisher hV hh ht hF'_int] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [hh.isOpen.mem_nhds ht] with s hs
  exact hh.toReal_klDiv hs

end Dissipation

section Examples

/-- Spatial gradient of the Gaussian translate density
`h t x = exp (κ ⟪e^{-κ t} a, x⟫ - (κ / 2) ‖e^{-κ t} a‖²)`. -/
private theorem gradient_gaussianTranslate (κ : ℝ) (a : E) (t : ℝ) (x : E) :
    ∇ (fun y : E ↦ Real.exp (κ * ⟪Real.exp (-κ * t) • a, y⟫ -
        (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2)) x =
      (Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2) * κ) •
        (Real.exp (-κ * t) • a) := by
  set u : E := Real.exp (-κ * t) • a
  set c : ℝ := (κ / 2) * ‖u‖ ^ 2
  have hfun : (fun y : E ↦ Real.exp (κ * ⟪u, y⟫ - c)) =
      fun y : E ↦ Real.exp (-c) * Real.exp (κ * ⟪u, y⟫) :=
    funext fun y ↦ by rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [hfun, gradient_const_mul, gradient_exp_inner, RCLike.conj_to_real, smul_smul]
  congr 1
  rw [sub_eq_add_neg, Real.exp_add]
  ring

omit [FiniteDimensional ℝ E] in
/-- Time derivative of the Gaussian translate density `h t x`. -/
private theorem hasDerivAt_gaussianTranslate_time (κ : ℝ) (a : E) (t : ℝ) (x : E) :
    HasDerivAt
      (fun s ↦ Real.exp (κ * ⟪Real.exp (-κ * s) • a, x⟫ -
        (κ / 2) * ‖Real.exp (-κ * s) • a‖ ^ 2))
      ((κ ^ 2 * ‖Real.exp (-κ * t) • a‖ ^ 2 - κ ^ 2 * ⟪Real.exp (-κ * t) • a, x⟫) *
        Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2)) t := by
  have he : HasDerivAt (fun s ↦ Real.exp (-κ * s)) (-κ * Real.exp (-κ * t)) t := by
    have h1 := (Real.hasDerivAt_exp (-κ * t)).comp t ((hasDerivAt_id t).const_mul (-κ))
    simpa only [Function.comp_def, id, mul_one, mul_comm] using h1
  have hinner : HasDerivAt (fun s ↦ κ * ⟪Real.exp (-κ * s) • a, x⟫)
      (κ * (-κ * Real.exp (-κ * t) * ⟪a, x⟫)) t := by
    have h1 : (fun s ↦ κ * ⟪Real.exp (-κ * s) • a, x⟫) =
        fun s ↦ κ * (Real.exp (-κ * s) * ⟪a, x⟫) := funext fun s ↦ by rw [real_inner_smul_left]
    rw [h1]
    exact (he.mul_const _).const_mul κ
  have hnorm : HasDerivAt (fun s ↦ (κ / 2) * ‖Real.exp (-κ * s) • a‖ ^ 2)
      ((κ / 2) * (2 * Real.exp (-κ * t) * (-κ * Real.exp (-κ * t)) * ‖a‖ ^ 2)) t := by
    have h2 : (fun s ↦ (κ / 2) * ‖Real.exp (-κ * s) • a‖ ^ 2) =
        fun s ↦ (κ / 2) * (Real.exp (-κ * s) ^ 2 * ‖a‖ ^ 2) := funext fun s ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
    rw [h2]
    simpa [mul_assoc] using ((he.pow 2).mul_const (‖a‖ ^ 2)).const_mul (κ / 2)
  have hexp : HasDerivAt
      (fun s ↦ Real.exp (κ * ⟪Real.exp (-κ * s) • a, x⟫ -
        (κ / 2) * ‖Real.exp (-κ * s) • a‖ ^ 2)) _ t :=
    (Real.hasDerivAt_exp _).comp t (hinner.sub hnorm)
  convert hexp using 1
  simp only [real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_pow]
  ring

/-- Fokker–Planck operator applied to the Gaussian translate density for `V x = (κ / 2) ‖x‖²`. -/
private theorem laplacian_sub_inner_gaussianTranslate (κ : ℝ) (a : E) (t : ℝ) (x : E) :
    let h : E → ℝ := fun y ↦
      Real.exp (κ * ⟪Real.exp (-κ * t) • a, y⟫ - (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2)
    Δ h x - ⟪∇ (fun y : E ↦ (κ / 2) * ‖y‖ ^ 2) x, ∇ h x⟫ =
      (κ ^ 2 * ‖Real.exp (-κ * t) • a‖ ^ 2 - κ ^ 2 * ⟪Real.exp (-κ * t) • a, x⟫) * h x := by
  intro h
  set u : E := Real.exp (-κ * t) • a
  set c : ℝ := (κ / 2) * ‖u‖ ^ 2
  have hgradV : ∇ (fun y : E ↦ (κ / 2) * ‖y‖ ^ 2) x = κ • x := by
    simpa using gradient_mul_norm_sq_add κ (0 : ℝ) x
  have hfun : h = Real.exp (-c) • fun y : E ↦ Real.exp (κ * ⟪u, y⟫) :=
    funext fun y ↦ by
      dsimp only [h, u, c]
      rw [Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, Real.exp_add, mul_comm]
  have hΔh : Δ h x = h x * κ ^ 2 * ‖u‖ ^ 2 := by
    rw [hfun, InnerProductSpace.laplacian_smul _ ((contDiff_exp_inner κ u).contDiffAt.of_le
      (by simp)), laplacian_exp_inner]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hcomm : ⟪x, u⟫ = ⟪u, x⟫ := real_inner_comm _ _
  rw [hΔh, hgradV, gradient_gaussianTranslate, real_inner_smul_left, real_inner_smul_right, hcomm]
  dsimp only [h, u]
  ring

omit [FiniteDimensional ℝ E] in
/-- Uniform bound `|α ⟪u, x⟫ - β ‖u‖²| ≤ (α M + β M²) (1 + ‖x‖)` when `‖u‖ ≤ M` and `0 ≤ α, β`. -/
private theorem abs_mul_inner_sub_mul_norm_sq_le {α β M : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hM : 0 ≤ M) {u : E} (hu : ‖u‖ ≤ M) (x : E) :
    |α * ⟪u, x⟫ - β * ‖u‖ ^ 2| ≤ (α * M + β * M ^ 2) * (1 + ‖x‖) := by
  have h1 : |α * ⟪u, x⟫| ≤ α * M * ‖x‖ := by
    rw [abs_mul, abs_of_nonneg hα, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg x))) hα
  have h2 : |β * ‖u‖ ^ 2| ≤ β * M ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM).2 hu) hβ
  have hαM : 0 ≤ α * M := mul_nonneg hα hM
  have hβM : 0 ≤ β * M ^ 2 := by positivity
  refine (abs_sub _ _).trans ?_
  nlinarith [norm_nonneg x]

omit [FiniteDimensional ℝ E] in
/-- Pointwise bounds on the Gaussian translate density, its logarithm, and `|log h + 1|` when
`‖e^{-κ s} a‖ ≤ M`. -/
private theorem gaussianTranslate_bounds {κ M : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M) {a : E} {s : ℝ}
    (hs : ‖Real.exp (-κ * s) • a‖ ≤ M) (x : E) :
    let h := Real.exp (κ * ⟪Real.exp (-κ * s) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * s) • a‖ ^ 2)
    h ≤ Real.exp (κ * M ^ 2) * Real.exp ((κ / 4) * ‖x‖ ^ 2) ∧
      |Real.log h| ≤ (κ * M + (κ / 2) * M ^ 2) * (1 + ‖x‖) ∧
      |Real.log h + 1| ≤ (κ * M + (κ / 2) * M ^ 2 + 1) * (1 + ‖x‖) := by
  intro h
  have hlog : |Real.log h| ≤ (κ * M + (κ / 2) * M ^ 2) * (1 + ‖x‖) := by
    dsimp only [h]
    rw [Real.log_exp]
    exact abs_mul_inner_sub_mul_norm_sq_le hκ.le (by positivity) hM hs x
  refine ⟨?_, hlog, ?_⟩
  · dsimp only [h]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hcs : ⟪Real.exp (-κ * s) • a, x⟫ ≤ M * ‖x‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg x))
    nlinarith [sq_nonneg (‖x‖ - 2 * M), sq_nonneg ‖Real.exp (-κ * s) • a‖]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith [hlog, norm_nonneg x]

omit [FiniteDimensional ℝ E] in
/-- The quadratic potential `x ↦ (κ / 2) * ‖x‖ ^ 2` is `κ`-strongly convex on `univ`. -/
private theorem strongConvexOn_half_mul_norm_sq (κ : ℝ) :
    StrongConvexOn univ κ fun x : E ↦ (κ / 2) * ‖x‖ ^ 2 :=
  strongConvexOn_iff_convex.2 (by simpa using convexOn_const (0 : ℝ) convex_univ)

variable [MeasureSpace E]

/-- The stationary density `h t x = 1` is a classical Fokker–Planck flow on any open set `I` for
any potential `V` with `exp (-V)` integrable against a nonzero measure `volume`. -/
theorem isClassicalFokkerPlanckFlow_const_one [NeZero (volume : Measure E)] {V : E → ℝ}
    (hZ : Integrable fun x ↦ Real.exp (-V x)) {I : Set ℝ} (hI : IsOpen I) :
    IsClassicalFokkerPlanckFlow V (fun _ _ ↦ 1) I := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  refine ⟨hI, contDiffOn_const, fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ by simp,
    fun t _ _ ↦ by simpa using hasDerivAt_const t (1 : ℝ), fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ ⟨0, integrable_zero _ _ _, .of_forall fun _ _ ↦ by simp⟩⟩

variable [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Local integrable domination of `|(Δ h - ⟪∇ V, ∇ h⟫) (log h + 1)|` for the Gaussian translate
flow. -/
private theorem dominated_gaussianTranslate {κ : ℝ} (hκ : 0 < κ) (a : E) (t : ℝ) :
    let V : E → ℝ := fun x ↦ (κ / 2) * ‖x‖ ^ 2
    let h : ℝ → E → ℝ := fun s x ↦
      Real.exp (κ * ⟪Real.exp (-κ * s) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * s) • a‖ ^ 2)
    ∃ g : E → ℝ, Integrable g (gibbsMeasure V) ∧ ∀ᶠ s in 𝓝 t, ∀ x,
      |(Δ (h s) x - ⟪∇ V x, ∇ (h s) x⟫) * (Real.log (h s x) + 1)| ≤ g x := by
  intro V h
  let M : ℝ := Real.exp (κ * (|t| + 1)) * ‖a‖
  have hM : 0 ≤ M := by positivity
  let C : ℝ := Real.exp (κ * M ^ 2) * (κ ^ 2 * M + κ ^ 2 * M ^ 2) *
    (κ * M + (κ / 2) * M ^ 2 + 1)
  let g : E → ℝ := fun x ↦ C * ((1 + ‖x‖) ^ 2 * Real.exp ((κ / 4) * ‖x‖ ^ 2))
  have hg_int : Integrable g (gibbsMeasure V) :=
    ((strongConvexOn_half_mul_norm_sq κ)
      |>.integrable_one_add_norm_pow_mul_exp_mul_sq_norm_gibbsMeasure
      (by linarith) 2).const_mul C
  refine ⟨g, hg_int, ?_⟩
  filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs x
  have hMs : ‖Real.exp (-κ * s) • a‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg a)
    have hdist : |s - t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hs
    nlinarith [abs_lt.1 hdist, neg_le_abs t]
  rw [laplacian_sub_inner_gaussianTranslate κ a s x, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  obtain ⟨hhb, -, hlogb⟩ := gaussianTranslate_bounds hκ hM hMs x
  have hcoeff :
      |κ ^ 2 * ‖Real.exp (-κ * s) • a‖ ^ 2 - κ ^ 2 * ⟪Real.exp (-κ * s) • a, x⟫| ≤
        (κ ^ 2 * M + κ ^ 2 * M ^ 2) * (1 + ‖x‖) := by
    rw [abs_sub_comm]
    exact abs_mul_inner_sub_mul_norm_sq_le (sq_nonneg κ) (sq_nonneg κ) hM hMs x
  calc |κ ^ 2 * ‖Real.exp (-κ * s) • a‖ ^ 2 - κ ^ 2 * ⟪Real.exp (-κ * s) • a, x⟫| *
        h s x * |Real.log (h s x) + 1|
      ≤ ((κ ^ 2 * M + κ ^ 2 * M ^ 2) * (1 + ‖x‖)) *
          (Real.exp (κ * M ^ 2) * Real.exp ((κ / 4) * ‖x‖ ^ 2)) *
          ((κ * M + (κ / 2) * M ^ 2 + 1) * (1 + ‖x‖)) :=
        mul_le_mul (mul_le_mul hcoeff hhb (Real.exp_pos _).le (by positivity))
          hlogb (abs_nonneg _) (by positivity)
    _ = g x := by dsimp only [g, C]; ring

/-- Integrability of `h log h` for the Gaussian translate flow at a fixed time `t`. -/
private theorem integrable_gaussianTranslate_mul_log {κ : ℝ} (hκ : 0 < κ) (a : E) (t : ℝ) :
    let h : E → ℝ := fun x ↦
      Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2)
    Integrable (fun x ↦ h x * Real.log (h x)) (gibbsMeasure fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) := by
  intro h
  set M := ‖Real.exp (-κ * t) • a‖
  refine (((strongConvexOn_half_mul_norm_sq κ)
    |>.integrable_one_add_norm_pow_mul_exp_mul_sq_norm_gibbsMeasure (c := κ / 4)
    (by linarith) 1).const_mul
    (Real.exp (κ * M ^ 2) * (κ * M + (κ / 2) * M ^ 2))).mono'
    (Real.continuous_mul_log.comp (by fun_prop : Continuous h)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
  obtain ⟨h1, h2, -⟩ := gaussianTranslate_bounds hκ (norm_nonneg _) (a := a) (s := t) le_rfl x
  calc h x * |Real.log (h x)|
      ≤ (Real.exp (κ * M ^ 2) * Real.exp ((κ / 4) * ‖x‖ ^ 2)) *
          ((κ * M + (κ / 2) * M ^ 2) * (1 + ‖x‖)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = Real.exp (κ * M ^ 2) * (κ * M + (κ / 2) * M ^ 2) *
          ((1 + ‖x‖) * Real.exp ((κ / 4) * ‖x‖ ^ 2)) := by ring

/-- Integrability of `‖∇ h‖ |log h + 1|` for the Gaussian translate flow at a fixed time `t`. -/
private theorem integrable_gaussianTranslate_flux {κ : ℝ} (hκ : 0 < κ) (a : E) (t : ℝ) :
    let h : E → ℝ := fun x ↦
      Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2)
    Integrable (fun x ↦ ‖∇ h x‖ * |Real.log (h x) + 1|)
      (gibbsMeasure fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) := by
  intro h
  set M := ‖Real.exp (-κ * t) • a‖
  refine (((strongConvexOn_half_mul_norm_sq κ)
    |>.integrable_one_add_norm_pow_mul_exp_mul_sq_norm_gibbsMeasure (c := κ / 4)
    (by linarith) 1).const_mul
    (Real.exp (κ * M ^ 2) * (κ * M) * (κ * M + (κ / 2) * M ^ 2 + 1))).mono' ?_
    (.of_forall fun x ↦ ?_)
  · have hcont : (fun x : E ↦ ‖∇ h x‖ * |Real.log (h x) + 1|) =
        fun x : E ↦ ‖(h x * κ) • (Real.exp (-κ * t) • a)‖ *
          |κ * ⟪Real.exp (-κ * t) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2 + 1| :=
      funext fun x ↦ by rw [gradient_gaussianTranslate, Real.log_exp]
    rw [hcont]; dsimp only [h]; exact (by fun_prop : Continuous _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)),
      gradient_gaussianTranslate, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) hκ), pow_one]
    obtain ⟨h1, -, hlog⟩ := gaussianTranslate_bounds hκ (norm_nonneg _) (a := a) (s := t) le_rfl x
    calc h x * κ * M * |Real.log (h x) + 1|
        ≤ (Real.exp (κ * M ^ 2) * Real.exp ((κ / 4) * ‖x‖ ^ 2) * κ * M) *
            ((κ * M + (κ / 2) * M ^ 2 + 1) * (1 + ‖x‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hκ.le)
            (norm_nonneg _)) hlog (abs_nonneg _) (by positivity)
      _ = Real.exp (κ * M ^ 2) * (κ * M) * (κ * M + (κ / 2) * M ^ 2 + 1) *
            ((1 + ‖x‖) * Real.exp ((κ / 4) * ‖x‖ ^ 2)) := by ring

/-- Integrability of `‖∇ h‖² / h` for the Gaussian translate flow at a fixed time `t`. -/
private theorem integrable_gaussianTranslate_fisher {κ : ℝ} (hκ : 0 < κ) (a : E) (t : ℝ) :
    let h : E → ℝ := fun x ↦
      Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2)
    Integrable (fun x ↦ ‖∇ h x‖ ^ 2 / h x) (gibbsMeasure fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) := by
  intro h
  set M := ‖Real.exp (-κ * t) • a‖
  refine (((strongConvexOn_half_mul_norm_sq κ).integrable_exp_mul_sq_norm_gibbsMeasure
    (c := κ / 4) (by linarith)).const_mul
    (Real.exp (κ * M ^ 2) * (κ * M) ^ 2)).mono' ?_ (.of_forall fun x ↦ ?_)
  · have hcont : (fun x : E ↦ ‖∇ h x‖ ^ 2 / h x) =
        fun x : E ↦ ‖(h x * κ) • (Real.exp (-κ * t) • a)‖ ^ 2 / h x :=
      funext fun x ↦ by rw [gradient_gaussianTranslate]
    rw [hcont]
    have hne : ∀ x : E, h x ≠ 0 := fun x ↦ (Real.exp_pos _).ne'
    dsimp only [h]; exact (by fun_prop (disch := assumption) : Continuous _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.exp_pos _).le),
      gradient_gaussianTranslate, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) hκ)]
    have hsimp : (h x * κ * M) ^ 2 / h x = h x * (κ * M) ^ 2 := by
      have hpos : h x ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    rw [hsimp]
    have h1 := (gaussianTranslate_bounds hκ (norm_nonneg _) (a := a) (s := t) le_rfl x).1
    calc h x * (κ * M) ^ 2
        ≤ Real.exp (κ * M ^ 2) * Real.exp ((κ / 4) * ‖x‖ ^ 2) * (κ * M) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = Real.exp (κ * M ^ 2) * (κ * M) ^ 2 * Real.exp ((κ / 4) * ‖x‖ ^ 2) := by ring

/-- **The Gaussian translate flow** for the quadratic potential `V x = (κ / 2) ‖x‖²` (`κ > 0`):
for every `a : E`, the family `h t x = exp (κ ⟪e^{-κ t} a, x⟫ - (κ / 2) ‖e^{-κ t} a‖²)` of
densities of `N(e^{-κ t} a, κ⁻¹ I)` against `N(0, κ⁻¹ I)` is a classical Fokker–Planck flow on
`ℝ`. -/
theorem isClassicalFokkerPlanckFlow_gaussianTranslate {κ : ℝ} (hκ : 0 < κ) (a : E) :
    IsClassicalFokkerPlanckFlow (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2)
      (fun t x ↦ Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ -
        (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2)) univ := by
  let V : E → ℝ := fun x ↦ (κ / 2) * ‖x‖ ^ 2
  let h : ℝ → E → ℝ := fun t x ↦
    Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ - (κ / 2) * ‖Real.exp (-κ * t) • a‖ ^ 2)
  have hZpos : 0 < ∫ y, Real.exp (-V y) :=
    integral_exp_pos ((strongConvexOn_half_mul_norm_sq κ).integrable_exp_neg hκ volume)
  refine ⟨isOpen_univ, ?_, fun _ _ _ ↦ Real.exp_pos _, fun t _ ↦ ?_, fun t _ x ↦ ?_,
    fun t _ ↦ integrable_gaussianTranslate_mul_log hκ a t,
    fun t _ ↦ integrable_gaussianTranslate_flux hκ a t,
    fun t _ ↦ integrable_gaussianTranslate_fisher hκ a t,
    fun t _ ↦ dominated_gaussianTranslate hκ a t⟩
  · have h1 : ContDiff ℝ 2 fun p : ℝ × E ↦ Real.exp (-κ * p.1) • a := by fun_prop
    have h2 : ContDiff ℝ 2 fun p : ℝ × E ↦ ⟪Real.exp (-κ * p.1) • a, p.2⟫ :=
      h1.inner ℝ contDiff_snd
    have h3 : ContDiff ℝ 2 fun p : ℝ × E ↦ ‖Real.exp (-κ * p.1) • a‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using h1.inner ℝ h1
    exact ((contDiff_const.mul h2).sub (contDiff_const.mul h3)).exp.contDiffOn
  · rw [integral_gibbsMeasure]
    have heq : (fun x ↦ (Real.exp (-V x) / ∫ y, Real.exp (-V y)) • h t x) =
        fun x ↦ (∫ y, Real.exp (-V y))⁻¹ * Real.exp (-V (x - Real.exp (-κ * t) • a)) := by
      funext x
      rw [smul_eq_mul, div_eq_mul_inv, mul_right_comm, mul_comm _ (∫ y, Real.exp (-V y))⁻¹,
        ← Real.exp_add]
      congr 2
      simp only [V, norm_sub_sq_real, real_inner_comm x]
      ring
    rw [heq, integral_const_mul, integral_sub_right_eq_self (fun x ↦ Real.exp (-V x)),
      inv_mul_cancel₀ hZpos.ne']
  · rw [laplacian_sub_inner_gaussianTranslate κ a t x]
    exact hasDerivAt_gaussianTranslate_time κ a t x

end Examples

end TauCeti
