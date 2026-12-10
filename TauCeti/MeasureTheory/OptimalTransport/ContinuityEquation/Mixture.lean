/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Analysis.Calculus.FDeriv.Integrable
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.Probability.Kernel.Finite

/-!
# Mixtures of solutions of the continuity equation, marginal velocities and flow matching

Let `ρ` be a measure on a parameter space `Z`, and for each `z : Z` let `μ z : ℝ → Measure E` be a
curve of measures moving with its own velocity field `u z : ℝ → E → E`. The *mixture* of the
curves at time `t` is the measure `∫ μ z t dρ(z)`, that is `ρ.bind (μ · t)`
(`TauCeti.mixture`). A *marginal velocity* is a single field `w : ℝ → E → E` whose flux against
the mixture is the mixture of the conditional fluxes: for almost every time `t` and every
measurable set `s`,
`∫ x in s, w t x ∂(mixture ρ μ t) = ∫ z, ∫ x in s, u z t x ∂(μ z t) ∂ρ`
(`TauCeti.IsMarginalVelocity`). When every `μ z t` has a density `p_t(· | z)` with respect to a
common reference measure, this says that, for almost every `t`,
`w t x = ∫ u z t x p_t(x | z) dρ(z) / ∫ p_t(x | z) dρ(z)` for almost every `x` (for the reference
measure) at which the denominator is positive and finite: the marginal velocity is determined
almost everywhere, as the average of the conditional velocities weighted by the conditional
densities. In generative modelling the
curves `μ z` are the conditional probability paths of flow matching and `w` is the velocity field
that a network is trained to regress.

The standing hypotheses on the family are that `(z, t) ↦ μ z t` and `(z, t, x) ↦ u z t x` are
measurable and that the masses `μ z t univ` and the conditional speeds `∫ ‖u z t‖ d(μ z t)` are
integrable against `ρ ⊗ dt` on `Z × (a, b)`.

At a fixed time `t`, on the finite measure `Λ = ρ ⊗ μ (·) t` on `Z × E`, the defining identity
says that `w t` evaluated at the position is the conditional expectation of the conditional
velocity given the position. This is what drives the results below: Jensen's inequality for the
conditional expectation bounds the action of `w`, the space derivative of a test function,
being a bounded function of the position, comes out of the conditional expectation, and
Pythagoras for the conditional expectation splits the mean squared distance from a field `v` to
the conditional velocities. The last is the *conditional flow-matching identity*: in an inner
product space, for every measurable `v`,
`∫ ∫_a^b ∫ ‖v t - u z t‖² d(μ z t) dt dρ(z)
  = ∫_a^b ∫ ‖v t - w t‖² d(mixture ρ μ t) dt + ∫ ∫_a^b ∫ ‖w t - u z t‖² d(μ z t) dt dρ(z)`
in `[0, ∞]`. The left side is the conditional flow-matching objective of `v`, which involves only
the conditional paths and their velocities; the first term on the right is the flow-matching
objective of `v`, its mean squared distance to the marginal velocity; the last term does not
depend on `v`. So the marginal velocity minimizes the conditional objective and, when its objective
is finite, the minimizers are the fields equal to it almost everywhere.

## Main definitions

* `TauCeti.mixture ρ μ t`: the mixture `ρ.bind (μ · t)` of the curves `μ z` at time `t`.
* `TauCeti.IsMarginalVelocity ρ μ u w a b`: `w` is a marginal velocity on `(a, b)` of the curves
  `μ z` with conditional velocities `u z`.

## Main results

* `TauCeti.IsMarginalVelocity.congr`: a measurable field that agrees with a marginal velocity
  almost everywhere for the mixture, at almost every time, is again a marginal velocity.
* `TauCeti.IsMarginalVelocity.ae_eq`: conversely two marginal velocities agree in this sense.
* `TauCeti.IsMarginalVelocity.lintegral_lintegral_eNorm_rpow_le`: the `p`-action of a marginal
  velocity is at most the expected `p`-action of the conditional velocities, for every `p ≥ 1`.
* `TauCeti.IsMarginalVelocity.ae_integrable`,
  `TauCeti.IsMarginalVelocity.ae_lintegral_eNorm_rpow_le` and
  `TauCeti.IsMarginalVelocity.ae_integral_fderiv_eq`: at almost every time, a marginal velocity is
  integrable against the mixture, its `p`-action is at most that of the conditional velocities,
  and it may replace them in the integrand of the continuity equation.
* `TauCeti.IsMarginalVelocity.isContinuityEquation_mixture`: **the mixture theorem**. If almost
  every curve `μ z` solves the continuity equation with its field `u z`, then the mixture solves
  the continuity equation with every marginal velocity.
* `TauCeti.isMarginalVelocity_dirac`: for a single curve, its own field is a marginal velocity.
* `TauCeti.IsMarginalVelocity.lintegral_eNorm_sub_sq`: **the conditional flow-matching
  identity**.
* `TauCeti.IsMarginalVelocity.lintegral_eNorm_sub_sq_le` and
  `TauCeti.IsMarginalVelocity.lintegral_eNorm_sub_sq_eq_iff`: a marginal velocity minimizes the
  conditional flow-matching objective and, when its objective is finite, the minimizers are the
  fields that agree with it almost everywhere for the mixture, at almost every time.

## References

* Y. Lipman, R. T. Q. Chen, H. Ben-Hamu, M. Nickel and M. Le, *Flow Matching for Generative
  Modeling*, ICLR 2023, Theorem 1 with equations (6) and (8), and Theorem 2 with equation (9),
  for everywhere positive densities.
* L. Ambrosio, N. Gigli and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, Birkhäuser, 2nd ed. 2008, §8.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti

section Mixture

variable {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E] {ρ : Measure Z}
  {μ : Z → ℝ → Measure E} {t : ℝ}

/-- The mixture at time `t` of the curves of measures `μ z`, with mixing measure `ρ`: the measure
`s ↦ ∫⁻ z, μ z t s ∂ρ` (`TauCeti.mixture_apply`). -/
noncomputable def mixture (ρ : Measure Z) (μ : Z → ℝ → Measure E) (t : ℝ) : Measure E :=
  ρ.bind fun z ↦ μ z t

theorem mixture_def : mixture ρ μ t = ρ.bind fun z ↦ μ z t := (rfl)

@[simp]
theorem mixture_apply (hμ : AEMeasurable (fun z ↦ μ z t) ρ) {s : Set E} (hs : MeasurableSet s) :
    mixture ρ μ t s = ∫⁻ z, μ z t s ∂ρ :=
  Measure.bind_apply hs hμ

theorem lintegral_mixture (hμ : AEMeasurable (fun z ↦ μ z t) ρ) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f (mixture ρ μ t)) :
    ∫⁻ x, f x ∂mixture ρ μ t = ∫⁻ z, ∫⁻ x, f x ∂μ z t ∂ρ :=
  Measure.lintegral_bind hμ hf

/-- The mixture of a jointly measurable family of curves is a measurable curve of measures. -/
theorem measurable_mixture [SFinite ρ] (hμ : Measurable (uncurry μ)) :
    Measurable (mixture ρ μ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h (t : ℝ) : mixture ρ μ t s = ∫⁻ z, μ z t s ∂ρ :=
    mixture_apply (hμ.comp measurable_prodMk_right).aemeasurable hs
  simp_rw [h]
  exact ((Measure.measurable_coe hs).comp hμ).lintegral_prod_left'

/-- The mixture of the curves against a Dirac mass at `z` is the curve `μ z`. -/
@[simp]
theorem mixture_dirac (hμ : ∀ t, Measurable fun z ↦ μ z t) (z : Z) :
    mixture (Measure.dirac z) μ = μ z :=
  funext fun t ↦ Measure.dirac_bind (hμ t) z

end Mixture

section MarginalVelocity

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {ρ : Measure Z} {μ : Z → ℝ → Measure E} {u : Z → ℝ → E → E}
  {w w' : ℝ → E → E} {a b : ℝ}

/-- `w` is a *marginal velocity* on the time interval `(a, b)` of the curves of measures `μ z`
with conditional velocity fields `u z`, mixed by `ρ`: it is jointly measurable and, for almost every
`t ∈ (a, b)`, the flux `w t • mixture ρ μ t` is the `ρ`-mixture of the conditional fluxes
`u z t • μ z t`, that is `∫ x in s, w t x ∂(mixture ρ μ t) = ∫ z, ∫ x in s, u z t x ∂(μ z t) ∂ρ`
for every measurable set `s`. When the curves have densities `p_t(· | z)` with respect to a common
reference measure, the identity says `w t x ∫ p_t(x | z) dρ(z) = ∫ u z t x p_t(x | z) dρ(z)` for
almost every `x`: the marginal velocity is the density-weighted average of the conditional ones. -/
structure IsMarginalVelocity (ρ : Measure Z) (μ : Z → ℝ → Measure E) (u : Z → ℝ → E → E)
    (w : ℝ → E → E) (a b : ℝ) : Prop where
  /-- The marginal velocity is jointly measurable in time and space. -/
  measurable : Measurable (uncurry w)
  /-- At almost every time, the marginal flux is the mixture of the conditional fluxes. -/
  setIntegral_eq : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ s : Set E, MeasurableSet s →
    ∫ x in s, w t x ∂mixture ρ μ t = ∫ z, ∫ x in s, u z t x ∂μ z t ∂ρ

/-- A measurable field which agrees with a marginal velocity `mixture ρ μ t`-almost everywhere, for
almost every time `t ∈ (a, b)`, is again a marginal velocity. -/
theorem IsMarginalVelocity.congr (hw : IsMarginalVelocity ρ μ u w a b)
    (hw' : Measurable (uncurry w'))
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), w t =ᵐ[mixture ρ μ t] w' t) :
    IsMarginalVelocity ρ μ u w' a b where
  measurable := hw'
  setIntegral_eq := by
    filter_upwards [hw.setIntegral_eq, h] with t ht hwt s hs
    exact (integral_congr_ae (ae_restrict_of_ae hwt.symm)).trans (ht s hs)

/-- **A single curve.** If the mixing measure is the Dirac mass at `z`, the field `u z` of the
curve `μ z` is a marginal velocity. -/
theorem isMarginalVelocity_dirac [CompleteSpace E] [MeasurableSingletonClass Z]
    (hμ : ∀ t, Measurable fun z ↦ μ z t) (z : Z) (hu : Measurable (uncurry (u z))) :
    IsMarginalVelocity (Measure.dirac z) μ u (u z) a b where
  measurable := hu
  setIntegral_eq := .of_forall fun t s _ ↦ by rw [mixture_dirac hμ, integral_dirac]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The total masses of a jointly measurable family of curves are a measurable function of
`(z, t)`. -/
private lemma measurable_measure_univ (hμ : Measurable (uncurry μ)) :
    Measurable fun q : Z × ℝ ↦ μ q.1 q.2 univ :=
  (Measure.measurable_coe .univ).comp hμ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Under the integrability of the masses, `μ z t` is finite for `ρ ⊗ dt`-almost every `(z, t)`. -/
private lemma ae_measure_univ_ne_top (hμ : Measurable (uncurry μ))
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞) :
    ∀ᵐ q ∂ρ.prod (volume.restrict (Ioo a b)), μ q.1 q.2 univ ≠ ∞ :=
  (ae_lt_top (measurable_measure_univ hμ) ((lintegral_prod _
    (measurable_measure_univ hμ).aemeasurable).trans_lt hmass).ne).mono fun _ h ↦ h.ne

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Integrating a jointly measurable function of `(z, t, x)` against the curves gives an almost
everywhere measurable function of `(z, t)`, under the integrability of the masses. -/
private lemma aemeasurable_lintegral_slice (hμ : Measurable (uncurry μ))
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞) {g : Z × ℝ × E → ℝ≥0∞}
    (hg : Measurable g) :
    AEMeasurable (fun q : Z × ℝ ↦ ∫⁻ x, g (q.1, q.2, x) ∂μ q.1 q.2)
      (ρ.prod (volume.restrict (Ioo a b))) :=
  Measurable.aemeasurable_lintegral_measure (μ := uncurry μ) (f := fun q x ↦ g (q.1, q.2, x))
    (hg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) hμ
    (ae_measure_univ_ne_top hμ hmass)

variable [FiniteDimensional ℝ E] [BorelSpace E] [SFinite ρ]

/-! ### A single time

At a fixed time the curves give a family `κ : Z → Measure E`, and the mixture is `ρ.bind κ`. The
identity defining a marginal velocity identifies the velocity, read at the position, with the
conditional expectation of the conditional velocity given the position, for the measure
`ρ ⊗ κ` on `Z × E`. -/

/-- Conditional velocities with finite expected speed are integrable for `ρ ⊗ η`. -/
private lemma integrable_uncurry_compProd (η : Kernel Z E) [IsSFiniteKernel η] {U : Z → E → E}
    (hU : Measurable (uncurry U)) (hint : ∫⁻ z, ∫⁻ x, ‖U z x‖ₑ ∂η z ∂ρ < ∞) :
    Integrable (uncurry U) (ρ ⊗ₘ η) :=
  ⟨hU.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, Measure.lintegral_compProd hU.eNorm]; exact hint⟩

/-- At a fixed time `t`, for a kernel `η` with finite values: a field `w` with the fluxes of the
conditional velocities `U` is, read at the position, the conditional expectation of `U` given the
time and the position `(t, x)`, for the finite measure `ρ ⊗ η` on `Z × E`. The conditional
expectation is written `v ∘ G` with `v` measurable, and `v (t, ·)` is integrable against the
mixture. -/
private lemma exists_condExp_eq_comp (η : Kernel Z E) [IsSFiniteKernel η]
    [IsFiniteMeasure (ρ ⊗ₘ η)] {U : Z → E → E} (hU : Measurable (uncurry U))
    (hint : ∫⁻ z, ∫⁻ x, ‖U z x‖ₑ ∂η z ∂ρ < ∞) {w : E → E} (hw : Measurable w)
    (hset : ∀ s, MeasurableSet s → ∫ x in s, w x ∂ρ.bind η = ∫ z, ∫ x in s, U z x ∂η z ∂ρ)
    (t : ℝ) :
    ∃ v : ℝ × E → E, Measurable v ∧
      (ρ ⊗ₘ η)[uncurry U | MeasurableSpace.comap (fun q : Z × E ↦ (t, q.2)) inferInstance] =
        v ∘ (fun q : Z × E ↦ (t, q.2)) ∧ Integrable (fun x ↦ v (t, x)) (ρ.bind η) ∧
      w =ᵐ[ρ.bind η] fun x ↦ v (t, x) := by
  set Λ := ρ ⊗ₘ η
  have hν : ρ.bind η = Λ.map Prod.snd := (Measure.snd_compProd ρ η).symm
  have : IsFiniteMeasure (ρ.bind η) := by rw [hν]; infer_instance
  set G : Z × E → ℝ × E := fun q ↦ (t, q.2)
  have hG : Measurable G := measurable_const.prodMk measurable_snd
  have hm : MeasurableSpace.comap G inferInstance ≤ _ := hG.comap_le
  have hWint : Integrable (uncurry U) Λ := integrable_uncurry_compProd η hU hint
  obtain ⟨v, hv, hcv⟩ := (stronglyMeasurable_condExp (μ := Λ) (f := uncurry U)
    (m := MeasurableSpace.comap G inferInstance)).exists_eq_measurable_comp
  have hvt : Measurable fun x ↦ v (t, x) := hv.measurable.comp measurable_prodMk_left
  have hvint : Integrable (fun x ↦ v (t, x)) (ρ.bind η) := by
    rw [hν]
    exact (integrable_map_measure hvt.aestronglyMeasurable measurable_snd.aemeasurable).2
      (hcv ▸ integrable_condExp)
  refine ⟨v, hv.measurable, hcv, hvint, ?_⟩
  -- `v (t, ·)` has the fluxes of `w`, so it is a version of `w`
  refine ae_eq_of_forall_setIntegral_eq_of_integrableOn_right hw.aestronglyMeasurable
    (fun s _ _ ↦ hvint.integrableOn) fun s hs _ ↦ ?_
  have hsG : MeasurableSet[MeasurableSpace.comap G inferInstance] (Prod.snd ⁻¹' s) :=
    ⟨univ ×ˢ s, MeasurableSet.univ.prod hs, by ext; simp [G]⟩
  rw [hset s hs, hν, setIntegral_map hs hvt.aestronglyMeasurable measurable_snd.aemeasurable]
  calc ∫ z, ∫ x in s, U z x ∂η z ∂ρ = ∫ q in Prod.snd ⁻¹' s, uncurry U q ∂Λ := by
        rw [← integral_indicator (measurable_snd hs),
          Measure.integral_compProd (hWint.indicator (measurable_snd hs))]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [← integral_indicator hs]
        -- `(z, x) ∈ Prod.snd ⁻¹' s` unfolds to `x ∈ s`, so the two indicators agree pointwise
        congr with x
    _ = ∫ q in Prod.snd ⁻¹' s, (Λ[uncurry U | MeasurableSpace.comap G inferInstance]) q ∂Λ :=
        (setIntegral_condExp hm hWint hsG).symm
    _ = ∫ q in Prod.snd ⁻¹' s, v (t, q.2) ∂Λ := by rw [hcv]; rfl

/-- At a fixed time, for a kernel `η` with finite values: a field `w` with the fluxes of the
conditional velocities `U` is integrable against the mixture, its `p`-action is at most that of
`U`, and it may replace `U` in the integrand of the continuity equation, mixed over `ρ`. -/
private lemma slice_of_kernel (η : Kernel Z E) [∀ z, IsFiniteMeasure (η z)]
    (hmass : ∫⁻ z, η z univ ∂ρ < ∞) {U : Z → E → E} (hU : Measurable (uncurry U))
    (hint : ∫⁻ z, ∫⁻ x, ‖U z x‖ₑ ∂η z ∂ρ < ∞) {w : E → E} (hw : Measurable w)
    (hset : ∀ s, MeasurableSet s → ∫ x in s, w x ∂ρ.bind η = ∫ z, ∫ x in s, U z x ∂η z ∂ρ)
    (t : ℝ) :
    Integrable w (ρ.bind η) ∧
      (∀ p : ℝ, 1 ≤ p → ∫⁻ x, ‖w x‖ₑ ^ p ∂ρ.bind η ≤ ∫⁻ z, ∫⁻ x, ‖U z x‖ₑ ^ p ∂η z ∂ρ) ∧
      ∀ ⦃φ : ℝ × E → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, fderiv ℝ φ (t, x) (1, w x) ∂ρ.bind η =
          ∫ z, ∫ x, fderiv ℝ φ (t, x) (1, U z x) ∂η z ∂ρ := by
  have : IsSFiniteKernel η := η.isSFiniteKernel_of_isFiniteMeasure
  set Λ := ρ ⊗ₘ η
  have : IsFiniteMeasure Λ := ⟨by rw [Measure.compProd_apply .univ]; simpa using hmass⟩
  have hν : ρ.bind η = Λ.map Prod.snd := (Measure.snd_compProd ρ η).symm
  set G : Z × E → ℝ × E := fun q ↦ (t, q.2)
  have hG : Measurable G := measurable_const.prodMk measurable_snd
  have hWint : Integrable (uncurry U) Λ := integrable_uncurry_compProd η hU hint
  obtain ⟨v, hv, hcv, hvint, hae⟩ := exists_condExp_eq_comp η hU hint hw hset t
  have hvt : Measurable fun x ↦ v (t, x) := hv.comp measurable_prodMk_left
  have hcint : Integrable (v ∘ G) Λ := hcv ▸ integrable_condExp
  refine ⟨hvint.congr hae.symm, fun p hp ↦ ?_, fun φ hφ hφc ↦ ?_⟩
  -- Jensen's inequality for the conditional expectation
  · calc ∫⁻ x, ‖w x‖ₑ ^ p ∂ρ.bind η = ∫⁻ x, ‖v (t, x)‖ₑ ^ p ∂ρ.bind η :=
          lintegral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
      _ = ∫⁻ q, ‖(Λ[uncurry U | MeasurableSpace.comap G inferInstance]) q‖ₑ ^ p ∂Λ := by
          rw [hν, lintegral_map (hvt.eNorm.pow_const p) measurable_snd, hcv]; rfl
      _ ≤ ∫⁻ q, ‖uncurry U q‖ₑ ^ p ∂Λ := MeasureTheory.lintegral_enorm_condExp_rpow_le _ hp
      _ = _ := Measure.lintegral_compProd (hU.eNorm.pow_const p)
  -- the space derivative of `φ` is a function of `G`, which pulls out of the expectation
  · have hF : Measurable fun x ↦ fderiv ℝ φ (t, x) (1, v (t, x)) :=
      (measurable_fderiv_apply ℝ φ).comp
        ((measurable_const.prodMk measurable_id).prodMk (measurable_const.prodMk hvt))
    calc ∫ x, fderiv ℝ φ (t, x) (1, w x) ∂ρ.bind η
        = ∫ x, fderiv ℝ φ (t, x) (1, v (t, x)) ∂ρ.bind η :=
          integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
      _ = ∫ q, fderiv ℝ φ (G q) (1, v (G q)) ∂Λ := by
          rw [hν, integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]
      _ = ∫ q, fderiv ℝ φ (G q) (1, uncurry U q) ∂Λ :=
          integral_fderiv_apply_comp_eq_of_condExp hG hWint hcv hcint hφ hφc
      _ = _ := Measure.integral_compProd (integrable_fderiv_apply hφ hφc hG.aestronglyMeasurable
          ((integrable_const 1).prodMk hWint))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [SFinite ρ] in
/-- A measurable family `κ` of measures whose total masses are integrable agrees `ρ`-almost
everywhere with a kernel of finite measures: replace `κ z` by `0` where it is infinite. -/
private lemma exists_kernel_ae_eq {κ : Z → Measure E} (hκ : Measurable κ)
    (hmass : ∫⁻ z, κ z univ ∂ρ < ∞) :
    ∃ η : Kernel Z E, (∀ z, IsFiniteMeasure (η z)) ∧ ∀ᵐ z ∂ρ, η z = κ z := by
  have hκu : Measurable fun z ↦ κ z univ := (Measure.measurable_coe .univ).comp hκ
  have hS : MeasurableSet {z | κ z univ < ∞} := measurableSet_lt hκu measurable_const
  set η : Kernel Z E := Kernel.piecewise hS ⟨κ, hκ⟩ 0
  have hη (z : Z) : η z = if κ z univ < ∞ then κ z else 0 := by
    simp [η, Kernel.piecewise_apply]
  refine ⟨η, fun z ↦ ?_, ?_⟩
  · rw [hη]
    split_ifs with hz
    exacts [⟨hz⟩, inferInstance]
  · filter_upwards [ae_lt_top hκu hmass.ne] with z hz
    simp [hη, hz]

/-- At a fixed time, for a measurable family `κ` of measures of finite total mass: a field `w` with
the fluxes of the conditional velocities `U` is integrable against the mixture, its `p`-action is
at most that of `U`, and it may replace `U` in the integrand of the continuity equation. The family
is replaced by a kernel agreeing with it on the full-measure set where it is finite. -/
private lemma slice {κ : Z → Measure E} (hκ : Measurable κ) (hmass : ∫⁻ z, κ z univ ∂ρ < ∞)
    {U : Z → E → E} (hU : Measurable (uncurry U)) (hint : ∫⁻ z, ∫⁻ x, ‖U z x‖ₑ ∂κ z ∂ρ < ∞)
    {w : E → E} (hw : Measurable w)
    (hset : ∀ s, MeasurableSet s → ∫ x in s, w x ∂ρ.bind κ = ∫ z, ∫ x in s, U z x ∂κ z ∂ρ)
    (t : ℝ) :
    Integrable w (ρ.bind κ) ∧
      (∀ p : ℝ, 1 ≤ p → ∫⁻ x, ‖w x‖ₑ ^ p ∂ρ.bind κ ≤ ∫⁻ z, ∫⁻ x, ‖U z x‖ₑ ^ p ∂κ z ∂ρ) ∧
      ∀ ⦃φ : ℝ × E → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, fderiv ℝ φ (t, x) (1, w x) ∂ρ.bind κ =
          ∫ z, ∫ x, fderiv ℝ φ (t, x) (1, U z x) ∂κ z ∂ρ := by
  obtain ⟨η, _, hηκ⟩ := exists_kernel_ae_eq hκ hmass
  have hbind : ρ.bind η = ρ.bind κ := Measure.bind_congr_right hηκ
  obtain ⟨h₁, h₂, h₃⟩ := slice_of_kernel η
    ((lintegral_congr_ae (hηκ.mono fun z hz ↦ by simp only [hz])).trans_lt hmass) hU
    ((lintegral_congr_ae (hηκ.mono fun z hz ↦ by simp only [hz])).trans_lt hint) hw
    (fun s hs ↦ by
      rw [hbind, hset s hs]
      exact integral_congr_ae (hηκ.mono fun z hz ↦ by simp only [hz])) t
  rw [hbind] at h₁ h₂ h₃
  refine ⟨h₁, fun p hp ↦ (h₂ p hp).trans_eq ?_, fun φ hφ hφc ↦ (h₃ hφ hφc).trans ?_⟩
  · exact lintegral_congr_ae (hηκ.mono fun z hz ↦ by simp only [hz])
  · exact integral_congr_ae (hηκ.mono fun z hz ↦ by simp only [hz])

/-! ### Integrating over time -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For almost every time, the masses and the conditional speeds are integrable against `ρ`. -/
private lemma ae_lintegral_lt_top (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∫⁻ z, μ z t univ ∂ρ < ∞ ∧ ∫⁻ z, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t ∂ρ < ∞ := by
  have hm := measurable_measure_univ hμ
  have hv := aemeasurable_lintegral_slice hμ hmass hu.eNorm
  rw [lintegral_lintegral_swap hm.aemeasurable] at hmass
  rw [lintegral_lintegral_swap hv] at hint
  filter_upwards [ae_lt_top hm.lintegral_prod_left' hmass.ne,
    ae_lt_top' hv.lintegral_prod_left' hint.ne] with t h₁ h₂
  exact ⟨h₁, h₂⟩

/-- At almost every time, the slice of a marginal velocity has the conclusions of `slice`. -/
private lemma IsMarginalVelocity.ae_slice (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), Integrable (w t) (mixture ρ μ t) ∧
      (∀ p : ℝ, 1 ≤ p →
        ∫⁻ x, ‖w t x‖ₑ ^ p ∂mixture ρ μ t ≤ ∫⁻ z, ∫⁻ x, ‖u z t x‖ₑ ^ p ∂μ z t ∂ρ) ∧
      ∀ ⦃φ : ℝ × E → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, fderiv ℝ φ (t, x) (1, w t x) ∂mixture ρ μ t =
          ∫ z, ∫ x, fderiv ℝ φ (t, x) (1, u z t x) ∂μ z t ∂ρ := by
  filter_upwards [ae_lintegral_lt_top hμ hu hmass hint, hw.setIntegral_eq] with t ⟨h₁, h₂⟩ hset
  have hμt : Measurable fun z ↦ μ z t := hμ.comp measurable_prodMk_right
  simp only [mixture_def] at hset ⊢
  exact slice hμt h₁ (U := fun z x ↦ u z t x)
    (hu.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) h₂
    (hw.measurable.comp measurable_prodMk_left) hset t

/-- At almost every time `t ∈ (a, b)`, a marginal velocity `w t` is integrable against the mixture
`mixture ρ μ t`, under the standing hypotheses. -/
theorem IsMarginalVelocity.ae_integrable (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), Integrable (w t) (mixture ρ μ t) :=
  (hw.ae_slice hμ hu hmass hint).mono fun _ h ↦ h.1

/-- At almost every time `t ∈ (a, b)`, for every `p ≥ 1`, the `p`-action of a marginal velocity
against the mixture is at most the `ρ`-average of the `p`-actions of the conditional velocities,
under the standing hypotheses. This is Jensen's inequality for the conditional expectation. -/
theorem IsMarginalVelocity.ae_lintegral_eNorm_rpow_le (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ p : ℝ, 1 ≤ p →
      ∫⁻ x, ‖w t x‖ₑ ^ p ∂mixture ρ μ t ≤ ∫⁻ z, ∫⁻ x, ‖u z t x‖ₑ ^ p ∂μ z t ∂ρ :=
  (hw.ae_slice hμ hu hmass hint).mono fun _ h ↦ h.2.1

/-- At almost every time `t ∈ (a, b)`, a marginal velocity may replace the conditional velocities
in the space integrand of the continuity equation: for every `C¹` compactly supported test
function `φ`, `∫ Dφ (t, x) (1, w t x) d(mixture ρ μ t) = ∫ ∫ Dφ (t, x) (1, u z t x) d(μ z t) dρ`,
under the standing hypotheses. -/
theorem IsMarginalVelocity.ae_integral_fderiv_eq (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ ⦃φ : ℝ × E → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ (t, x) (1, w t x) ∂mixture ρ μ t =
        ∫ z, ∫ x, fderiv ℝ φ (t, x) (1, u z t x) ∂μ z t ∂ρ :=
  (hw.ae_slice hμ hu hmass hint).mono fun _ h ↦ h.2.2

/-- **Uniqueness of the marginal velocity.** Under the standing hypotheses, two marginal velocities
of the same family agree `mixture ρ μ t`-almost everywhere, for almost every time `t ∈ (a, b)`. -/
theorem IsMarginalVelocity.ae_eq (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b) (hw' : IsMarginalVelocity ρ μ u w' a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), w t =ᵐ[mixture ρ μ t] w' t := by
  filter_upwards [hw.ae_integrable hμ hu hmass hint, hw'.ae_integrable hμ hu hmass hint,
    hw.setIntegral_eq, hw'.setIntegral_eq] with t h h' hs hs'
  exact Integrable.ae_eq_of_forall_setIntegral_eq _ _ h h' fun s hs₀ _ ↦
    (hs s hs₀).trans (hs' s hs₀).symm

/-- **The action of a marginal velocity.** Under the standing hypotheses, for every `p ≥ 1` the
`p`-action of a marginal velocity is at most the expected `p`-action of the conditional
velocities: `∫_a^b ∫ ‖w t‖ ^ p d(mixture ρ μ t) dt ≤ ∫ ∫_a^b ∫ ‖u z t‖ ^ p d(μ z t) dt dρ(z)`. -/
theorem IsMarginalVelocity.lintegral_lintegral_eNorm_rpow_le (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ t in Ioo a b, ∫⁻ x, ‖w t x‖ₑ ^ p ∂mixture ρ μ t ≤
      ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ^ p ∂μ z t) ∂ρ := by
  rw [lintegral_lintegral_swap (aemeasurable_lintegral_slice hμ hmass (hu.eNorm.pow_const p))]
  refine lintegral_mono_ae ?_
  filter_upwards [hw.ae_lintegral_eNorm_rpow_le hμ hu hmass hint] with t h
  exact h p hp

omit [SFinite ρ] in
/-- For a `C¹` compactly supported test function, the integrands of the continuity equation of the
curves, integrated in space, form an integrable function of `(z, t)` for `ρ ⊗ dt`. -/
private lemma integrable_integral_fderiv_slice (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞) {φ : ℝ × E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Integrable (uncurry fun z t ↦ ∫ x, fderiv ℝ φ (t, x) (1, u z t x) ∂μ z t)
      (ρ.prod (volume.restrict (Ioo a b))) := by
  obtain ⟨C, hC⟩ :=
    (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  set P := ρ.prod (volume.restrict (Ioo a b))
  have hm := measurable_measure_univ hμ
  have hv := aemeasurable_lintegral_slice hμ hmass hu.eNorm
  refine ⟨StronglyMeasurable.aestronglyMeasurable_integral_measure (μ := uncurry μ)
    (f := fun (q : Z × ℝ) (x : E) ↦ fderiv ℝ φ (q.2, x) (1, u q.1 q.2 x)) ?_ hμ
    (ae_measure_univ_ne_top hμ hmass), ?_⟩
  · exact ((measurable_fderiv_apply ℝ φ).comp
      ((measurable_fst.snd.prodMk measurable_snd).prodMk
        (measurable_const.prodMk (hu.comp (measurable_fst.fst.prodMk
          (measurable_fst.snd.prodMk measurable_snd)))))).stronglyMeasurable
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ q, ‖∫ x, fderiv ℝ φ (q.2, x) (1, u q.1 q.2 x) ∂μ q.1 q.2‖ₑ ∂P
      ≤ ∫⁻ q, ENNReal.ofReal C * (μ q.1 q.2 univ + ∫⁻ x, ‖u q.1 q.2 x‖ₑ ∂μ q.1 q.2) ∂P := by
        refine lintegral_mono fun q ↦ (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine (lintegral_mono fun x ↦ eNorm_fderiv_apply_one_le hC _ _).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_one]
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm,
          lintegral_prod _ hm.aemeasurable, lintegral_prod _ hv]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hmass, hint⟩)

/-- **The mixture theorem.** Under the standing hypotheses, if `ρ`-almost every curve `μ z` solves
the continuity equation on `(a, b)` with its field `u z`, then the mixture of the curves solves the
continuity equation with every marginal velocity `w`. -/
theorem IsMarginalVelocity.isContinuityEquation_mixture (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hce : ∀ᵐ z ∂ρ, IsContinuityEquation (μ z) (u z) a b)
    (hw : IsMarginalVelocity ρ μ u w a b) :
    IsContinuityEquation (mixture ρ μ) w a b where
  measurable := measurable_mixture hμ
  measurable_velocity := hw.measurable
  lintegral_measure_univ_lt_top := by
    have hm := measurable_measure_univ hμ
    have h (t : ℝ) : mixture ρ μ t univ = ∫⁻ z, μ z t univ ∂ρ :=
      mixture_apply (hμ.comp measurable_prodMk_right).aemeasurable .univ
    simp_rw [h]
    rwa [← lintegral_lintegral_swap hm.aemeasurable]
  lintegral_lintegral_enorm_lt_top := by
    have h := hw.lintegral_lintegral_eNorm_rpow_le hμ hu hmass hint le_rfl
    simp only [ENNReal.rpow_one] at h
    exact h.trans_lt hint
  integral_integral_fderiv_eq_zero φ hφ hφc hφs := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hFint := integrable_integral_fderiv_slice hμ hu hmass hint hφ1 hφc
    -- at almost every time, replace the marginal velocity by the conditional ones
    calc ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, w t x) ∂mixture ρ μ t
        = ∫ t in Ioo a b, ∫ z, ∫ x, fderiv ℝ φ (t, x) (1, u z t x) ∂μ z t ∂ρ := by
          refine integral_congr_ae ?_
          filter_upwards [hw.ae_integral_fderiv_eq hμ hu hmass hint] with t h
          exact h hφ1 hφc
      _ = ∫ z, (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, u z t x) ∂μ z t) ∂ρ :=
          (integral_integral_swap hFint).symm
      _ = 0 := integral_eq_zero_of_ae
          (hce.mono fun z hz ↦ hz.integral_integral_fderiv_eq_zero hφ hφc hφs)

end MarginalVelocity

section FlowMatching

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure Z} [SFinite ρ]
  {μ : Z → ℝ → Measure E} {u : Z → ℝ → E → E} {v w : ℝ → E → E} {a b : ℝ}

/-! ### The conditional flow-matching identity

At a fixed time, the marginal velocity read at the position is the conditional expectation of the
conditional velocity given the position, for the finite measure `ρ ⊗ κ` on `Z × E`. The mean
squared distance from a field `v` to the conditional velocities therefore splits, by Pythagoras for
the conditional expectation, into the mean squared distance from `v` to the marginal velocity and
the mean squared distance from the marginal velocity to the conditional velocities. -/

/-- At a fixed time, for a kernel `η` with finite values: if `w` has the fluxes of the conditional
velocities `U`, then for every measurable `v`,
`∫∫ ‖v - U‖ₑ² = ∫ ‖v - w‖ₑ² d(ρ.bind η) + ∫∫ ‖w - U‖ₑ²`. -/
private lemma lintegral_eNorm_sub_sq_of_kernel (η : Kernel Z E) [∀ z, IsFiniteMeasure (η z)]
    (hmass : ∫⁻ z, η z univ ∂ρ < ∞) {U : Z → E → E} (hU : Measurable (uncurry U))
    (hint : ∫⁻ z, ∫⁻ x, ‖U z x‖ₑ ∂η z ∂ρ < ∞) {w : E → E} (hw : Measurable w)
    (hset : ∀ s, MeasurableSet s → ∫ x in s, w x ∂ρ.bind η = ∫ z, ∫ x in s, U z x ∂η z ∂ρ)
    {v : E → E} (hv : Measurable v) :
    ∫⁻ z, ∫⁻ x, ‖v x - U z x‖ₑ ^ 2 ∂η z ∂ρ =
      ∫⁻ x, ‖v x - w x‖ₑ ^ 2 ∂ρ.bind η + ∫⁻ z, ∫⁻ x, ‖w x - U z x‖ₑ ^ 2 ∂η z ∂ρ := by
  have : IsSFiniteKernel η := η.isSFiniteKernel_of_isFiniteMeasure
  set Λ := ρ ⊗ₘ η
  have : IsFiniteMeasure Λ := ⟨by rw [Measure.compProd_apply .univ]; simpa using hmass⟩
  have hν : ρ.bind η = Λ.map Prod.snd := (Measure.snd_compProd ρ η).symm
  set G : Z × E → ℝ × E := fun q ↦ (0, q.2)
  have hG : Measurable G := measurable_const.prodMk measurable_snd
  obtain ⟨c, -, hcv, -, hae⟩ := exists_condExp_eq_comp η hU hint hw hset 0
  -- the conditional expectation of `U` given the position is `w`, read at the position
  have hce : Λ[uncurry U | MeasurableSpace.comap G inferInstance] =ᵐ[Λ] fun q ↦ w q.2 := by
    rw [hcv]
    exact (ae_of_ae_map measurable_snd.aemeasurable (hν ▸ hae)).mono fun q hq ↦ hq.symm
  have hvG : AEStronglyMeasurable[MeasurableSpace.comap G inferInstance] (fun q ↦ v q.2) Λ :=
    ((hv.comp measurable_snd).comp (comap_measurable G)).aestronglyMeasurable
  have h := MeasureTheory.lintegral_eNorm_sub_sq_eq_add_condExp hG.comap_le hvG
    (integrable_uncurry_compProd η hU hint)
  have h₁ : ∫⁻ q, ‖v q.2 - Λ[uncurry U | MeasurableSpace.comap G inferInstance] q‖ₑ ^ 2 ∂Λ =
      ∫⁻ q, ‖v q.2 - w q.2‖ₑ ^ 2 ∂Λ :=
    lintegral_congr_ae (hce.mono fun q hq ↦ by simp only [hq])
  have h₂ : ∫⁻ q, ‖Λ[uncurry U | MeasurableSpace.comap G inferInstance] q - uncurry U q‖ₑ ^ 2 ∂Λ =
      ∫⁻ q, ‖w q.2 - uncurry U q‖ₑ ^ 2 ∂Λ :=
    lintegral_congr_ae (hce.mono fun q hq ↦ by simp only [hq])
  rw [h₁, h₂, Measure.lintegral_compProd (f := fun q ↦ ‖v q.2 - uncurry U q‖ₑ ^ 2)
      (((hv.comp measurable_snd).sub hU).eNorm.pow_const 2),
    Measure.lintegral_compProd (f := fun q ↦ ‖w q.2 - uncurry U q‖ₑ ^ 2)
      (((hw.comp measurable_snd).sub hU).eNorm.pow_const 2)] at h
  rw [hν, lintegral_map (f := fun x ↦ ‖v x - w x‖ₑ ^ 2) ((hv.sub hw).eNorm.pow_const 2)
    measurable_snd]
  exact h

/-- At a fixed time, for a measurable family `κ` of measures of finite total mass: if `w` has the
fluxes of the conditional velocities `U`, then for every measurable `v`,
`∫∫ ‖v - U‖ₑ² = ∫ ‖v - w‖ₑ² d(ρ.bind κ) + ∫∫ ‖w - U‖ₑ²`. -/
private lemma lintegral_eNorm_sub_sq_slice {κ : Z → Measure E} (hκ : Measurable κ)
    (hmass : ∫⁻ z, κ z univ ∂ρ < ∞) {U : Z → E → E} (hU : Measurable (uncurry U))
    (hint : ∫⁻ z, ∫⁻ x, ‖U z x‖ₑ ∂κ z ∂ρ < ∞) {w : E → E} (hw : Measurable w)
    (hset : ∀ s, MeasurableSet s → ∫ x in s, w x ∂ρ.bind κ = ∫ z, ∫ x in s, U z x ∂κ z ∂ρ)
    {v : E → E} (hv : Measurable v) :
    ∫⁻ z, ∫⁻ x, ‖v x - U z x‖ₑ ^ 2 ∂κ z ∂ρ =
      ∫⁻ x, ‖v x - w x‖ₑ ^ 2 ∂ρ.bind κ + ∫⁻ z, ∫⁻ x, ‖w x - U z x‖ₑ ^ 2 ∂κ z ∂ρ := by
  obtain ⟨η, _, hηκ⟩ := exists_kernel_ae_eq hκ hmass
  have hbind : ρ.bind η = ρ.bind κ := Measure.bind_congr_right hηκ
  have hL (F : Z → E → ℝ≥0∞) : ∫⁻ z, ∫⁻ x, F z x ∂η z ∂ρ = ∫⁻ z, ∫⁻ x, F z x ∂κ z ∂ρ :=
    lintegral_congr_ae (hηκ.mono fun z hz ↦ by simp only [hz])
  have h := lintegral_eNorm_sub_sq_of_kernel η
    ((lintegral_congr_ae (hηκ.mono fun z hz ↦ by simp only [hz])).trans_lt hmass) hU
    ((hL _).trans_lt hint) hw (fun s hs ↦ by
      rw [hbind, hset s hs]
      exact integral_congr_ae (hηκ.mono fun z hz ↦ by simp only [hz])) hv
  rwa [hbind, hL, hL] at h

/-- **The conditional flow-matching identity.** Under the standing hypotheses, for a marginal
velocity `w` and every jointly measurable field `v`, in `[0, ∞]`,
`∫ ∫_a^b ∫ ‖v t - u z t‖ₑ² d(μ z t) dt dρ(z)
  = ∫_a^b ∫ ‖v t - w t‖ₑ² d(mixture ρ μ t) dt + ∫ ∫_a^b ∫ ‖w t - u z t‖ₑ² d(μ z t) dt dρ(z)`.
The left side is the conditional flow-matching objective of `v`, the first term on the right is its
flow-matching objective, and the last term does not depend on `v`. No square integrability is
assumed: both sides may be infinite. -/
theorem IsMarginalVelocity.lintegral_eNorm_sub_sq (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b) (hv : Measurable (uncurry v)) :
    ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x - u z t x‖ₑ ^ 2 ∂μ z t) ∂ρ =
      (∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x - w t x‖ₑ ^ 2 ∂mixture ρ μ t) +
        ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖w t x - u z t x‖ₑ ^ 2 ∂μ z t) ∂ρ := by
  have hd {f : ℝ → E → E} (hf : Measurable (uncurry f)) :
      AEMeasurable (fun q : Z × ℝ ↦ ∫⁻ x, ‖f q.2 x - u q.1 q.2 x‖ₑ ^ 2 ∂μ q.1 q.2)
        (ρ.prod (volume.restrict (Ioo a b))) :=
    aemeasurable_lintegral_slice hμ hmass (g := fun q ↦ ‖f q.2.1 q.2.2 - u q.1 q.2.1 q.2.2‖ₑ ^ 2)
      (((hf.comp (measurable_snd.fst.prodMk measurable_snd.snd)).sub hu).eNorm.pow_const 2)
  rw [lintegral_lintegral_swap (f := fun z t ↦ ∫⁻ x, ‖v t x - u z t x‖ₑ ^ 2 ∂μ z t) (hd hv),
    lintegral_lintegral_swap (f := fun z t ↦ ∫⁻ x, ‖w t x - u z t x‖ₑ ^ 2 ∂μ z t)
      (hd hw.measurable)]
  refine (lintegral_congr_ae ?_).trans
    (lintegral_add_right' _ (hd hw.measurable).lintegral_prod_left')
  -- at almost every time, this is the identity for a single time
  filter_upwards [ae_lintegral_lt_top hμ hu hmass hint, hw.setIntegral_eq] with t ⟨h₁, h₂⟩ hset
  simp only [mixture_def] at hset ⊢
  exact lintegral_eNorm_sub_sq_slice (hμ.comp measurable_prodMk_right) h₁
    (U := fun z x ↦ u z t x) (hu.comp (measurable_fst.prodMk (measurable_const.prodMk
      measurable_snd))) h₂ (hw.measurable.comp measurable_prodMk_left) hset
    (hv.comp measurable_prodMk_left)

/-- **The marginal velocity minimizes the conditional flow-matching objective.** Under the standing
hypotheses, the conditional flow-matching objective
`∫ ∫_a^b ∫ ‖v t - u z t‖ₑ² d(μ z t) dt dρ(z)` of a marginal velocity is at most that of every
jointly measurable field `v`. -/
theorem IsMarginalVelocity.lintegral_eNorm_sub_sq_le (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b) (hv : Measurable (uncurry v)) :
    ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖w t x - u z t x‖ₑ ^ 2 ∂μ z t) ∂ρ ≤
      ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x - u z t x‖ₑ ^ 2 ∂μ z t) ∂ρ := by
  rw [hw.lintegral_eNorm_sub_sq hμ hu hmass hint hv]
  exact le_add_self

/-- **The minimizers of the conditional flow-matching objective.** Under the standing hypotheses,
if the conditional flow-matching objective of a marginal velocity `w` is finite, then a jointly
measurable field `v` attains it if and only if `v t = w t` almost everywhere for the mixture
`mixture ρ μ t`, for almost every time `t ∈ (a, b)`. -/
theorem IsMarginalVelocity.lintegral_eNorm_sub_sq_eq_iff (hμ : Measurable (uncurry μ))
    (hu : Measurable fun q : Z × ℝ × E ↦ u q.1 q.2.1 q.2.2)
    (hmass : ∫⁻ z, (∫⁻ t in Ioo a b, μ z t univ) ∂ρ < ∞)
    (hint : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖u z t x‖ₑ ∂μ z t) ∂ρ < ∞)
    (hw : IsMarginalVelocity ρ μ u w a b)
    (hfin : ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖w t x - u z t x‖ₑ ^ 2 ∂μ z t) ∂ρ ≠ ∞)
    (hv : Measurable (uncurry v)) :
    ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x - u z t x‖ₑ ^ 2 ∂μ z t) ∂ρ =
        ∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ x, ‖w t x - u z t x‖ₑ ^ 2 ∂μ z t) ∂ρ ↔
      ∀ᵐ t ∂volume.restrict (Ioo a b), v t =ᵐ[mixture ρ μ t] w t := by
  have hvw : Measurable fun q : ℝ × E ↦ ‖v q.1 q.2 - w q.1 q.2‖ₑ ^ 2 :=
    (hv.sub hw.measurable).eNorm.pow_const 2
  -- the flow-matching objective of `v` at time `t` is a measurable function of `t`
  have hA : AEMeasurable (fun t ↦ ∫⁻ x, ‖v t x - w t x‖ₑ ^ 2 ∂mixture ρ μ t)
      (volume.restrict (Ioo a b)) := by
    have h (t : ℝ) : ∫⁻ x, ‖v t x - w t x‖ₑ ^ 2 ∂mixture ρ μ t =
        ∫⁻ z, ∫⁻ x, ‖v t x - w t x‖ₑ ^ 2 ∂μ z t ∂ρ :=
      lintegral_mixture (hμ.comp measurable_prodMk_right).aemeasurable
        (hvw.comp measurable_prodMk_left).aemeasurable
    simp_rw [h]
    exact (aemeasurable_lintegral_slice hμ hmass
      (g := fun q ↦ ‖v q.2.1 q.2.2 - w q.2.1 q.2.2‖ₑ ^ 2)
      (hvw.comp measurable_snd)).lintegral_prod_left'
  rw [hw.lintegral_eNorm_sub_sq hμ hu hmass hint hv]
  conv_lhs => rhs; rw [← zero_add (∫⁻ z, _ ∂ρ)]
  rw [ENNReal.add_left_inj hfin, lintegral_eq_zero_iff' hA]
  refine Filter.eventually_congr (.of_forall fun t ↦ ?_)
  rw [Pi.zero_apply, ae_eq_iff_lintegral_enorm_sub_sq_eq_zero
    (hvw.comp measurable_prodMk_left).aemeasurable]

end FlowMatching

end TauCeti
