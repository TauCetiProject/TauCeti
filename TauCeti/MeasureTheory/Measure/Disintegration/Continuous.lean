/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise uniqueness of continuous disintegrations

An integration formula determines fibre measures only almost everywhere in the base. If the
base measure is sigma-finite and positive on every nonempty open set, continuity of the fibre
integrals against enough continuous tests upgrades uniqueness to every parameter.

* `TauCeti.lintegral_eq_of_continuous_of_disintegration` is the statement for a single test
  function: if its fibre integrals are continuous for both families, they agree everywhere.
* `TauCeti.eq_of_continuous_lintegral_of_disintegration` treats regular fibres on a locally compact
  Hausdorff space, tested against compactly supported continuous functions. The total mass of the
  fibres need not be finite. The two families satisfy the same integration formula along an
  arbitrary map. No geometric structure on this map is needed for uniqueness. Regularity already
  ensures that the compactly supported test integrals are finite, so no separate finiteness
  assumption is required.
* `TauCeti.eq_of_continuous_lintegral_of_disintegration_of_isFiniteMeasure` treats finite fibres,
  tested against bounded continuous functions. It needs no local compactness: the fibres may live on
  any space with outer approximations of closed sets by continuous functions, such as a
  pseudometrizable one.

## Provenance

`TauCeti.eq_of_continuous_lintegral_of_disintegration` is adapted from
`New.Floors.Place.IsDisintegration.unique` (file
`src/Lib/General/Measure/QuadricDisintegration.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
The generalisation from Hermitian quadrics over a place to arbitrary maps and regular fibre
measures is new here; the bespoke disintegration structure is replaced by explicit hypotheses.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Theorem 2.14:
  uniqueness of a regular measure from its integrals against compactly supported continuous
  functions, used here through Mathlib's Riesz–Markov–Kakutani theorem.
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal CompactlySupported

namespace TauCeti

/-- Let two families of measures `l b` and `l' b` give the same iterated integrals
`∫⁻ b, ∫⁻ x, F (b, x) ∂l b ∂ν` of every measurable `F ≥ 0` on `B × X`. If the integrals of a
measurable function `f ≥ 0` against `l b` and against `l' b` both depend continuously on the
parameter `b`, then they agree at every parameter, and not only at almost every one. -/
theorem lintegral_eq_of_continuous_of_disintegration
    {X B : Type*} [MeasurableSpace X] [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] {ν : Measure B} [SigmaFinite ν] [ν.IsOpenPosMeasure]
    {l l' : B → Measure X} {f : X → ℝ≥0∞} (hf : Measurable f)
    (hl : Continuous fun b ↦ ∫⁻ x, f x ∂l b) (hl' : Continuous fun b ↦ ∫⁻ x, f x ∂l' b)
    (h : ∀ F : B × X → ℝ≥0∞, Measurable F →
      ∫⁻ b, ∫⁻ x, F (b, x) ∂l b ∂ν = ∫⁻ b, ∫⁻ x, F (b, x) ∂l' b ∂ν) (b : B) :
    ∫⁻ x, f x ∂l b = ∫⁻ x, f x ∂l' b := by
  refine congrFun (Measure.eq_of_ae_eq (μ := ν) (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    hl.measurable hl'.measurable fun s hs _ ↦ ?_) hl hl') b
  have hlin (m : B → Measure X) :
      ∫⁻ b, ∫⁻ x, s.indicator 1 b * f x ∂m b ∂ν = ∫⁻ b in s, ∫⁻ x, f x ∂m b ∂ν := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun b ↦ ?_
    by_cases hb : b ∈ s <;> simp [hb]
  rw [← hlin l, ← hlin l']
  exact h (fun p ↦ s.indicator 1 p.1 * f p.2) (by fun_prop)

/-- Two continuous families of regular measures satisfying the same disintegration formula
along `π` agree at every parameter. Continuity means that the lower integrals of every
nonnegative compactly supported continuous function depend continuously on the parameter.

The base measure is sigma-finite and positive on nonempty open sets. The fibre measures may
have infinite total mass. No measurability or continuity assumption on `π` is needed beyond
the two stated integration identities. -/
theorem eq_of_continuous_lintegral_of_disintegration
    {X B : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] {μ : Measure X} {ν : Measure B} [SigmaFinite ν]
    [ν.IsOpenPosMeasure] {π : X → B} {l l' : B → Measure X}
    [∀ b, (l b).Regular] [∀ b, (l' b).Regular]
    (hl : ∀ f : C_c(X, ℝ≥0), Continuous (fun b ↦ ∫⁻ x, f x ∂l b))
    (hl' : ∀ f : C_c(X, ℝ≥0), Continuous (fun b ↦ ∫⁻ x, f x ∂l' b))
    (hμ : ∀ F : B × X → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (π x, x) ∂μ = ∫⁻ b, ∫⁻ x, F (b, x) ∂l b ∂ν)
    (hμ' : ∀ F : B × X → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (π x, x) ∂μ = ∫⁻ b, ∫⁻ x, F (b, x) ∂l' b ∂ν) :
    l = l' := by
  classical
  funext b
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_
  have heq := lintegral_eq_of_continuous_of_disintegration (by fun_prop) (hl f) (hl' f)
    (fun F hF ↦ (hμ F hF).symm.trans (hμ' F hF)) b
  have h_toReal (m : Measure X) :
      ∫ x, (f x : ℝ) ∂m = (∫⁻ x, f x ∂m).toReal :=
    (f.toBoundedContinuousFunction.toReal_lintegral_coe_eq_integral m).symm
  rw [h_toReal, h_toReal, heq]

/-- Two weakly continuous families of finite measures which disintegrate the same measure `ρ` on
`B × X` agree at every parameter. Continuity means that the lower integrals of every nonnegative
bounded continuous function depend continuously on the parameter.

The base measure is sigma-finite and positive on nonempty open sets. Only one of the two families is
assumed to consist of finite measures, and neither `B` nor `X` need be locally compact. -/
theorem eq_of_continuous_lintegral_of_disintegration_of_isFiniteMeasure
    {X B : Type*} [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] {ρ : Measure (B × X)}
    {ν : Measure B} [SigmaFinite ν] [ν.IsOpenPosMeasure] {l l' : B → Measure X}
    [∀ b, IsFiniteMeasure (l b)]
    (hl : ∀ f : X →ᵇ ℝ≥0, Continuous (fun b ↦ ∫⁻ x, f x ∂l b))
    (hl' : ∀ f : X →ᵇ ℝ≥0, Continuous (fun b ↦ ∫⁻ x, f x ∂l' b))
    (hρ : ∀ F : B × X → ℝ≥0∞, Measurable F →
      ∫⁻ z, F z ∂ρ = ∫⁻ b, ∫⁻ x, F (b, x) ∂l b ∂ν)
    (hρ' : ∀ F : B × X → ℝ≥0∞, Measurable F →
      ∫⁻ z, F z ∂ρ = ∫⁻ b, ∫⁻ x, F (b, x) ∂l' b ∂ν) :
    l = l' :=
  funext fun b ↦ ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f ↦
    lintegral_eq_of_continuous_of_disintegration
      f.continuous.measurable.coe_nnreal_ennreal (hl f) (hl' f)
      (fun F hF ↦ (hρ F hF).symm.trans (hρ' F hF)) b

end TauCeti
