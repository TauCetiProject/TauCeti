/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Integral.Basic
public import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SigmaCompact

/-!
# Quantization of compact parameter integrals on Sobolev spaces

For a compact family `y ↦ a y` of symbols of order `m` over a finite measure `μ`, with jointly
continuous jets and estimates uniform in `y` (the hypotheses of `TauCeti.Symbol.integral`), the
coefficient integral `∫ a y dμ(y)` is a symbol of order `m`, and its quantization on a Schwartz
function is the integral of the quantizations (`TauCeti.Symbol.quantizeSchwartzValue_integral`).
This file proves the operator form of this identity in the Banach space of bounded operators
between Sobolev spaces `H^s(ℝⁿ; V) → H^{s - m'}(ℝⁿ; W)`, for Hilbert spaces `V`, `W`:

`Op(∫ a y dμ(y)) = ∫ Op(a y) dμ(y)`

whenever every `a y` vanishes at the positions outside one compact set and `m < m'`
(`TauCeti.Symbol.quantizeSobolev_inclusion_integral`). The quantizations are Bochner integrable in
operator norm (`TauCeti.Symbol.integrable_quantizeSobolev_inclusion`), since they depend
continuously on `y` (`TauCeti.Symbol.continuous_quantizeSobolev` applied to
`TauCeti.Symbol.continuous_inclusion_of_continuous_jets`): the family is continuous into the
symbols of order `m'` but in general not into those of order `m`. This is why the comparison is
made in the operator space of order `m'`. Composing with the
inclusion `H^{s - m} ⊆ H^{s - m'}` (`TauCeti.Symbol.quantizeSobolev_inclusion`) reads it for the
operator `H^s → H^{s - m}` of the integral.

Both sides are identified by pairing with Schwartz functions
(`BesselPotentialSpace.continuousLinearMap_eq_integral`), as for the contour integrals of
parameter-dependent symbols (`TauCeti.ParameterSymbol.quantizeSobolev_contourIntegral`); the
Fubini step follows `TauCeti.ParameterSymbol.integral_smul_quantizeSchwartzValue_contourIntegral`,
with the compact parameter space and the parameter-uniform estimates giving the majorant.

## Main declarations

* `TauCeti.Symbol.integrable_quantizeSobolev_inclusion`: the quantizations of a compact family are
  Bochner integrable as operators `H^s → H^{s - m'}`.
* `TauCeti.Symbol.quantizeSobolev_inclusion_integral`: quantization of a compact parameter integral
  of symbols is the Bochner integral of the quantizations on Sobolev spaces.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Chapter III, proof of Theorem 9.7,
  p. 214: compact-group averaging of operators.
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped SchwartzMap BesselPotentialSpace FourierTransform RealInnerProductSpace

namespace TauCeti

namespace Symbol

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m m' : ℝ}
  (a : Y → Symbol n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).coefficient p.2))
  (hbound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (a y).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))

omit [IsFiniteMeasure μ] [CompleteSpace V] [CompleteSpace W] in
include hjets in
/-- The values `Op(a y) u (x)` on a Schwartz function `u` are jointly measurable in the position
and the parameter, as frequency integrals of a jointly continuous integrand. -/
private theorem aestronglyMeasurable_quantizeSchwartzValue_family (u : 𝓢(CoordinateSpace n, V)) :
    AEStronglyMeasurable (fun p : CoordinateSpace n × Y ↦
      quantizeSchwartzValue (a p.2).coefficient u p.1) (volume.prod μ) := by
  have hc : Continuous fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      (a p.1).coefficient p.2 := by
    simpa only [iteratedFDeriv_zero_apply] using
      (hjets 0).eval (continuous_const (y := (0 : Fin 0 → CoordinateSpace n × CoordinateSpace n)))
  have hF : Continuous fun q : (CoordinateSpace n × Y) × CoordinateSpace n ↦
      𝐞 ⟪q.2, q.1.1⟫ • (a q.1.2).coefficient (q.1.1, (2 * π) • q.2) (𝓕 u q.2) :=
    (Real.continuous_fourierChar.comp (continuous_snd.inner (continuous_fst.comp continuous_fst))
      ).smul (isBoundedBilinearMap_apply.continuous.comp
        ((hc.comp (f := fun q : (CoordinateSpace n × Y) × CoordinateSpace n ↦
          (q.1.2, (q.1.1, (2 * π) • q.2))) (by fun_prop)).prodMk
            ((𝓕 u).continuous.comp continuous_snd)))
  have hmeas : AEStronglyMeasurable (fun q : (CoordinateSpace n × Y) × CoordinateSpace n ↦
      𝐞 ⟪q.2, q.1.1⟫ • (a q.1.2).coefficient (q.1.1, (2 * π) • q.2) (𝓕 u q.2))
      ((volume.prod μ).prod volume) :=
    hF.stronglyMeasurable_of_sigmaCompactSpace.aestronglyMeasurable
  exact hmeas.integral_prod_right'.congr (.of_forall fun p ↦ by
    simp only [quantizeSchwartzValue_def])

omit [CompleteSpace V] [CompleteSpace W] in
include hjets hbound in
/-- **The quantized integral against a test function.** If every member of a compact family
vanishes at the positions outside a compact set `K`, then for a Schwartz function `u` and an
integrable function `φ`,

`∫ φ(x) Op(∫ a y dμ(y)) u (x) dx = ∫ ∫ φ(x) Op(a y) u (x) dx dμ(y)`. -/
private theorem integral_smul_quantizeSchwartzValue_integral {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0)
    (u : 𝓢(CoordinateSpace n, V)) {φ : CoordinateSpace n → ℂ} (hφ : Integrable φ) :
    ∫ x, φ x • quantizeSchwartzValue (integral μ a hjets hbound).coefficient u x =
      ∫ y, (∫ x, φ x • quantizeSchwartzValue (a y).coefficient u x) ∂μ := by
  obtain ⟨C, hC0, hC⟩ := hbound K hK [] []
  set M := ∫ ζ, (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖
  -- The values `Op(a y) u (x)` are bounded uniformly in `y` and `x`, and vanish outside `K`.
  have hb (y : Y) (x : CoordinateSpace n) :
      ‖quantizeSchwartzValue (a y).coefficient u x‖ ≤ C * M := by
    by_cases hx : x ∈ K
    · exact norm_quantizeSchwartzValue_le (fun ξ ↦ by simpa using hC y x hx ξ) u
    · have h0 : quantizeSchwartzValue (a y).coefficient u x = 0 := by
        simp [quantizeSchwartzValue_def, haK y x hx]
      rw [h0, norm_zero]
      exact mul_nonneg hC0 (integral_nonneg fun _ ↦ by positivity)
  have hH : Integrable (fun p : CoordinateSpace n × Y ↦
      φ p.1 • quantizeSchwartzValue (a p.2).coefficient u p.1) (volume.prod μ) := by
    refine (hφ.norm.mul_prod (integrable_const (C * M))).mono'
      (hφ.aestronglyMeasurable.comp_fst.smul
        (aestronglyMeasurable_quantizeSchwartzValue_family μ a hjets u))
      (.of_forall fun p ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  calc _ = ∫ x, ∫ y, φ x • quantizeSchwartzValue (a y).coefficient u x ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only
          rw [quantizeSchwartzValue_integral, MeasureTheory.integral_smul])
    _ = _ := integral_integral_swap hH

include hjets hbound in
/-- **The quantizations are Bochner integrable.** If every member of a compact family of symbols of
order `m` vanishes at the positions outside a compact set `K`, and `m < m'`, the operators
`Op(a y) : H^s → H^{s - m'}` are Bochner integrable in operator norm: they depend continuously on
`y`. -/
theorem integrable_quantizeSobolev_inclusion (h : m < m') (K : TopologicalSpace.Compacts
    (CoordinateSpace n)) (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0) (s : ℝ) :
    Integrable (fun y ↦ (inclusion h.le (a y)).quantizeSobolev
      ((hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩).inclusion h.le) s) μ :=
  (continuous_quantizeSobolev (continuous_inclusion_of_continuous_jets a hjets hbound h)
    (K := K) (fun y x hx ξ ↦ by rw [coefficient_inclusion]; exact haK y x hx ξ)
    s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hjets hbound in
/-- **Quantization of a compact parameter integral, on Sobolev spaces.** If every member of a
compact family of symbols of order `m` vanishes at the positions outside a compact set `K`, and
`m < m'`, then as bounded operators `H^s → H^{s - m'}` the quantization of the integral is the
Bochner integral of the quantizations:

`Op(∫ a y dμ(y)) = ∫ Op(a y) dμ(y)`. -/
theorem quantizeSobolev_inclusion_integral (h : m < m') (K : TopologicalSpace.Compacts
    (CoordinateSpace n)) (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0) (s : ℝ) :
    (inclusion h.le (integral μ a hjets hbound)).quantizeSobolev
        ((hasCompactSpatialSupport_integral μ a hjets hbound K.isCompact haK).inclusion h.le) s =
      ∫ y, (inclusion h.le (a y)).quantizeSobolev
        ((hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩).inclusion h.le) s ∂μ := by
  refine BesselPotentialSpace.continuousLinearMap_eq_integral ENNReal.ofNat_ne_top
    (integrable_quantizeSobolev_inclusion μ a hjets hbound h K haK s) fun u φ ↦ ?_
  simp only [toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, coefficient_inclusion]
  exact integral_smul_quantizeSchwartzValue_integral μ a hjets hbound K.isCompact haK u
    φ.integrable

end Symbol

end TauCeti
