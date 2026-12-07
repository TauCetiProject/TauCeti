/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.Convolution
public import TauCeti.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Injective

/-!
# Whole-space Sobolev fields in `Lᵖ(μ; F)`

For `Ω = ⊤`, the field selected by an element of a weak-derivative graph
`TauCeti.WeakDerivStep μ ⊤ p base` is a class in `Lᵖ(μ.restrict ⊤; F)`. The measure
`μ.restrict ⊤` equals `μ`, but the two `Lᵖ` spaces are different types. Operators on the whole
space, such as translations, convolutions and Fourier multipliers, act on `Lᵖ(μ; F)`.
`TauCeti.WeakDerivStep.topBaseL` is the same field as a class in `Lᵖ(μ; F)`, with the same
representative. In the same way, `TauCeti.WeakDerivStep.topWeakFDerivL` is its weak derivative as a
class in `Lᵖ(μ; E →L[ℝ] F)`; it is a weak derivative of the field in `Lᵖ(μ; F)`
(`TauCeti.WeakDerivStep.hasWeakFDerivOn_topBaseL`). Conversely, `TauCeti.WeakDerivStep.mkTop` builds
an element of the graph from a field in `Lᵖ(μ; F)` and a weak derivative of it in
`Lᵖ(μ; E →L[ℝ] F)`. For separable `F` and `p < ∞`, `topBaseL` detects the measurability of paths in
the graph (`TauCeti.WeakDerivStep.aestronglyMeasurable_topBaseL_comp_iff`).

Convolution with a compactly supported `C¹` kernel maps all of `Lᵖ(μ; F)` into the first-order
Sobolev space (`TauCeti.WeakDerivStep.exists_topBaseL_eq_convolutionLp`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.3.1 (mollification in Sobolev spaces).
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ENNReal Convolution

section Field

variable {E F X : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The field selected by `base`, for a weak-derivative graph over the whole space, as a class in
`Lᵖ(μ; F)` instead of `Lᵖ(μ.restrict ⊤; F)`. -/
def topBaseL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))) :
    WeakDerivStep μ ⊤ p base →L[ℝ] Lp F p μ :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).toLinearIsometry.toContinuousLinearMap
    |>.comp (base.comp (prevL base))

/-- `topBaseL` is the field selected by `base`, transported along `μ.restrict ⊤ = μ`. -/
theorem topBaseL_apply (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) :
    topBaseL base u =
      castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) (base (prev base u)) := by
  rw [← prevL_apply]
  rfl

/-- Passing from `μ.restrict ⊤` to `μ` does not change the representative of the field. -/
@[simp]
theorem coeFn_topBaseL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) : ⇑(topBaseL base u) = base (prev base u) :=
  funext fun x ↦ by rw [topBaseL_apply, coeFn_castLpₗᵢ]

/-- Passing from `μ.restrict ⊤` to `μ` does not change the `Lᵖ` norm of the field. -/
@[simp]
theorem norm_topBaseL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) : ‖topBaseL base u‖ = ‖base (prev base u)‖ := by
  rw [topBaseL_apply, LinearIsometryEquiv.norm_map]

/-- If `base` is injective, then an element of the graph is determined by its field in
`Lᵖ(μ; F)`. -/
theorem topBaseL_injective [FiniteDimensional ℝ E] [BorelSpace E]
    {base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))} (hbase : Function.Injective base) :
    Function.Injective (topBaseL base) := fun u v h ↦ by
  rw [topBaseL_apply, topBaseL_apply] at h
  exact ext (hbase (LinearIsometryEquiv.injective _ h))

/-- **Measurability of paths in `W^{1,p}`.** For a separable space `F` and `p < ∞`, a path in the
weak-derivative graph over `Lᵖ(μ; F)` is almost everywhere strongly measurable if and only if its
path of fields in `Lᵖ(μ; F)` is. This holds because the graph is separable and its fields determine
its elements. -/
theorem aestronglyMeasurable_topBaseL_comp_iff [FiniteDimensional ℝ E] [BorelSpace E]
    [SecondCountableTopology F] (hp : p ≠ ∞) {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U : α → WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))} :
    AEStronglyMeasurable (fun t ↦ topBaseL _ (U t)) ν ↔ AEStronglyMeasurable U ν := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  have : SecondCountableTopology (WeakDerivStepJetLp μ ⊤ p
      (Lp F p (μ.restrict (⊤ : Opens E))) F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toHomeomorph.secondCountableTopology
  exact (topBaseL _).continuous.aestronglyMeasurable_comp_iff_of_injective
    (topBaseL_injective Function.injective_id)

/-- The weak derivative, for a weak-derivative graph over the whole space, as a class in
`Lᵖ(μ; E →L[ℝ] F)` instead of `Lᵖ(μ.restrict ⊤; E →L[ℝ] F)`. -/
def topWeakFDerivL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))) :
    WeakDerivStep μ ⊤ p base →L[ℝ] Lp (E →L[ℝ] F) p μ :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).toLinearIsometry.toContinuousLinearMap
    |>.comp (weakFDerivL base)

/-- `topWeakFDerivL` is the weak derivative, transported along `μ.restrict ⊤ = μ`. -/
theorem topWeakFDerivL_apply (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) :
    topWeakFDerivL base u =
      castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) (weakFDeriv base u) := by
  rw [← weakFDerivL_apply]
  rfl

/-- Passing from `μ.restrict ⊤` to `μ` does not change the representative of the weak
derivative. -/
@[simp]
theorem coeFn_topWeakFDerivL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) : ⇑(topWeakFDerivL base u) = weakFDeriv base u :=
  funext fun x ↦ by rw [topWeakFDerivL_apply, coeFn_castLpₗᵢ]

/-- Passing from `μ.restrict ⊤` to `μ` does not change the `Lᵖ` norm of the weak derivative. -/
@[simp]
theorem norm_topWeakFDerivL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) : ‖topWeakFDerivL base u‖ = ‖weakFDeriv base u‖ := by
  rw [topWeakFDerivL_apply, LinearIsometryEquiv.norm_map]

/-- For a weak-derivative graph over the whole space, the weak derivative as a class in
`Lᵖ(μ; E →L[ℝ] F)` is a weak derivative of the selected field as a class in `Lᵖ(μ; F)`. -/
theorem hasWeakFDerivOn_topBaseL [IsLocallyFiniteMeasure μ]
    (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))) (u : WeakDerivStep μ ⊤ p base) :
    HasWeakFDerivOn μ ⊤ (topBaseL base u) (topWeakFDerivL base u) := by
  simpa only [coeFn_topBaseL, coeFn_topWeakFDerivL] using hasWeakFDerivOn_base_prev base u

/-- The element of the whole-space graph over `Lᵖ(μ; F)` with field `f ∈ Lᵖ(μ; F)` and weak
derivative `D ∈ Lᵖ(μ; E →L[ℝ] F)`, transported along `μ = μ.restrict ⊤`. -/
def mkTop (f : Lp F p μ) (D : Lp (E →L[ℝ] F) p μ) (h : HasWeakFDerivOn μ ⊤ f D) :
    WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))) :=
  mk _ (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f)
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm D) <| by
    rw [ContinuousLinearMap.id_apply, funext (coeFn_castLpₗᵢ (𝕜 := ℝ) _ f),
      funext (coeFn_castLpₗᵢ (𝕜 := ℝ) _ D)]
    exact h

/-- The field of `mkTop f D h` in `Lᵖ(μ; F)` is `f`. -/
theorem topBaseL_mkTop (f : Lp F p μ) (D : Lp (E →L[ℝ] F) p μ) (h : HasWeakFDerivOn μ ⊤ f D) :
    topBaseL _ (mkTop f D h) = f := by
  rw [topBaseL_apply, mkTop, prev_mk, ContinuousLinearMap.id_apply,
    ← castLpₗᵢ_symm (Measure.restrict_coe_opens_top μ), LinearIsometryEquiv.apply_symm_apply]

/-- The weak derivative of `mkTop f D h` in `Lᵖ(μ; E →L[ℝ] F)` is `D`. -/
theorem topWeakFDerivL_mkTop (f : Lp F p μ) (D : Lp (E →L[ℝ] F) p μ)
    (h : HasWeakFDerivOn μ ⊤ f D) : topWeakFDerivL _ (mkTop f D h) = D := by
  rw [topWeakFDerivL_apply, mkTop, weakFDeriv_mk,
    ← castLpₗᵢ_symm (Measure.restrict_coe_opens_top μ), LinearIsometryEquiv.apply_symm_apply]

end Field

section Convolution

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Mollification maps `Lᵖ` into the first-order Sobolev space.** For `p < ∞`, the convolution
of a field in `Lᵖ(μ; F)` with a compactly supported `C¹` scalar kernel `ρ` has a weak derivative
in `Lᵖ`, namely the convolution of `f` with the derivative of `ρ`. -/
theorem exists_topBaseL_eq_convolutionLp (hp : p ≠ ∞) {ρ : E → ℝ} (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ 1 ρ) (f : Lp F p μ) :
    ∃ w : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
      topBaseL _ w = convolutionLp hp ρ μ f ∧
        ⇑(weakFDeriv _ w) =ᵐ[μ]
          fderiv ℝ ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E, μ] (f : E → F) := by
  have hf : LocallyIntegrable f μ := (Lp.memLp f).locallyIntegrable Fact.out
  have hρi : Integrable ρ μ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hρ'i : Integrable (fderiv ℝ ρ) μ :=
    (hρ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hρc.fderiv ℝ)
  -- The derivative of `ρ ⋆ f` is `Dρ ⋆ f`, which is in `Lᵖ` by Young's inequality.
  have hd (x : E) := hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ hf x
  have hDg : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] f) =
      fderiv ℝ ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E, μ] (f : E → F) :=
    funext fun x ↦ (hd x).fderiv
  obtain ⟨w, hw, hwD⟩ := exists_prev_ae_eq_and_weakFDeriv_ae_eq_of_differentiableOn
    (mu := μ) (Omega := ⊤) (p := p) (g := ρ ⋆[lsmul ℝ ℝ, μ] f)
    (fun x _ ↦ (hd x).differentiableAt)
    (by simpa using hρi.memLp_convolution (lsmul ℝ ℝ) (Lp.memLp f) Fact.out)
    (by simpa [hDg] using
      hρ'i.memLp_convolution ((lsmul ℝ ℝ).precompL E) (Lp.memLp f) Fact.out)
  refine ⟨w, Lp.ext ?_, ?_⟩
  · rw [coeFn_topBaseL]
    exact (hw.filter_mono Measure.ae_le_ae_restrict_coe_opens_top).trans
      (convolutionLp_ae_eq_convolution_coeFn hp hρi f).symm
  · rw [← hDg]
    exact hwD.filter_mono Measure.ae_le_ae_restrict_coe_opens_top

end Convolution

end TauCeti.WeakDerivStep
