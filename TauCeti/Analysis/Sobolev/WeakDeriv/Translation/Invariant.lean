/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Translation-invariant operators commute with weak derivatives

Let `T : Lᵖ(μ; F) → Lᵠ(μ; G)`, `1 ≤ p, q < ∞`, be a bounded operator that commutes with
translations, such as a convolution operator, a Fourier multiplier or the Leray projection. If
`f ∈ Lᵖ` has weak derivative `f' ∈ Lᵖ` in the direction `v` on the whole space, then `T f` has weak
derivative `T f'` in the direction `v` (`TauCeti.HasWeakLineDerivOn.map_of_translateLp`).
Consequently `T` maps functions in `Lᵖ` with a weak derivative in `Lᵖ` to functions in `Lᵠ` with
a weak derivative in `Lᵠ` (`TauCeti.HasWeakFDerivOn.exists_map_of_translateLp`).

For locally integrable `u` and `u'`, `u'` is the weak derivative of `u` in the direction `v` on the
whole space exactly when `∂ᵥρ ⋆ u = ρ ⋆ u'` for every smooth compactly supported `ρ`
(`TauCeti.hasWeakLineDerivOn_top_iff_convolution`), because the value of `ρ ⋆ u` at `x` is the
pairing of `u` with the test function `t ↦ ρ (x - t)`. The operator `T` commutes with
convolutions (`ContinuousLinearMap.map_convolutionLp`), so it preserves these identities in `Lᵖ`.
They hold at every point because both sides are continuous.

## References

* L. Hörmander, *Estimates for translation invariant operators in `Lᵖ` spaces*, Acta Math. 104
  (1960), 93–140.
-/

public section

namespace TauCeti

open MeasureTheory Set TopologicalSpace ContinuousLinearMap
open scoped ContDiff Convolution Distributions ENNReal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure E} [μ.IsAddHaarMeasure] {v : E}

/-- **Weak derivatives on the whole space through convolutions.** For locally integrable `u` and
`u'`, `u'` is the weak derivative of `u` in the direction `v` on the whole space exactly when
`∂ᵥρ ⋆ u = ρ ⋆ u'` for every smooth compactly supported function `ρ`. -/
theorem hasWeakLineDerivOn_top_iff_convolution [CompleteSpace F] {u u' : E → F}
    (hu : LocallyIntegrable u μ) (hu' : LocallyIntegrable u' μ) :
    HasWeakLineDerivOn μ ⊤ u u' v ↔
      ∀ ρ : E → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
        (fun x ↦ fderiv ℝ ρ x v) ⋆[lsmul ℝ ℝ, μ] u = ρ ⋆[lsmul ℝ ℝ, μ] u' := by
  refine ⟨fun h ρ hρ hρc ↦ funext fun x ↦ ?_, fun h ↦ ?_⟩
  · have := h.integral_lineDeriv_smul_eq_neg_integral_smul
      (reflectTranslateTestFunction ρ x hρ hρc fun _ _ ↦ Opens.mem_top _)
    simp only [lineDeriv_reflectTranslateTestFunction, reflectTranslateTestFunction_apply,
      neg_smul, integral_neg, neg_inj] at this
    simpa only [convolution_lsmul_swap] using this
  · refine (hasWeakLineDerivOn_iff (hu.locallyIntegrableOn _) (hu'.locallyIntegrableOn _)).2
      fun φ hφ hφc _ ↦ ?_
    -- Evaluate the identity for the reflection `t ↦ φ (0 - t)` at the origin.
    let ρ : 𝓓((⊤ : Opens E), ℝ) :=
      reflectTranslateTestFunction φ 0 hφ hφc fun _ _ ↦ Opens.mem_top _
    have := congrFun (h ρ ρ.contDiff ρ.hasCompactSupport) 0
    simp only [ρ, convolution_lsmul_swap, fderiv_reflectTranslateTestFunction,
      reflectTranslateTestFunction_apply, sub_sub_cancel, neg_apply, neg_smul,
      integral_neg] at this
    simp only [(hφ.differentiable (by simp) _).lineDeriv_eq_fderiv, ← this, neg_neg]

/-- **Bounded operators that commute with translations commute with weak derivatives.** Let
`T : Lᵖ → Lᵠ`, `p, q < ∞`, satisfy `T (g(· + a)) = (T g)(· + a)` for every `a`. If `f ∈ Lᵖ` has
weak derivative `f' ∈ Lᵖ` in the direction `v` on the whole space, then `T f` has weak derivative
`T f'` in the direction `v`. -/
theorem HasWeakLineDerivOn.map_of_translateLp [CompleteSpace G] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {f f' : Lp F p μ} (h : HasWeakLineDerivOn μ ⊤ f f' v)
    (T : Lp F p μ →L[ℝ] Lp G q μ)
    (hT : ∀ a g, T (μ.translateLp p a g) = μ.translateLp q a (T g)) (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    HasWeakLineDerivOn μ ⊤ (T f) (T f') v := by
  have := h.completeSpace
  have hF (g : Lp F p μ) : LocallyIntegrable g μ := (Lp.memLp g).locallyIntegrable Fact.out
  have hG (g : Lp G q μ) : LocallyIntegrable g μ := (Lp.memLp g).locallyIntegrable Fact.out
  rw [hasWeakLineDerivOn_top_iff_convolution (hF _) (hF _)] at h
  rw [hasWeakLineDerivOn_top_iff_convolution (hG _) (hG _)]
  intro ρ hρ hρc
  have hd : Continuous fun x ↦ fderiv ℝ ρ x v :=
    (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x ↦ fderiv ℝ ρ x v := hρc.fderiv_apply ℝ v
  have hρi := hρ.continuous.integrable_of_hasCompactSupport (μ := μ) hρc
  have hdi := hd.integrable_of_hasCompactSupport (μ := μ) hdc
  -- The identity `∂ᵥρ ⋆ f = ρ ⋆ f'` holds in `Lᵖ`, so `T` carries it to `Lᵠ`.
  have hLp : convolutionLp hp (fun x ↦ fderiv ℝ ρ x v) μ f = convolutionLp hp ρ μ f' := by
    refine Lp.ext ((convolutionLp_ae_eq_convolution_coeFn hp hdi f).trans ?_)
    rw [h ρ hρ hρc]
    exact (convolutionLp_ae_eq_convolution_coeFn hp hρi f').symm
  have hT' := congrArg T hLp
  rw [T.map_convolutionLp hT hp hq, T.map_convolutionLp hT hp hq] at hT'
  -- Both sides of the transported identity are continuous, so it holds at every point.
  refine ((hdc.continuous_convolution_left _ hd (hG _)).ae_eq_iff_eq μ
    (hρc.continuous_convolution_left _ hρ.continuous (hG _))).1 ?_
  exact (convolutionLp_ae_eq_convolution_coeFn hq hdi _).symm.trans
    (hT' ▸ convolutionLp_ae_eq_convolution_coeFn hq hρi _)

/-- **Bounded operators that commute with translations map `W^{1,p}` to `W^{1,q}`.** Let
`T : Lᵖ → Lᵠ`, `p, q < ∞`, commute with translations, and let `f ∈ Lᵖ` have weak derivative
`D ∈ Lᵖ` on the whole space. Then `T f` has a weak derivative `D' ∈ Lᵠ`, obtained by applying `T`
to each directional derivative: `D' w = T (D w)` for every direction `w`. -/
theorem HasWeakFDerivOn.exists_map_of_translateLp [CompleteSpace G] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {f : Lp F p μ} {D : Lp (E →L[ℝ] F) p μ} (h : HasWeakFDerivOn μ ⊤ f D)
    (T : Lp F p μ →L[ℝ] Lp G q μ)
    (hT : ∀ a g, T (μ.translateLp p a g) = μ.translateLp q a (T g)) (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    ∃ D' : Lp (E →L[ℝ] G) q μ, HasWeakFDerivOn μ ⊤ (T f) D' ∧
      ∀ w, (ContinuousLinearMap.apply ℝ G w).compLpL q μ D' =
        T ((ContinuousLinearMap.apply ℝ F w).compLpL p μ D) := by
  -- The directional weak derivatives of `T f`.
  have hline (w : E) : HasWeakLineDerivOn μ ⊤ (T f)
      (T ((ContinuousLinearMap.apply ℝ F w).compLpL p μ D)) w :=
    ((h.hasWeakLineDerivOn w).congr_ae_deriv (ae_restrict_of_ae
      ((ContinuousLinearMap.apply ℝ F w).coeFn_compLpL D).symm)).map_of_translateLp T hT hp hq
  -- Assemble them along a basis of directions.
  let b := Module.finBasis ℝ E
  let d i := T ((ContinuousLinearMap.apply ℝ F (b i)).compLpL p μ D)
  let L i : G →L[ℝ] E →L[ℝ] G := smulRightL ℝ ℝ ℝ E G (b.coord i).toContinuousLinearMap
  have hD' (j) : ⇑(d j) =ᵐ[μ] fun x ↦ (∑ i, (L i).compLpL q μ (d i)) x (b j) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ (L i).compLpL q μ (d i),
      ae_all_iff.2 fun i ↦ (L i).coeFn_compLpL (d i)] with x hsum hx
    simp only [hsum, hx]
    simp [L, Finsupp.single_apply]
  have hfd : HasWeakFDerivOn μ ⊤ (T f) (∑ i, (L i).compLpL q μ (d i) : Lp (E →L[ℝ] G) q μ) :=
    b.hasWeakFDerivOn_of_forall
      (((Lp.memLp _).locallyIntegrable Fact.out).locallyIntegrableOn _)
      fun j ↦ (hline (b j)).congr_ae_deriv (ae_restrict_of_ae (hD' j))
  refine ⟨_, hfd, fun w ↦ Lp.ext ?_⟩
  refine ((ContinuousLinearMap.apply ℝ G w).coeFn_compLpL _).trans ?_
  simpa using (hfd.hasWeakLineDerivOn w).ae_eq (hline w)

end TauCeti
