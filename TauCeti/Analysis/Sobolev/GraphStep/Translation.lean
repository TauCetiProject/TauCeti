/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient

/-!
# Translation of first-order Sobolev fields on the whole space

For an additive Haar measure on a finite-dimensional real normed space `E`, translation by a
vector `h` acts on the first-order weak-derivative graph
`W^{1,p}(E, F) = TauCeti.WeakDerivStep mu ⊤ p (id)` over `Lᵖ(E, F)`: it sends `u` to
`x ↦ u (x + h)` and its weak derivative `Du` to `x ↦ Du (x + h)`
(`TauCeti.HasWeakFDerivOn.translateLp`). Since both components are translated by the same `Lᵖ`
isometry, the result is a linear isometric equivalence of the graph space
(`TauCeti.WeakDerivStep.translateLIE`), with inverse translation by `-h`. The field itself moves in
`Lᵖ` by at most `‖h‖` times its Sobolev norm, `‖u(· + h) - u‖ₚ ≤ ‖h‖ ‖u‖_{W^{1,p}}`
(`TauCeti.WeakDerivStep.norm_translateLp_topBaseL_sub_le`).

On the line, translation moves the coefficient of a first-order operator along with the field, so
it identifies operators that agree after a shift of the variable, as in the splicing of operators
along a long neck.

## Main declarations

* `TauCeti.WeakDerivStep.translateLIE`: translation by `h` on `W^{1,p}(E, F)`.
* `TauCeti.WeakDerivStep.prev_translateLIE`, `TauCeti.WeakDerivStep.weakFDeriv_translateLIE`:
  it translates the field and its weak derivative in `Lᵖ`.
* `TauCeti.WeakDerivStep.topBaseL_translateLIE`,
  `TauCeti.WeakDerivStep.topWeakFDerivL_translateLIE`: the same for the field and its weak
  derivative as classes in `Lᵖ(mu)`.
* `TauCeti.WeakDerivStep.norm_translateLp_topBaseL_sub_le_norm_topWeakFDerivL`,
  `TauCeti.WeakDerivStep.norm_translateLp_topBaseL_sub_le`: the translation estimate in `W^{1,p}`,
  by the `Lᵖ` norm of the weak derivative and by the Sobolev norm.

## References

* L. C. Evans, *Partial Differential Equations*, §5.3.1 (translation of Sobolev functions).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.WeakDerivStep

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance graphStepTranslation_isAddHaarMeasure :
    (mu.restrict ((⊤ : Opens E) : Set E)).IsAddHaarMeasure := by
  rw [Opens.coe_top, Measure.restrict_univ]
  infer_instance

/-- Translation by `h` on `W^{1,p}(E, F)` as a bounded linear map; it is packaged as the linear
isometric equivalence `TauCeti.WeakDerivStep.translateLIE`. -/
private def translateL (h : E) :
    WeakDerivStep mu ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))
      →L[ℝ] WeakDerivStep mu ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E)))) :=
  ContinuousLinearMap.codRestrict
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      (((((mu.restrict ((⊤ : Opens E) : Set E)).translateLp p h :
          Lp F p _ ≃ₗᵢ[ℝ] Lp F p _).toContinuousLinearEquiv.toContinuousLinearMap).comp
          (prevL _)).prod
        ((((mu.restrict ((⊤ : Opens E) : Set E)).translateLp p h :
          Lp (E →L[ℝ] F) p _ ≃ₗᵢ[ℝ] Lp (E →L[ℝ] F) p _
            ).toContinuousLinearEquiv.toContinuousLinearMap).comp (weakFDerivL _))))
    _ fun u ↦ (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).mpr (by
      simpa [-Opens.coe_top] using (hasWeakFDerivOn_base_prev _ u).translateLp h)

private theorem prev_translateL (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    prev _ (translateL h u) = (mu.restrict ((⊤ : Opens E) : Set E)).translateLp p h (prev _ u) := by
  simp [-Opens.coe_top, prev_coe, translateL]

private theorem weakFDeriv_translateL (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    weakFDeriv _ (translateL h u) =
      (mu.restrict ((⊤ : Opens E) : Set E)).translateLp p h (weakFDeriv _ u) := by
  simp [-Opens.coe_top, weakFDeriv_coe, translateL]

private theorem translateL_neg_translateL (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    translateL (-h) (translateL h u) = u := by
  refine ext_prev_weakFDeriv ?_ ?_
  · rw [prev_translateL, prev_translateL, ← Measure.translateLp_symm,
      LinearIsometryEquiv.symm_apply_apply]
  · rw [weakFDeriv_translateL, weakFDeriv_translateL, ← Measure.translateLp_symm,
      LinearIsometryEquiv.symm_apply_apply]

private theorem norm_translateL (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    ‖translateL h u‖ = ‖u‖ := by
  have h₁ : ‖prev _ (translateL h u)‖ = ‖prev _ u‖ := by
    rw [prev_translateL]
    exact LinearIsometryEquiv.norm_map _ _
  have h₂ : ‖weakFDeriv _ (translateL h u)‖ = ‖weakFDeriv _ u‖ := by
    rw [weakFDeriv_translateL]
    exact LinearIsometryEquiv.norm_map _ _
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq,
    norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq, h₁, h₂]

/-- **Translation on `W^{1,p}(E, F)`.** Translation by `h` sends a field `u` with weak derivative
`Du` to `x ↦ u (x + h)`, with weak derivative `x ↦ Du (x + h)`. It is a linear isometric
equivalence of the graph space, with inverse translation by `-h`
(`TauCeti.WeakDerivStep.translateLIE_symm`). -/
def translateLIE (h : E) :
    WeakDerivStep mu ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))
      ≃ₗᵢ[ℝ] WeakDerivStep mu ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E)))) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (translateL h).toLinearMap
      norm_map' := norm_translateL h }
    fun u ↦ ⟨translateL (-h) u, by simpa using translateL_neg_translateL (-h) u⟩

private theorem translateLIE_apply (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    translateLIE h u = translateL h u :=
  rfl

/-- Translation translates the field in `Lᵖ`. -/
theorem prev_translateLIE (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    prev _ (translateLIE h u) =
      (mu.restrict ((⊤ : Opens E) : Set E)).translateLp p h (prev _ u) :=
  prev_translateL h u

/-- Translation translates the weak derivative in `Lᵖ`. -/
theorem weakFDeriv_translateLIE (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    weakFDeriv _ (translateLIE h u) =
      (mu.restrict ((⊤ : Opens E) : Set E)).translateLp p h (weakFDeriv _ u) :=
  weakFDeriv_translateL h u

/-- The translated field is represented almost everywhere by `x ↦ u (x + h)`. -/
theorem prev_translateLIE_ae (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    ⇑(prev _ (translateLIE h u)) =ᵐ[mu.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ prev _ u (x + h) := by
  rw [prev_translateLIE]
  exact Measure.coeFn_translateLp h _

/-- The translated weak derivative is represented almost everywhere by `x ↦ Du (x + h)`. -/
theorem weakFDeriv_translateLIE_ae (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    ⇑(weakFDeriv _ (translateLIE h u)) =ᵐ[mu.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ weakFDeriv _ u (x + h) := by
  rw [weakFDeriv_translateLIE]
  exact Measure.coeFn_translateLp h _

/-- Translation translates the field as a class in `Lᵖ(mu)`. -/
theorem topBaseL_translateLIE (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    topBaseL _ (translateLIE h u) = mu.translateLp p h (topBaseL _ u) := by
  have hae : ae (mu.restrict ((⊤ : Opens E) : Set E)) = ae mu := by
    rw [Measure.restrict_coe_opens_top]
  refine Lp.ext ?_
  filter_upwards [(prev_translateLIE_ae h u).filter_mono hae.ge,
    Measure.coeFn_translateLp (mu := mu) h (topBaseL _ u)] with x hx₁ hx₂
  rw [hx₂]
  simp only [coeFn_topBaseL, ContinuousLinearMap.id_apply, Function.comp_apply]
  exact hx₁

/-- Translation translates the weak derivative as a class in `Lᵖ(mu)`. -/
theorem topWeakFDerivL_translateLIE (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    topWeakFDerivL _ (translateLIE h u) = mu.translateLp p h (topWeakFDerivL _ u) := by
  have hae : ae (mu.restrict ((⊤ : Opens E) : Set E)) = ae mu := by
    rw [Measure.restrict_coe_opens_top]
  refine Lp.ext ?_
  filter_upwards [(weakFDeriv_translateLIE_ae h u).filter_mono hae.ge,
    Measure.coeFn_translateLp (mu := mu) h (topWeakFDerivL _ u)] with x hx₁ hx₂
  rw [hx₂]
  simp only [coeFn_topWeakFDerivL, Function.comp_apply]
  exact hx₁

/-- The inverse of translation by `h` is translation by `-h`. -/
@[simp]
theorem translateLIE_symm (h : E) :
    (translateLIE (F := F) (mu := mu) (p := p) h).symm = translateLIE (-h) :=
  LinearIsometryEquiv.ext fun u ↦ by
    refine (translateLIE (F := F) (mu := mu) (p := p) h).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, translateLIE_apply, translateLIE_apply]
    simpa using (translateL_neg_translateL (-h) u).symm

/-- **The translation estimate in `W^{1,p}`, by the weak derivative.** On the whole space,
translating a first-order Sobolev field by `h` moves it in `Lᵖ` by at most `‖h‖` times the `Lᵖ`
norm of its weak derivative: `‖u(· + h) - u‖ₚ ≤ ‖h‖ ‖Du‖ₚ`, for every `1 ≤ p ≤ ∞` and every
Banach space `F`. -/
theorem norm_translateLp_topBaseL_sub_le_norm_topWeakFDerivL (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    ‖mu.translateLp p h (topBaseL _ u) - topBaseL _ u‖ ≤ ‖h‖ * ‖topWeakFDerivL _ u‖ := by
  set D := topWeakFDerivL _ u
  have hD : AEStronglyMeasurable (fun x ↦ D x h) mu :=
    (ContinuousLinearMap.apply ℝ F h).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable D)
  have key :
      ‖mu.translateLp p h (topBaseL _ u) - topBaseL _ u‖ₑ ≤ ENNReal.ofReal ‖h‖ * ‖D‖ₑ := by
    rw [Measure.enorm_translateLp_sub, Lp.eNorm_def]
    refine (((hasWeakFDerivOn_topBaseL _ u).hasWeakLineDerivOn h).eLpNorm_comp_add_sub_le
      Fact.out).trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hD (ae_of_all _ fun x ↦ ?_) p)
    rw [mul_comm]
    exact (D x).le_opNorm h
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg h)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- **The translation estimate in `W^{1,p}`.** On the whole space, translating a first-order Sobolev
field by `h` moves it in `Lᵖ` by at most `‖h‖` times its Sobolev norm:
`‖u(· + h) - u‖ₚ ≤ ‖h‖ ‖u‖_{W^{1,p}}`, for every `1 ≤ p ≤ ∞` and every Banach space `F`. -/
theorem norm_translateLp_topBaseL_sub_le (h : E)
    (u : WeakDerivStep mu ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict ((⊤ : Opens E) : Set E))))) :
    ‖mu.translateLp p h (topBaseL _ u) - topBaseL _ u‖ ≤ ‖h‖ * ‖u‖ :=
  (norm_translateLp_topBaseL_sub_le_norm_topWeakFDerivL h u).trans (mul_le_mul_of_nonneg_left
    ((norm_topWeakFDerivL _ u).trans_le (norm_weakFDeriv_le _ u)) (norm_nonneg h))

end TauCeti.WeakDerivStep
