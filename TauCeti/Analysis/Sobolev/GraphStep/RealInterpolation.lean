/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient

/-!
# The couple of `Lᵖ` and the first-order Sobolev space

For a measure `μ` on a finite-dimensional real normed space `E`, a real Banach space `F` and
`1 ≤ p ≤ ∞`, the first-order Sobolev space `W^{1,p}(μ; F)` is the whole-space weak-derivative graph
`TauCeti.WeakDerivStep μ ⊤ p id` over `Lᵖ(μ; F)`. Taking the field of an element,
`TauCeti.WeakDerivStep.topBaseL`, embeds it in `Lᵖ(μ; F)` without increasing norms. With `Lᵖ(μ; F)`
as the common ambient space this gives the compatible couple
`(Lᵖ(μ; F), W^{1,p}(μ; F))` (`TauCeti.CompatibleCouple.lpWeakDerivStep`). Its real interpolation
spaces `(Lᵖ, W^{1,p})_{s,p}`, `0 < s < 1`, are compared with the fractional Sobolev spaces
`W^{s,p}`.

The sum `Lᵖ + W^{1,p}` is `Lᵖ` with its own norm, and a decomposition of `f ∈ Lᵖ` is determined by
its Sobolev part `u`, so Peetre's `K`-functional is

`K(t, f) = inf_u (‖f - u‖ₚ + t ‖u‖_{W^{1,p}})`

(`TauCeti.CompatibleCouple.kFunctional_lpWeakDerivStep_fstToSum`). On the whole space with an
additive Haar measure, a Sobolev function satisfies the translation estimate
`‖u(· + h) - u‖ₚ ≤ ‖h‖ ‖u‖_{W^{1,p}}`
(`TauCeti.WeakDerivStep.norm_translateLp_topBaseL_sub_le`), and an `Lᵖ` function moves by at most
twice its norm. Applied to the two parts of a decomposition this bounds the translation increments
of `f` by the `K`-functional at the length of the step,

`‖f(· + h) - f‖ₚ ≤ 2 K(‖h‖, f)`

(`TauCeti.CompatibleCouple.norm_translateLp_sub_le_kFunctional_lpWeakDerivStep`), for every
`1 ≤ p ≤ ∞` and every Banach space `F`. Integrated against `‖h‖ ^ -(d + s p)`, this bound gives
the continuous inclusion of the real interpolation space in the fractional Sobolev space,
`TauCeti.FractionalSobolev.ofKMethod`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, §3.1 (the `K`-functional).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Chapter 2 (Banach-valued fractional Sobolev spaces) and Appendix C (the real
  method).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace WeakDerivStep

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The translation estimate in `W^{1,p}`.** On the whole space, translating a first-order Sobolev
field by `h` moves it in `Lᵖ` by at most `‖h‖` times its Sobolev norm:
`‖u(· + h) - u‖ₚ ≤ ‖h‖ ‖u‖_{W^{1,p}}`, for every `1 ≤ p ≤ ∞` and every Banach space `F`. -/
theorem norm_translateLp_topBaseL_sub_le (h : E)
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    ‖μ.translateLp p h (topBaseL _ u) - topBaseL _ u‖ ≤ ‖h‖ * ‖u‖ := by
  set D := topWeakFDerivL _ u
  have hD : AEStronglyMeasurable (fun x ↦ D x h) μ :=
    (ContinuousLinearMap.apply ℝ F h).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable D)
  have key : ‖μ.translateLp p h (topBaseL _ u) - topBaseL _ u‖ₑ ≤ ENNReal.ofReal (‖h‖ * ‖u‖) := by
    calc ‖μ.translateLp p h (topBaseL _ u) - topBaseL _ u‖ₑ
        ≤ eLpNorm (fun x ↦ D x h) p μ := by
          rw [Measure.enorm_translateLp_sub]
          exact ((hasWeakFDerivOn_topBaseL _ u).hasWeakLineDerivOn h).eLpNorm_comp_add_sub_le
            Fact.out
      _ ≤ ENNReal.ofReal ‖h‖ * eLpNorm D p μ :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul hD (ae_of_all _ fun x ↦ by
            rw [mul_comm]
            exact (D x).le_opNorm h) p
      _ ≤ ENNReal.ofReal (‖h‖ * ‖u‖) := by
          rw [ENNReal.ofReal_mul (norm_nonneg h), ← Lp.eNorm_def, ← ofReal_norm]
          gcongr
          exact (norm_topWeakFDerivL _ u).trans_le (norm_weakFDeriv_le _ u)
  rw [← ofReal_norm] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

end WeakDerivStep

namespace CompatibleCouple

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section FiniteOnCompacts

variable [IsFiniteMeasureOnCompacts μ]

variable (F μ p) in
/-- The compatible couple `(Lᵖ(μ; F), W^{1,p}(μ; F))` in the common ambient space `Lᵖ(μ; F)`: the
first space embeds by the identity and the first-order Sobolev space, the whole-space
weak-derivative graph over `Lᵖ(μ; F)`, by its field `TauCeti.WeakDerivStep.topBaseL`. -/
def lpWeakDerivStep : CompatibleCouple ℝ (Lp F p μ)
    (WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))))
    (Lp F p μ) where
  embed₀ := ContinuousLinearMap.id ℝ _
  embed₁ := WeakDerivStep.topBaseL _
  embed₀_injective := Function.injective_id
  embed₁_injective := WeakDerivStep.topBaseL_injective Function.injective_id

@[simp]
theorem lpWeakDerivStep_embed₀ (f : Lp F p μ) : (lpWeakDerivStep F μ p).embed₀ f = f :=
  (rfl)

theorem lpWeakDerivStep_embed₁
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).embed₁ u = WeakDerivStep.topBaseL _ u :=
  (rfl)

private theorem lpWeakDerivStep_embed₀_topBaseL
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).embed₀ (WeakDerivStep.topBaseL _ u) =
      (lpWeakDerivStep F μ p).embed₁ u := by
  rw [lpWeakDerivStep_embed₀, lpWeakDerivStep_embed₁]

/-- A Sobolev field and the corresponding element of `W^{1,p}` are the same element of the sum
space `Lᵖ + W^{1,p}`. -/
theorem fstToSum_topBaseL_lpWeakDerivStep
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).fstToSum (WeakDerivStep.topBaseL _ u) =
      (lpWeakDerivStep F μ p).sndToSum u :=
  fstToSum_eq_sndToSum (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL u

/-- Every element of the sum space `Lᵖ + W^{1,p}` comes from its image in the ambient space
`Lᵖ(μ; F)`. -/
theorem fstToSum_sumSpaceEmbed_lpWeakDerivStep (v : (lpWeakDerivStep F μ p).SumSpace) :
    (lpWeakDerivStep F μ p).fstToSum ((lpWeakDerivStep F μ p).sumSpaceEmbed v) = v :=
  (lpWeakDerivStep F μ p).sumSpace_ext (sumSpaceEmbed_fstToSum _ _)

/-- **The sum norm of `Lᵖ + W^{1,p}`.** The sum space is `Lᵖ(μ; F)` with its own norm. -/
theorem norm_lpWeakDerivStep_fstToSum (f : Lp F p μ) :
    ‖(lpWeakDerivStep F μ p).fstToSum f‖ = ‖f‖ :=
  norm_fstToSum_of_norm_le (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL
    (fun u ↦ (WeakDerivStep.norm_topBaseL _ u).trans_le (WeakDerivStep.norm_prev_le _ u)) f

/-- **The `K`-functional of `(Lᵖ, W^{1,p})`.** For `t ≥ 0`, a decomposition of `f ∈ Lᵖ` is
determined by its Sobolev part, and `K(t, f) = inf_u (‖f - u‖ₚ + t ‖u‖_{W^{1,p}})`. -/
theorem kFunctional_lpWeakDerivStep_fstToSum {t : ℝ} (ht : 0 ≤ t) (f : Lp F p μ) :
    (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) =
      ⨅ u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
        ‖f - WeakDerivStep.topBaseL _ u‖ + t * ‖u‖ :=
  kFunctional_fstToSum_eq_iInf (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL ht f

end FiniteOnCompacts

/-- **Translation increments are controlled by the `K`-functional.** On the whole space with an
additive Haar measure, for every `1 ≤ p ≤ ∞` and every Banach space `F`, translating `f ∈ Lᵖ(μ; F)`
by `h` moves it by at most twice the `K`-functional of `(Lᵖ, W^{1,p})` at the length of the step:
`‖f(· + h) - f‖ₚ ≤ 2 K(‖h‖, f)`. -/
theorem norm_translateLp_sub_le_kFunctional_lpWeakDerivStep [μ.IsAddHaarMeasure] (h : E)
    (f : Lp F p μ) :
    ‖μ.translateLp p h f - f‖ ≤
      2 * (lpWeakDerivStep F μ p).kFunctional ‖h‖ ((lpWeakDerivStep F μ p).fstToSum f) := by
  rw [← div_le_iff₀' two_pos]
  refine (le_kFunctional_iff (norm_nonneg h)).2 fun g u hgu ↦ ?_
  -- the decomposition reads `f = g + u` in `Lᵖ(μ; F)`
  have hf : f = g + WeakDerivStep.topBaseL _ u := (lpWeakDerivStep F μ p).fstToSum_injective <| by
    rw [map_add, fstToSum_topBaseL_lpWeakDerivStep, hgu]
  have hg : ‖μ.translateLp p h g - g‖ ≤ 2 * ‖g‖ :=
    (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map, two_mul])
  have hu := WeakDerivStep.norm_translateLp_topBaseL_sub_le h u
  have hsplit : μ.translateLp p h f - f =
      (μ.translateLp p h g - g) +
        (μ.translateLp p h (WeakDerivStep.topBaseL _ u) - WeakDerivStep.topBaseL _ u) := by
    rw [hf, map_add]
    abel
  have hle : ‖μ.translateLp p h f - f‖ ≤ 2 * ‖g‖ + ‖h‖ * ‖u‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hg hu)
  have hhu : 0 ≤ ‖h‖ * ‖u‖ := by positivity
  rw [div_le_iff₀' two_pos]
  linarith

end CompatibleCouple

end TauCeti
