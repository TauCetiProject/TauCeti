/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.Multidimensional
import TauCeti.Probability.BrownianMotion.Predictable

/-!
# Itô's formula for Brownian motion

For a `C²` function `f : ℝ → ℝ` and a pre-Brownian motion `W` relative to a filtration with
almost surely continuous paths, every Itô integral `I` of `f' (W)` against `W` satisfies, almost
surely and simultaneously for all times `t`,

`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`

(`TauCeti.Probability.IsItoIntegral.ito_formula`). If `f' (W)` is predictable, such an integral
exists, is strongly progressive and is a local martingale on the raw filtration
(`TauCeti.Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_ito_formula`). No growth
bound or moment assumption on `f` or its derivatives, and no usual conditions on the filtration,
are needed. For `f x = x²` this reads `W t ^ 2 = 2 ∫_0^t W dW + t`.

For a second primitive the formula expresses the time integral `∫_(0,t] f (W s) ds` of a continuous
function `f` through the stochastic integral of a primitive of `f`
(`TauCeti.Probability.IsItoIntegral.ae_integral_comp_eq`). If this primitive is bounded, it follows
that the time integral has a second moment of order `t`
(`TauCeti.Probability.IsFilteredPreBrownianReal.lintegral_eNorm_integral_comp_sq_le`).

The formula is the case of one Brownian coordinate without drift of Itô's formula for Brownian
motion with drift in a normed space (`TauCeti.Probability.IsFilteredPreBrownianVector.ito_formula`).

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W I : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}

namespace IsItoIntegral

/-- **Itô's formula for Brownian motion.** Let `W` be a pre-Brownian motion relative to the
filtration with almost surely continuous paths and let `f` be `C²`. Every Itô integral `I` of
`f' (W)` against `W` satisfies, outside one null set and simultaneously for all times `t`,
`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`. No growth or moment condition on `f` is
needed. -/
theorem ito_formula (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hf : ContDiff ℝ 2 f)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I) :
    ∀ᵐ ω ∂P, ∀ t, f (W t ω) = f 0 + I t ω +
      1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hW' : IsFilteredPreBrownianVector ℱ (fun _ : Unit ↦ W) P :=
    isFilteredPreBrownianVector_unique_iff.2 hW
  have h2 (x : ℝ) : fderiv ℝ (fderiv ℝ f) x 1 1 = iteratedDeriv 2 f x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← fderiv_apply_one_eq_deriv,
      ← funext fun y ↦ fderiv_apply_one_eq_deriv (f := f) (x := y),
      (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl 1).fderiv, ContinuousLinearMap.flip_apply]
  have h := hW'.ito_formula (v := fun _ ↦ (1 : ℝ)) (X := W) (b := fun _ _ ↦ 0) (I := fun _ ↦ I)
    (hcont.mono fun ω hω _ ↦ hω) hW.adapted (ae_of_all _ fun _ _ ↦ integrable_zero _ _ _)
    (hW.eval_zero_ae_eq_zero.mono fun ω h0 t ↦ by simp [h0]) hf
    fun _ ↦ by simpa only [fderiv_apply_one_eq_deriv] using hI
  filter_upwards [h, hW.eval_zero_ae_eq_zero] with ω hω h0 t
  simpa only [h0, h2, map_zero, zero_add, Finset.univ_unique, sum_singleton,
    integral_const_mul, one_div] using hω t

/-- **Itô's formula for a second primitive.** Along a pre-Brownian motion `W` with almost surely
continuous paths, the time integral of `f (W)` for a continuous `f` is expressed by an Itô integral
of a primitive of `f`. -/
theorem ae_integral_comp_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hf : Continuous f) (c : ℝ)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ ∫ y in c..W s ω, f y) I) :
    ∀ᵐ ω ∂P, ∀ t, ∫ s, f (W s ω) ∂timeMeasure t =
      2 * ((∫ x in (0 : ℝ)..W t ω, ∫ y in c..x, f y) - I t ω) := by
  let G : ℝ → ℝ := fun x ↦ ∫ y in c..x, f y
  let F : ℝ → ℝ := fun x ↦ ∫ z in (0 : ℝ)..x, G z
  have hG : Continuous G := intervalIntegral.continuous_primitive hf.intervalIntegrable c
  have hG' : deriv G = f := funext fun x ↦ hf.deriv_integral f c x
  have hF' : deriv F = G := funext fun x ↦ hG.deriv_integral G 0 x
  have hF : ContDiff ℝ 2 F := by
    simpa [one_add_one_eq_two] using
      (hf.contDiff_one_primitive c).contDiff_add_one_integral (k := 1) 0
  have hF2 : iteratedDeriv 2 F = f := by rw [iteratedDeriv_succ, iteratedDeriv_one, hF', hG']
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  filter_upwards [ito_formula hW hcont hF (I := I) (by simpa only [hF'] using hI)] with ω hω t
  have h := hω t
  rw [hF2, hF0] at h
  linarith

end IsItoIntegral

/-- The elementary bound `(2 (F - y)) ^ 2 ≤ 8 K ^ 2 w ^ 2 + 8 y ^ 2` for `|F| ≤ K |w|`, in extended
nonnegative reals. -/
private theorem eNorm_two_mul_sub_sq_le {F K w : ℝ} (hF : |F| ≤ K * |w|) (y : ℝ) :
    ‖2 * (F - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (8 * K ^ 2) * ‖w‖ₑ ^ 2 + ENNReal.ofReal 8 * ‖y‖ₑ ^ 2 := by
  have hF2 : F ^ 2 ≤ K ^ 2 * w ^ 2 := by
    simpa only [mul_pow, sq_abs] using sq_le_sq' (abs_le.1 hF).1 (abs_le.1 hF).2
  simp only [Real.enorm_sq_eq_ofReal_sq]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (F + y)])

/-- **Second moment of a time integral.** Let `W` be a pre-Brownian motion relative to the
filtration, with almost surely continuous paths, and let `f` be continuous with a primitive bounded
by `K`. Then the second moment of `∫_(0,T] f (W s) ds` is at most `16 K ^ 2 T`. -/
theorem IsFilteredPreBrownianReal.lintegral_eNorm_integral_comp_sq_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hf : Continuous f) (c : ℝ) {K : ℝ} (hK : ∀ x, |∫ y in c..x, f y| ≤ K) (T : ℝ≥0) :
    ∫⁻ ω, ‖∫ s, f (W s ω) ∂timeMeasure T‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (16 * K ^ 2 * T) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- The time integral depends only on the path, so `W` may be taken predictable.
  obtain ⟨V, hp, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_indist hcont
  obtain ⟨I, hI, -⟩ := (hp.brownianIntegrable_comp (P := P)
    (intervalIntegral.continuous_primitive hf.intervalIntegrable c).measurable
    hK).exists_isItoIntegral hV
  have hVV := (IsItoIntegral.one hVB.cont hV.eval_zero_ae_eq_zero).lintegral_eNorm_sq_le_of_bound hV
    (t := T) (C := 1) (ae_of_all _ fun _ ↦ by simp)
  have hII := hI.lintegral_eNorm_sq_le_of_bound hV (t := T) (ae_of_all _ fun _ ↦ hK _)
  have hpt : ∀ᵐ ω ∂P, ‖∫ s, f (W s ω) ∂timeMeasure T‖ₑ ^ 2 ≤
      ENNReal.ofReal (8 * K ^ 2) * ‖V T ω‖ₑ ^ 2 + ENNReal.ofReal 8 * ‖I T ω‖ₑ ^ 2 := by
    filter_upwards [hI.ae_integral_comp_eq hV hVB.cont hf c, hVW] with ω hω hωW
    simp only [← hωW]
    rw [hω T]
    refine eNorm_two_mul_sub_sq_le ?_ _
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := V T ω)
      (fun x _ ↦ (Real.norm_eq_abs _).trans_le (hK x))
  calc ∫⁻ ω, ‖∫ s, f (W s ω) ∂timeMeasure T‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (8 * K ^ 2) * ‖V T ω‖ₑ ^ 2 +
          ENNReal.ofReal 8 * ‖I T ω‖ₑ ^ 2) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (8 * K ^ 2) * ∫⁻ ω, ‖V T ω‖ₑ ^ 2 ∂P +
          ENNReal.ofReal 8 * ∫⁻ ω, ‖I T ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left' (((hV.adapted.measurable (i := T)).eNorm.pow_const 2).const_mul
          _).aemeasurable, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (8 * K ^ 2) * ENNReal.ofReal (1 ^ 2 * T) +
          ENNReal.ofReal 8 * ENNReal.ofReal (K ^ 2 * T) := by gcongr
    _ = ENNReal.ofReal (16 * K ^ 2 * T) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Existence form of Itô's formula for Brownian motion.** Let `W` be a pre-Brownian motion
relative to the filtration with almost surely continuous paths, and let `f` be `C²` with
`f' (W)` predictable. Then `f' (W)` has a strongly progressive Itô integral `I` against `W`
which is a local martingale on the raw filtration, and outside one null set, for all times `t`,
`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`. -/
theorem IsFilteredPreBrownianReal.exists_isItoIntegral_ito_formula
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hf : ContDiff ℝ 2 f) (hpred : IsStronglyPredictable ℱ fun s ω ↦ deriv f (W s ω)) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I ∧
      IsStronglyProgressive ℱ I ∧ Locally (fun X ↦ Martingale X ℱ P) ℱ I P ∧
      ∀ᵐ ω ∂P, ∀ t, f (W t ω) = f 0 + I t ω +
        1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hloc := hpred.locallyBrownianIntegrable_of_ae_continuous
    (hcont.mono fun ω hω ↦ (hf.continuous_deriv one_le_two).comp hω)
  obtain ⟨I, hI, hprog, hmart⟩ := hloc.exists_isItoIntegral hW
  exact ⟨I, hI, hprog, hmart, hI.ito_formula hW hcont hf⟩

end TauCeti.Probability
