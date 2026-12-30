/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.SizeBias
public import TauCeti.Probability.SizeBias
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Checks for the size-bias identity

`TauCeti.Probability.hasLaw_weighted_toNNReal_iff_forall_boundedContinuous` says that, for `X ≥ 0`
with mean `μ ≠ 0`, the identity `E[X f(X)] = μ E[f(Y)]` holds exactly when `Y` has the size-biased
law of `X`.

* The hypothesis `μ ≠ 0` is needed. For `X = 0` and `Y = 1` the identity holds, as `0 = 0`, but the
  weighted law of `X` is the zero measure, while the law of `Y` is the unit mass at `1`.
* For a Poisson count `W` with rate `r ≠ 0`, the count `W + 1` has the size-biased law, so it
  satisfies the identity for every bounded test function, and its pointwise form.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BoundedContinuousFunction NNReal

public section

namespace TauCeti.Examples.SizeBias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Mean `0`.** The variables `X = 0` and `Y = 1` satisfy the size-bias identity, the law of `X`
weighted by its value is the zero measure, and the law of `Y` is the unit mass at `1`. So `Y` does
not have the weighted law. -/
example [IsProbabilityMeasure P] :
    (∀ f : ℝ →ᵇ ℝ, ∫ _, (0 : ℝ) * f 0 ∂P = (∫ _, (0 : ℝ) ∂P) * ∫ _, f 1 ∂P) ∧
      (P.map fun _ ↦ (0 : ℝ)).weighted Real.toNNReal = 0 ∧
      P.map (fun _ ↦ (1 : ℝ)) = Measure.dirac 1 ∧
      ¬HasLaw (fun _ ↦ (1 : ℝ)) ((P.map fun _ ↦ (0 : ℝ)).weighted Real.toNNReal) P := by
  have h0 : (P.map fun _ ↦ (0 : ℝ)).weighted Real.toNNReal = 0 :=
    Measure.weighted_eq_zero_of_lintegral_eq_zero (by simp)
  have h1 : P.map (fun _ ↦ (1 : ℝ)) = Measure.dirac 1 := by simp
  refine ⟨fun f ↦ by simp, h0, h1, fun h ↦ ?_⟩
  exact IsProbabilityMeasure.ne_zero (Measure.dirac (1 : ℝ)) (h1.symm.trans (h.map_eq.trans h0))

/-- For a Poisson count `W` with rate `r ≠ 0` the count `W + 1` satisfies the size-bias identity
`E[W f(W)] = r E[f(W + 1)]` for every bounded `f`. -/
example {W : Ω → ℕ} {r : ℝ≥0} (hW : HasLaw W (poissonMeasure r) P) (hr : r ≠ 0) {f : ℕ → ℝ}
    (hf : ∃ C, ∀ k, |f k| ≤ C) :
    ∫ ω, (W ω : ℝ) * f (W ω) ∂P = r * ∫ ω, f (W ω + 1) ∂P :=
  (hW.hasLaw_map_succ_poissonMeasure_iff_forall_bounded hr).1
    ((hasLaw_map (by fun_prop : Measurable Nat.succ).aemeasurable).comp hW) f hf

/-- For a Poisson count `W` with rate `r ≠ 0` the count `W + 1` has the size-biased law, so
`E[W] P(W + 1 = k) = k P(W = k)` for every `k`. -/
example {W : Ω → ℕ} {r : ℝ≥0} (hW : HasLaw W (poissonMeasure r) P) (hr : r ≠ 0) (k : ℕ) :
    (∫ ω, (W ω : ℝ) ∂P) * P.real {ω | W ω + 1 = k} = k * P.real {ω | W ω = k} := by
  have := hW.isProbabilityMeasure
  have hmean := hW.integral_natCast_poissonMeasure
  have hlaw := hW.succ_poissonMeasure hr
  rw [← hW.map_eq] at hlaw
  exact (hasLaw_weighted_natCast_iff_forall_singleton
    (hmean.trans_ne (NNReal.coe_ne_zero.2 hr)) hlaw.aemeasurable).1 hlaw k

end TauCeti.Examples.SizeBias
