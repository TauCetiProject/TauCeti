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
* For a Poisson count `W` with rate `r ≠ 0`, the identity holds exactly when `Y` has the law of
  `W + 1`. In particular `W + 1` itself satisfies it.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BoundedContinuousFunction NNReal

public section

namespace TauCeti.Examples.SizeBias

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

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

/-- A Poisson count with rate `r` has mean `r`. -/
private theorem integral_natCast_eq {W : Ω → ℕ} {r : ℝ≥0} (hW : HasLaw W (poissonMeasure r) P) :
    ∫ ω, (W ω : ℝ) ∂P = r :=
  (hW.integral_comp (f := fun n : ℕ ↦ (n : ℝ)) .of_discrete).trans
    (integral_natCast_poissonMeasure r)

/-- **Poisson counts.** For a Poisson count `W` with rate `r ≠ 0`, a variable `Y` satisfies the
size-bias identity `E[W f(W)] = r E[f(Y)]` exactly when it has the law of `W + 1`. -/
theorem forall_integral_mul_comp_eq_iff_hasLaw_map_succ {W : Ω → ℕ} {Y : Ω' → ℕ} {r : ℝ≥0}
    (hW : HasLaw W (poissonMeasure r) P) (hr : r ≠ 0) :
    (∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) →
      ∫ ω, (W ω : ℝ) * f (W ω) ∂P = r * ∫ ω, f (Y ω) ∂P') ↔
      HasLaw Y ((poissonMeasure r).map Nat.succ) P' := by
  have hmean := integral_natCast_eq hW
  have h := hasLaw_weighted_natCast_iff_forall_bounded (P' := P') (Y := Y)
    (hmean.trans_ne (NNReal.coe_ne_zero.2 hr))
  rw [hW.map_eq, weighted_poissonMeasure, ite_eq_right hr, hmean] at h
  exact h.symm

/-- For a Poisson count `W` with rate `r ≠ 0` the count `W + 1` has the size-biased law, so
`E[W] P(W + 1 = k) = k P(W = k)` for every `k`. -/
example {W : Ω → ℕ} {r : ℝ≥0} (hW : HasLaw W (poissonMeasure r) P) (hr : r ≠ 0) (k : ℕ) :
    (∫ ω, (W ω : ℝ) ∂P) * P.real {ω | W ω + 1 = k} = k * P.real {ω | W ω = k} := by
  have := hW.isProbabilityMeasure
  have hmean := integral_natCast_eq hW
  have hlaw := hW.succ_poissonMeasure hr
  rw [← hW.map_eq] at hlaw
  exact (hasLaw_weighted_natCast_iff_forall_singleton
    (hmean.trans_ne (NNReal.coe_ne_zero.2 hr)) hlaw.aemeasurable).1 hlaw k

end TauCeti.Examples.SizeBias
