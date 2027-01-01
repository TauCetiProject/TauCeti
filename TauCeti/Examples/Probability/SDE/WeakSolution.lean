/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.SDE.WeakSolution.BoundedDrift

/-!
# Checks for weak solutions of stochastic differential equations

* **The sign of the drift.** Every solution of `dX = dt + dW`, `X 0 = x`, has the law `N(x + t, t)`
  at time `t` (`TauCeti.Examples.WeakSolution.hasLaw_one_drift`).
* **A discontinuous drift.** The equation `dX = -sign X dt + dW`, `X 0 = x`, has exactly one path
  law (`TauCeti.Examples.WeakSolution.exists_forall_map_eq_neg_sign`), although its drift is not
  Lipschitz, or even continuous, at `0`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.WeakSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {x : ℝ}

/-- Every solution of `dX = dt + dW` started at `x` has the law `N(x + t, t)` at time `t`. -/
theorem hasLaw_one_drift (hX : IsStrongSolution ℱ P W (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ x) X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0) :
    HasLaw (X t) (gaussianReal (x + t) t) P := by
  obtain ⟨V, -, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_ae_eq
  have h := (hX.congr_driver fun t ↦ (hVW t).symm).ae_eq_of_isItoIntegral hV
    (.one hVB.cont hV.eval_zero_ae_eq_zero) fun _ ↦ .rfl
  have hlaw := gaussianReal_const_add (hV.hasLaw_eval t) (x + t)
  rw [zero_add] at hlaw
  refine hlaw.congr (h.mono fun ω hω ↦ ?_)
  simp [hω t, measureReal_def]

/-- The equation `dX = -sign X dt + dW` started at `x` has exactly one path law: there is a
probability measure `ρ` on `ℝ≥0 → ℝ` which is the path law of some solution, and of every solution
on every filtered probability space. -/
theorem exists_forall_map_eq_neg_sign (x : ℝ) : ∃ ρ : Measure (ℝ≥0 → ℝ),
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 ‹_›) (P : Measure Ω)
      (W X : ℝ≥0 → Ω → ℝ), IsFilteredPreBrownianReal ℱ W P ∧
        IsStrongSolution ℱ P W (fun _ y ↦ -Real.sign y) (fun _ _ ↦ 1) (fun _ ↦ x) X ∧
        P.map (fun ω t ↦ X t ω) = ρ) ∧
    ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 ‹_›} {P : Measure Ω}
      {W X : ℝ≥0 → Ω → ℝ}, IsFilteredPreBrownianReal ℱ W P →
        IsStrongSolution ℱ P W (fun _ y ↦ -Real.sign y) (fun _ _ ↦ 1) (fun _ ↦ x) X →
        P.map (fun ω t ↦ X t ω) = ρ := by
  have hbb (T : ℝ≥0) : ∃ C : ℝ, ∀ t ≤ T, ∀ y, |-Real.sign y| ≤ C :=
    ⟨1, fun _ _ y ↦ by rcases Real.sign_apply_eq y with h | h | h <;> simp [h]⟩
  obtain ⟨μ, B, hB, -, hX⟩ := exists_measure_isStrongSolution_const_of_bounded_drift
    (b := fun _ y ↦ -Real.sign y) (measurable_real_sign.comp measurable_snd).neg hbb x
  refine ⟨_, ⟨_, _, _, μ, B, _, hB, hX, rfl⟩, fun hW hY ↦ ?_⟩
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact hY.map_eq_of_bounded_drift hX hW hB hbb (by simp)

end TauCeti.Examples.WeakSolution
