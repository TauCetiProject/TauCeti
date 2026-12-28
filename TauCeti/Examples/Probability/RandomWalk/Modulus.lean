/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Modulus
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Examples: the modulus of continuity of a random walk

Checks for `ProbabilityTheory.iIndepFun.exists_measure_exists_le_abs_partialSum_sub_le`.

* The simple random walk, with steps `±1` of mean `0`, rarely moves by `ε √n` within `η n` steps.
* The mean of the steps has to be subtracted: the walk with steps `1` moves by `√n` within `η n`
  steps, for every `η > 0` and all large `n`.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.RandomWalkModulus

/-- The simple random walk. -/
example (A : ℝ) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ n : ℕ, 0 < n → infinitePi (fun _ : ℕ ↦ rademacherMeasure)
      {x | ∃ i k : ℕ, i ≤ A * n ∧ k ≤ η * n ∧ ε * √n ≤
        |partialSum (fun i x ↦ x i) (i + k) x - partialSum (fun i x ↦ x i) i x|} ≤ δ := by
  have hident (i : ℕ) := rademacherMeasure.identDistrib_eval_infinitePi (ι := ℕ) i 0
  have hlaw : HasLaw (fun x : ℕ → ℝ ↦ x 0) rademacherMeasure
      (infinitePi fun _ : ℕ ↦ rademacherMeasure) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherMeasure) 0).hasLaw
  have hmean : ∫ x : ℕ → ℝ, x 0 ∂infinitePi (fun _ : ℕ ↦ rademacherMeasure) = 0 :=
    hlaw.integral_rademacherMeasure
  simpa only [hmean, mul_zero, sub_zero] using
    (iIndepFun_eval_infinitePi fun _ : ℕ ↦ rademacherMeasure)
      |>.exists_measure_exists_le_abs_partialSum_sub_le hident
        (hlaw.memLp_rademacherMeasure 2) A hε hδ

/-- The walk with steps `1`. -/
example {Ω : Type*} {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    {ω : Ω | ∃ i k : ℕ, i ≤ (0 : ℝ) * n ∧ k ≤ η * n ∧ 1 * √n ≤
      |partialSum (fun _ _ ↦ (1 : ℝ)) (i + k) ω - partialSum (fun _ _ ↦ (1 : ℝ)) i ω|} =
        Set.univ := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsqrt.eventually_ge_atTop 1, hsqrt.eventually_ge_atTop (2 / η)] with n h1 h2
  refine Set.eq_univ_of_forall fun ω ↦ ⟨0, ⌈√(n : ℝ)⌉₊, by simp, ?_, ?_⟩
  · calc (⌈√(n : ℝ)⌉₊ : ℝ) ≤ √n + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
      _ ≤ η * √n * √n := by nlinarith [(div_le_iff₀' hη).1 h2]
      _ = η * n := by rw [mul_assoc, Real.mul_self_sqrt n.cast_nonneg]
  · simpa [partialSum_apply] using Nat.le_ceil √(n : ℝ)

end TauCeti.Examples.RandomWalkModulus
