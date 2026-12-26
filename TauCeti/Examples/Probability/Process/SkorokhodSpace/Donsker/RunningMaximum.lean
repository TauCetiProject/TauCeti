/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.FirstPassage
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Donsker.RunningMaximum

/-!
# Examples: running maxima and first-passage times of random walks

Worked instances of the theorems of
`TauCeti.Probability.Process.SkorokhodSpace.Donsker.RunningMaximum` for the simple symmetric random
walk `S j = ξ 0 + ⋯ + ξ (j - 1)`, whose steps are independent and equal to `1` or `-1` with
probability `1 / 2`.

* `max_{j ≤ n} S j / √n` converges in law to the absolute value of a standard normal variable.
* For `a > 0`, the first `j` with `S j / √n > a`, divided by `n`, converges in law to the
  first-passage time of Brownian motion above `a`, which has the Lévy law of scale `a ^ 2`.

They are followed by the two functionals at the step path of a deterministic sequence.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Cadlag TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.CadlagDonskerRunningMaximum

/-! ### The simple symmetric random walk -/

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ}

/-- The rescaled maximum of the simple symmetric random walk converges in law to `|Z|`, with `Z`
standard normal. -/
example (hξ : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) rademacherMeasure P) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹ * partialSups (fun j ↦ ∑ i ∈ Finset.range j, ξ i ω) n) atTop
      (fun ω ↦ |Z ω|) (fun _ ↦ P) P' := by
  have hvar : Var[ξ 0; P] = 1 := (hlaw 0).variance_rademacherMeasure
  have hmean : P[ξ 0] = 0 := (hlaw 0).integral_rademacherMeasure
  simpa [hmean] using hξ.tendstoInDistribution_inv_sqrt_mul_partialSups
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) ((hlaw 0).memLp_rademacherMeasure 2)
    (by simpa [hvar] using hZ)

/-- For `a > 0`, the rescaled first-passage time of the simple symmetric random walk above `a √n`
converges in law to that of Brownian motion above `a`, which has the Lévy law of scale `a ^ 2`. -/
example (hξ : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) rademacherMeasure P) {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P') {Z : Ω' → Cadlag ℝ} (hZ : ∀ᵐ ω ∂P', ∀ t, Z ω t = B t ω) {a : ℝ}
    (ha : 0 < a) :
    TendstoInDistribution
        (fun (n : ℕ) ω ↦ ⨅ (j : ℕ) (_ : a < (√n)⁻¹ * ∑ i ∈ Finset.range j, ξ i ω), (j / n : ℝ≥0∞))
        atTop (fun ω ↦ (Z ω).firstPassage a) (fun _ ↦ P) P' ∧
      HasLaw (fun ω ↦ ((Z ω).firstPassage a).toReal) (levyMeasure 0 (a ^ 2)) P' := by
  have hvar : Var[ξ 0; P] = 1 := (hlaw 0).variance_rademacherMeasure
  have hmean : P[ξ 0] = 0 := (hlaw 0).integral_rademacherMeasure
  constructor
  · simpa [hmean] using hξ.tendstoInDistribution_firstPassage_brownian
      (fun i ↦ (hlaw i).identDistrib (hlaw 0)) ((hlaw 0).memLp_rademacherMeasure 2)
      hB.toIsPreBrownianReal (fun t ↦ hZ.mono fun ω hω ↦ by simp [hvar, hω t]) a
  · simpa using hB.hasLaw_toReal_firstPassage one_ne_zero ha (by simpa using hZ)

/-! ### Step paths of deterministic sequences -/

/-- The sequence `0, 1, 0, 2, 2, …`. -/
def seq (j : ℕ) : ℝ := if j = 0 ∨ j = 2 then 0 else if j = 1 then 1 else 2

theorem seq_apply (j : ℕ) : seq j = if j = 0 ∨ j = 2 then 0 else if j = 1 then 1 else 2 := (rfl)

/-- At speed `2`, the running supremum of the step path at time `1` is `1`, although the path is
back at `0`. -/
example : (stepPath 2 seq).runningSup 1 = 1 ∧ stepPath 2 seq 1 = 0 := by
  have h1 : partialSups seq 1 = 1 := (partialSups_add_one seq 0).trans (by simp [seq_apply])
  have h2 : partialSups seq 2 = 1 := (partialSups_add_one seq 1).trans (by simp [h1, seq_apply])
  simp [h2, seq_apply]

/-- At speed `2`, the step path first exceeds `1` at time `3 / 2`: reaching the level `1`, as it
does at time `1 / 2`, is not enough. -/
example : (stepPath 2 seq).firstPassage 1 = 3 / 2 := by
  refine (firstPassage_stepPath_eq_div 2 seq (j := 3) (by norm_num [seq_apply]) fun i hi ↦ ?_).trans
    (by simp)
  interval_cases i <;> norm_num [seq_apply]

/-- The zero path never exceeds the level `0`. -/
example (c : ℝ≥0) : (stepPath c fun _ ↦ (0 : ℝ)).firstPassage 0 = ⊤ := by simp

end TauCeti.Examples.CadlagDonskerRunningMaximum
