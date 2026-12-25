/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk.Tight
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Tight
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Sum.Real

/-!
# Checks: tightness of the paths of random walks

These examples check `TauCeti.Cadlag.isTightMeasureSet_map_stepPath_iff`, by which the laws of the
paths of random walks with steps of law `ρ n`, run at speed `k n`, are tight iff the laws of the
sums of `k n` steps are, on explicit rows:

* Bernoulli steps of parameter `p n` at speed `n`, with `n * p n` bounded: tight. If `n * p n`
  converges, these are the walks that approximate a Poisson process;
* normal steps of law `N(0, 1 / n)` at speed `n`: tight. These are the walks that approximate
  Brownian motion;
* at speed `1` in every row, the paths have tight laws iff the steps do. So the speeds need not tend
  to infinity;
* steps equal to `1` at speed `n`: not tight.
-/

open MeasureTheory ProbabilityTheory Set TauCeti.Cadlag
open scoped unitInterval

public section

namespace TauCeti.Examples.SkorokhodRandomWalkTight

/-- The walks with Bernoulli steps of parameter `p n`, run at speed `n`, have tight laws if
`n * p n ≤ α` for every `n`. For instance `p n = α / n` if `n ≥ max 1 α`, and `p n = 0`
otherwise. -/
example {α : ℝ} {p : ℕ → I} (hp : ∀ n, n * (p n : ℝ) ≤ α) :
    IsTightMeasureSet (range fun n : ℕ ↦
      (Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℝ), 0, p n)).map
        fun ω ↦ stepPath n fun j ↦ ∑ l ∈ Finset.range j, ω l) := by
  have hα : 0 ≤ α := by simpa using hp 0
  refine isTightMeasureSet_map_stepPath_iff.2 <|
    (isTightMeasureSet_iff_forall_norm_one_sub_charFun_le
      (forall_mem_range.2 fun n ↦ inferInstance)).2 fun η hη ↦
    ⟨η / (α + 1), by positivity, forall_mem_range.2 fun n t ht ↦ ?_⟩
  calc ‖1 - charFun (iidSumLaw Ber((1 : ℝ), 0, p n) n) t‖
      ≤ n * ‖1 - charFun Ber((1 : ℝ), 0, p n) t‖ := by
        rw [charFun_iidSumLaw]
        simpa using norm_pow_sub_pow_le (x := (1 : ℂ)) (M := 1) (by simp)
          (norm_charFun_le_one (μ := Ber((1 : ℝ), 0, p n)) t) n
    _ ≤ n * (p n * ‖t‖) := by
        gcongr
        exact Probability.norm_one_sub_charFun_bernoulliMeasure_le (p n) t
    _ = n * p n * ‖t‖ := by ring
    _ ≤ α * (η / (α + 1)) := by gcongr; exact hp n
    _ ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- The walks with normal steps of law `N(0, 1 / n)`, run at speed `n`, have tight laws: the sum of
`n` steps has law `N(0, 1)` for `n ≥ 1`. For `n = 0` the variance `1 / 0` is `0` and the path is
constant. -/
example : IsTightMeasureSet (range fun n : ℕ ↦
    (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (1 / n)).map
      fun ω ↦ stepPath n fun j ↦ ∑ l ∈ Finset.range j, ω l) := by
  refine isTightMeasureSet_map_stepPath_iff.2 <|
    isTightMeasureSet_range_of_eventually_eq (ν := gaussianReal 0 1) ?_
  filter_upwards [(finite_singleton 0).compl_mem_cofinite] with n (hn : n ≠ 0)
  simp [iidSumLaw_eq_convolutionPower, Probability.gaussianReal_convolutionPower, hn]

/-- At speed `1` in every row, the paths have tight laws iff the steps do. In particular the walk
with fair Bernoulli steps in every row has tight laws, although its speed does not tend to
infinity. -/
example {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)] :
    IsTightMeasureSet (range fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ ρ n).map
      fun ω ↦ stepPath 1 fun j ↦ ∑ l ∈ Finset.range j, ω l) ↔ IsTightMeasureSet (range ρ) := by
  simpa using isTightMeasureSet_map_stepPath_iff (ρ := ρ) (k := fun _ ↦ 1)

/-- The walks with all steps equal to `1`, run at speed `n`, do not have tight laws: the value of
the path at time `1` is `n`. -/
example : ¬ IsTightMeasureSet (range fun n : ℕ ↦
    (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (1 : ℝ)).map
      fun ω ↦ stepPath n fun j ↦ ∑ l ∈ Finset.range j, ω l) := by
  rw [isTightMeasureSet_map_stepPath_iff]
  simp only [iidSumLaw_eq_convolutionPower, Measure.convolutionPower_dirac, nsmul_one]
  rw [isTightMeasureSet_range_dirac_iff]
  rintro ⟨K, hK, hKn⟩
  obtain ⟨R, hR⟩ := hK.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact (hR (hKn n)).not_gt hn

end TauCeti.Examples.SkorokhodRandomWalkTight
