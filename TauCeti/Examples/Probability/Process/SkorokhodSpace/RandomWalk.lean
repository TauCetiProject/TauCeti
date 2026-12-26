/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.IidArray
public import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk
import TauCeti.Probability.Approximation.Poisson.Limit
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.LevyProcesses.Poisson.Basic

/-!
# Checks: random walks converging to a Lévy process

These examples check `MeasureTheory.TendstoInDistribution.stepPath_eval_levy` on explicit rows:

* the finite-dimensional laws of the walks with Bernoulli steps of parameter `α / n`, run at speed
  `n`, converge to those of every Poisson process of rate `α`;
* the normal law `N(0, 1 / n)` gives rows whose sums have law `N(0, 1)` for `n ≥ 1`, and the
  finite-dimensional laws of the walks run at speed `n` converge to those of Brownian motion.
-/

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Cadlag
open scoped NNReal Topology

public section

namespace TauCeti.Examples.SkorokhodRandomWalk

/-! ### Bernoulli rows and the Poisson process -/

/-- The walks with Bernoulli steps of parameter `α / n`, truncated to `[0, 1]`, run at speed `n`,
converge to every Poisson process of rate `α`, jointly at finitely many times. The truncation only
matters for `n < α`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}
    (hN : Probability.IsFilteredPoissonProcess ℱ α N P) (J : Finset ℝ≥0) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) (t : J) ↦ stepPath n (fun j ↦ ∑ i ∈ range j, ω i) t) atTop
      (fun ω (t : J) ↦ N t ω)
      (fun n ↦ Measure.infinitePi fun _ : ℕ ↦
        Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one (α / n))) P := by
  have hp : Tendsto (fun n : ℕ ↦ (n * Set.projIcc (0 : ℝ) 1 zero_le_one (α / n) : ℝ)) atTop
      (𝓝 α) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈α⌉₊, eventually_ne_atTop 0] with n hn hn0
    have hα : (α / n : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast Nat.ceil_le.1 hn) n.cast_nonneg
    rw [Set.projIcc_of_mem zero_le_one ⟨by positivity, hα⟩]
    field_simp
  exact hp.tendstoInDistribution_sum_bernoulliMeasure.stepPath_eval_levy tendsto_id
    hN.isLevyProcessInLaw (by simpa using (hN.hasLaw_eval 1).map_eq) J

/-! ### Gaussian rows and Brownian motion -/

/-- For `n ≥ 1`, the sum of `n` independent draws from `N(0, 1 / n)` has law `N(0, 1)`. -/
theorem iidSumLaw_gaussianReal_one_div {n : ℕ} (hn : n ≠ 0) :
    iidSumLaw (gaussianReal 0 (1 / n)) n = gaussianReal 0 1 := by
  rw [iidSumLaw_eq_convolutionPower, Probability.gaussianReal_convolutionPower]
  congr 1 <;> simp [hn]

/-- The walks with steps of law `N(0, 1 / n)`, run at speed `n`, converge to Brownian motion,
jointly at finitely many times. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (J : Finset ℝ≥0) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) (t : J) ↦ stepPath n (fun j ↦ ∑ i ∈ range j, ω i) t) atTop
      (fun ω (t : J) ↦ B t ω)
      (fun n : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (1 / n)) P :=
  ((eventually_ne_atTop 0).mono fun _ ↦ iidSumLaw_gaussianReal_one_div).tendstoInDistribution_iid
    |>.stepPath_eval_levy tendsto_id (.of_isPreBrownianReal hB hBm) (hB.hasLaw_eval 1).map_eq J

end TauCeti.Examples.SkorokhodRandomWalk
