/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.IidArray
public import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk
import TauCeti.Probability.Approximation.Poisson.Limit
import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.LevyProcesses.Poisson.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Continuous

/-!
# Checks: random walks converging to a Lévy process

These examples check `MeasureTheory.TendstoInDistribution.stepPath_eval_levy`, on finite-dimensional
laws, and `MeasureTheory.TendstoInDistribution.stepPath_levy`, on random elements of the Skorokhod
space `D([0, ∞); ℝ)`, on explicit rows:

* the walks with Bernoulli steps of parameter `α / n`, run at speed `n`, converge to every Poisson
  process of rate `α`, with càdlàg paths for the convergence on `D([0, ∞); ℝ)`;
* the normal law `N(0, 1 / n)` gives rows whose sums have law `N(0, 1)` for `n ≥ 1`, and the walks
  run at speed `n` converge to Brownian motion;
* at speed `1` in every row, steps equal to `1` have sums converging to the value at time `1` of the
  Lévy process `t ↦ t`, but the paths do not converge to it. So the hypothesis that the speeds tend
  to infinity cannot be dropped.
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
        Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one (α / n))) P :=
  (tendstoInDistribution_sum_bernoulliMeasure_div (r := α)).stepPath_eval_levy tendsto_id
    hN.isLevyProcessInLaw (by simpa using (hN.hasLaw_eval 1).map_eq) J

/-- The walks with Bernoulli steps of parameter `α / n`, truncated to `[0, 1]`, run at speed `n`,
converge in distribution on `D([0, ∞); ℝ)` to every càdlàg Poisson process of rate `α`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {Y : Ω → Cadlag ℝ}
    (hY : Probability.IsFilteredPoissonProcess ℱ α (fun t ω ↦ Y ω t) P) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ stepPath n fun j ↦ ∑ i ∈ range j, ω i) atTop Y
      (fun n ↦ Measure.infinitePi fun _ : ℕ ↦
        Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one (α / n))) P :=
  (tendstoInDistribution_sum_bernoulliMeasure_div (r := α)).stepPath_levy tendsto_id
    hY.isLevyProcessInLaw (by simpa using (hY.hasLaw_eval 1).map_eq)

/-! ### Gaussian rows and Brownian motion -/

/-- For `n ≥ 1`, the sum of `n` independent draws from `N(0, 1 / n)` has law `N(0, 1)`. -/
theorem iidSumLaw_gaussianReal_one_div {n : ℕ} (hn : n ≠ 0) :
    iidSumLaw (gaussianReal 0 (1 / n)) n = gaussianReal 0 1 := by
  simp [hn]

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
    |>.stepPath_eval_levy tendsto_id
    (.of_isPreBrownianReal hB hBm) (hB.hasLaw_eval 1).map_eq J

/-- The walks with steps of law `N(0, 1 / n)`, run at speed `n`, converge in distribution on
`D([0, ∞); ℝ)` to Brownian motion, seen as the random càdlàg path given by Wiener measure. -/
example :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ stepPath n fun j ↦ ∑ i ∈ range j, ω i) atTop
      ofContinuous (fun n : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (1 / n))
      wienerMeasure :=
  ((eventually_ne_atTop 0).mono fun _ ↦ iidSumLaw_gaussianReal_one_div).tendstoInDistribution_iid
    |>.stepPath_levy tendsto_id
    (by simpa only [coe_ofContinuous] using
      (IsLevyProcess.of_isBrownianReal isBrownianReal_eval_wienerMeasure
        fun t ↦ ContinuousMap.measurable_eval t).toIsLevyProcessInLaw)
    (by simpa only [coe_ofContinuous] using (hasLaw_eval_wienerMeasure 1).map_eq)

/-! ### The hypothesis on the speeds -/

/-- Let all steps be equal to `1` and all speeds be `1`. The sums are equal to `1`, which is the
value at time `1` of the Lévy process `t ↦ t`. But the walk has the path `t ↦ ⌊t⌋` in every row, and
does not converge to `t ↦ t`. So `k n → ∞` cannot be dropped in
`MeasureTheory.TendstoInDistribution.stepPath_levy`. -/
example :
    let Y : Unit → Cadlag ℝ := fun _ ↦ ofContinuous ⟨fun t : ℝ≥0 ↦ (t : ℝ), by fun_prop⟩
    TendstoInDistribution (fun (_ : ℕ) (x : Fin 1 → ℝ) ↦ ∑ i, x i) atTop id
        (fun _ ↦ Measure.pi fun _ ↦ Measure.dirac 1) (Measure.dirac 1) ∧
      IsLevyProcess (fun t u ↦ Y u t) (Measure.dirac ()) ∧
      (Measure.dirac ()).map (fun u ↦ Y u 1) = Measure.dirac 1 ∧
      ¬ TendstoInDistribution (fun (_ : ℕ) (ω : ℕ → ℝ) ↦ stepPath 1 fun j ↦ ∑ i ∈ range j, ω i)
        atTop Y (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Measure.dirac 1) (Measure.dirac ()) := by
  intro Y
  have hY (u : Unit) (t : ℝ≥0) : Y u t = t := by
    simp only [Y, coe_ofContinuous, ContinuousMap.coe_mk]
  refine ⟨(Eventually.of_forall fun _ ↦ iidSumLaw_one _).tendstoInDistribution_iid,
    by simpa only [hY, one_mul] using IsLevyProcess.drift 1, by simp [hY], fun h ↦ ?_⟩
  -- the walk has the same law in every row, so this would be the law of `Y`
  have hlaw := tendstoInDistribution_unique _
    (tendstoInDistribution_const (h.forall_aemeasurable 0)) h
  have hm : Measurable fun ω : ℕ → ℝ ↦ stepPath 1 fun j ↦ ∑ i ∈ range j, ω i :=
    (measurable_stepPath 1).comp (by fun_prop)
  rw [Measure.infinitePi_dirac, Measure.map_dirac' hm, Measure.map_dirac' (by fun_prop),
    dirac_eq_dirac_iff] at hlaw
  have hfloor : ⌊(2⁻¹ : ℝ≥0)⌋₊ = 0 := Nat.floor_eq_zero.2 (inv_lt_one_of_one_lt₀ one_lt_two)
  simpa [hY, hfloor] using DFunLike.congr_fun hlaw 2⁻¹

end TauCeti.Examples.SkorokhodRandomWalk
