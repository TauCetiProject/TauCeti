/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.RandomWalk
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.Probability.Approximation.Poisson.Limit
import TauCeti.Probability.Distributions.Bernoulli.Support
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.InfinitelyDivisible.IidArray

/-!
# Checks: random walks on the unit interval

These examples check the statements of
`TauCeti.Probability.Process.SkorokhodSpace.Unit.RandomWalk` on explicit walks:

* for Rademacher steps, the rescaled step paths on `[0, 1]` converge in distribution to Brownian
  motion, and their final value, supremum, infimum and largest jump converge jointly;
* for steps of variance `0`, the limit of the centred and rescaled step paths is the zero path;
* the step paths of the walks with Bernoulli steps of parameter `α / n` converge in distribution in
  `D([0,1]; ℝ)` to a Poisson process of rate `α`. For `α > 0`, the polygonal paths of these walks do
  not converge in distribution in `C([0,1]; ℝ)`. So the convergence of the polygonal paths in
  Donsker's theorem has no analogue for a limit with jumps.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.CadlagUnit TauCeti.Probability
  unitInterval
open scoped NNReal

namespace TauCeti.Examples.SkorokhodUnitRandomWalk

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Donsker's theorem -/

/-- The rescaled step paths on `[0, 1]` of the simple symmetric random walk converge in distribution
to Brownian motion. -/
theorem tendstoInDistribution_unitStepPath_rademacherMeasure {B : Ω → C(I, ℝ)}
    (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ unitStepPath n fun j ↦
        (√n)⁻¹ * ∑ i ∈ range j, x i) atTop (fun ω ↦ ofContinuous (B ω))
      (fun _ ↦ Measure.infinitePi fun _ ↦ rademacherMeasure) P := by
  have h0 : HasLaw (fun x : ℕ → ℝ ↦ x 0) rademacherMeasure
      (Measure.infinitePi fun _ ↦ rademacherMeasure) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherMeasure) 0).hasLaw
  have hmean := h0.integral_eq.trans integral_id_rademacherMeasure
  have hvar := h0.variance_eq.trans variance_id_rademacherMeasure
  simpa [hmean, hvar] using iIndepFun.tendstoInDistribution_unitStepPath_brownian
    (iIndepFun_eval_infinitePi fun _ : ℕ ↦ rademacherMeasure)
    (Measure.identDistrib_eval_infinitePi rademacherMeasure · 0) (h0.memLp_rademacherMeasure 2) hB

/-- The final value, the supremum, the infimum and the largest jump of these paths converge jointly
in distribution to those of Brownian motion on `[0, 1]`, whose largest jump is `0`. -/
example {B : Ω → C(I, ℝ)} (hB : IsBrownianOnUnit B P) :
    let X (n : ℕ) (x : ℕ → ℝ) : CadlagUnit ℝ := unitStepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ range j, x i
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → ℝ) ↦ (X n x 1, ⨆ t, X n x t, ⨅ t, X n x t, (X n x).maxJump)) atTop
      (fun ω ↦ (B ω 1, ⨆ t, B ω t, ⨅ t, B ω t, (0 : ℝ)))
      (fun _ ↦ Measure.infinitePi fun _ ↦ rademacherMeasure) P := by
  have hjump (ω : Ω) : (ofContinuous (B ω)).maxJump = 0 :=
    maxJump_eq_zero_iff.2 (by simpa only [coe_ofContinuous] using (B ω).continuous)
  simpa only [Function.comp_def, hjump, coe_ofContinuous] using
    (tendstoInDistribution_unitStepPath_rademacherMeasure hB).continuous_comp
      (continuous_eval_one.prodMk (continuous_iSup.prodMk
        (continuous_iInf.prodMk continuous_maxJump)))

/-- If the steps have variance `0`, the centred and rescaled step paths converge in distribution to
the zero path. -/
example {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → Ω' → ℝ} {B : Ω → C(I, ℝ)} (hξ : iIndepFun ξ P')
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P' P') (hL2 : MemLp (ξ 0) 2 P')
    (hvar : Var[ξ 0; P'] = 0) (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ unitStepPath n fun j ↦
      (√n)⁻¹ * (∑ i ∈ range j, ξ i ω - j * P'[ξ 0])) atTop (fun _ ↦ .const 0) (fun _ ↦ P') P := by
  have hzero : ofContinuous (0 : C(I, ℝ)) = .const 0 := by
    ext t
    simp
  simpa [hvar, hzero] using hξ.tendstoInDistribution_unitStepPath_brownian hident hL2 hB

/-! ### Bernoulli rows and the Poisson process -/

/-- The step paths on `[0, 1]` of the walks with Bernoulli steps of parameter `α / n`, truncated to
`[0, 1]`, converge in distribution in `D([0,1]; ℝ)` to every càdlàg Poisson process of rate `α`. -/
example {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {Y : Ω → Cadlag ℝ}
    (hY : IsFilteredPoissonProcess ℱ α (fun t ω ↦ Y ω t) P) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ unitStepPath n fun j ↦ ∑ i ∈ range j, x i)
      atTop (fun ω ↦ (Y ω).restrictUnit 1)
      (fun n ↦ Measure.infinitePi fun _ : ℕ ↦
        Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one (α / n))) P := by
  simpa using (tendstoInDistribution_sum_bernoulliMeasure_div (r := α)).unitStepPath_levy tendsto_id
    hY.isLevyProcessInLaw (by simpa using (hY.hasLaw_eval 1).map_eq) 1

/-- **The polygonal paths do not converge.** For `α > 0`, the polygonal paths of the same walks do
not converge in distribution in `C([0,1]; ℝ)` to any random path. Otherwise their largest increment,
which is almost surely `1` unless the first `n` steps are all `0`, would tend to `0` in probability.
Then so would the sums of the first `n` steps, but these converge in distribution to the Poisson law
of mean `α`. -/
example {α : ℝ≥0} (hα : α ≠ 0) (Z : Ω → C(I, ℝ)) :
    ¬ TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ interpolate n fun j ↦ ∑ i ∈ range j, x i)
      atTop Z (fun n ↦ Measure.infinitePi fun _ : ℕ ↦
        Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one (α / n))) P := by
  intro h
  let Q (n : ℕ) : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦
    Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one (α / n))
  have hinc : TendstoInProbability Q (fun n x ↦ ⨆ j : Fin n, |x j|) atTop 0 := by
    simpa [sum_range_succ] using h.tendstoInProbability_iSup_abs_sub_of_interpolate tendsto_id
  -- If the largest increment is less than `1`, the first `n` steps are `0`, and so is their sum.
  have hsum : TendstoInProbability Q (fun n x ↦ ∑ j ∈ range n, x j) atTop 0 := by
    refine tendstoInProbability_iff_dist.2 fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendstoInProbability_iff_dist.1 hinc 1 one_pos) (fun _ ↦ zero_le)
      fun n ↦ measure_mono_ae ?_
    have hstep : ∀ᵐ x ∂Q n, ∀ j, x j = 1 ∨ x j = 0 := ae_all_iff.2 fun j ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦
        Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one (α / n))) j).hasLaw
          |>.ae_eq_or_eq_of_bernoulliMeasure
    filter_upwards [hstep] with x hx hxε
    by_contra hlt
    refine hxε.not_gt ?_
    have hlt' : ⨆ j : Fin n, |x j| < 1 :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hlt)
    have hzero : ∑ j ∈ range n, x j = 0 := sum_eq_zero fun j hj ↦ (hx j).resolve_left fun h1 ↦ by
      have := (Finite.le_ciSup (fun j : Fin n ↦ |x j|) ⟨j, mem_range.1 hj⟩).trans_lt hlt'
      simp [h1] at this
    simpa [hzero] using hε
  have hpois : TendstoInDistribution (fun n (x : ℕ → ℝ) ↦ ∑ j ∈ range n, x j) atTop id Q Po(ℝ, α) :=
    tendstoInDistribution_sum_range_infinitePi_iff.2 tendstoInDistribution_sum_bernoulliMeasure_div
  have hconst : TendstoInDistribution (fun (_ : ℕ) (_ : ℕ → ℝ) ↦ (0 : ℝ)) atTop id Q Po(ℝ, α) :=
    hpois.of_tendstoInProbability_dist (fun _ ↦ by fun_prop) (tendstoInProbability_iff_dist.2
      fun ε hε ↦ by simpa using tendstoInProbability_iff_dist.1 hsum ε hε)
  have hlaw := tendstoInDistribution_unique _ hconst
    (TendstoInDistribution.const_const (μ' := Po(ℝ, α)))
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hlaw
  refine hα (NNReal.coe_eq_zero.1 ?_)
  rw [← integral_id_map_cast_poissonMeasure α, hlaw]
  simp

end TauCeti.Examples.SkorokhodUnitRandomWalk
