/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.Jump.Compensation
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
import TauCeti.Probability.LevyProcesses.ContinuousPaths
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Examples: the compensation formula for the jumps of a Lévy process

The compensation formula `TauCeti.IsLevyProcess.lintegral_jumpPointMeasure_stopBefore` evaluated on
two processes.

* For the Poisson process of rate `r`, whose Lévy measure is `r δ₁`, the mean number of jumps up to
  time `t` and the mass of `(0, t] × ℝ` for the compensator `ds ⊗ r δ₁` are both `r t`.
* For Brownian motion both sides vanish, since the paths are continuous. The sum of the squares of
  the increments along the uniform grid of `[a, b]` with `n` cells nevertheless tends to `b - a` in
  probability as `n → ∞`. So in the pathwise approximation of a sum `∑ f(ΔX_s)` over the jumps by
  sums of `f` over the increments along grids (`IsCadlag.tendsto_sum_grid`), the condition that `f`
  vanishes near `0` cannot be dropped.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Theorem 4.4.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.JumpCompensation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Cadlag ℝ}

/-- **The Poisson process.** For a Lévy process with the triplet `(r, 0, r δ₁)` and the function
`G = 1_{(0, t]}` of the time, both sides of the compensation formula are `r t`. -/
example {r : ℝ≥0} (hX : IsLevyProcess (fun t ω ↦ X ω t) P)
    (hT : HasLevyTriplet (P.map fun ω ↦ X ω 1) (LevyTriplet.poisson r)) (t : ℝ≥0) :
    ∫⁻ ω, ∫⁻ p, (Ioc 0 t).indicator 1 p.1 ∂(X ω).jumpPointMeasure ∂P = r * t ∧
      ∫⁻ _, ∫⁻ s, ∫⁻ _, (Ioc 0 t).indicator 1 s ∂(LevyTriplet.poisson r).levyMeasure
        ∂nnvolume ∂P = r * t := by
  have := hX.isProbabilityMeasure
  have hR : ∫⁻ _, ∫⁻ s, ∫⁻ _, (Ioc 0 t).indicator 1 s ∂(LevyTriplet.poisson r).levyMeasure
      ∂nnvolume ∂P = r * t := by
    have hν : (LevyTriplet.poisson r).levyMeasure univ = r := by
      simp [LevyTriplet.poisson_levyMeasure]
    simp_rw [lintegral_const, hν, measure_univ, mul_one]
    rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Ioc),
      lintegral_indicator_one measurableSet_Ioc, nnvolume_Ioc, tsub_zero, mul_comm]
  refine ⟨?_, hR⟩
  rw [← hR]
  exact hX.lintegral_jumpPointMeasure_stopBefore hT (G := fun s _ _ ↦ (Ioc 0 t).indicator 1 s)
    ((measurable_one.indicator measurableSet_Ioc).comp measurable_fst)

/-- **Brownian motion has no jumps.** For a càdlàg Lévy process with the triplet `(0, 1, 0)`, that
is, a Brownian motion, both sides of the compensation formula vanish, for every `G`. -/
example (hX : IsLevyProcess (fun t ω ↦ X ω t) P)
    (hT : HasLevyTriplet (P.map fun ω ↦ X ω 1) (LevyTriplet.gaussian 0 1))
    (G : ℝ≥0 → Cadlag ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ ω, ∫⁻ p, G p.1 (Cadlag.stopBefore p.1 (X ω)) p.2 ∂(X ω).jumpPointMeasure ∂P = 0 ∧
      ∫⁻ ω, ∫⁻ s, ∫⁻ r, G s (Cadlag.stopBefore s (X ω)) r ∂(LevyTriplet.gaussian 0 1).levyMeasure
        ∂nnvolume ∂P = 0 := by
  refine ⟨lintegral_eq_zero_of_ae_eq_zero ?_, by simp⟩
  filter_upwards [(hX.ae_continuous_iff hT).2 (LevyTriplet.gaussian_levyMeasure 0 1)] with ω hω
  simp [(Cadlag.jumpPointMeasure_eq_zero_iff (X ω)).2 hω]

/-- **Sums over grids need not converge to sums over jumps.** For a càdlàg Brownian motion, the sums
of the squared increments along the uniform grids of `[a, b]` tend to `b - a` in probability. By the
previous example the sum of the squared jumps is almost surely `0`: the function `y ↦ y²` does not
vanish near `0`. -/
example (hX : IsLevyProcess (fun t ω ↦ X ω t) P)
    (hT : HasLevyTriplet (P.map fun ω ↦ X ω 1) (LevyTriplet.gaussian 0 1)) {a b : ℝ≥0}
    (hab : a ≤ b) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ ∑ k ∈ Finset.range n,
      (X ω (a + (k + 1) * ((b - a) / n)) - X ω (a + k * ((b - a) / n))) ^ 2) atTop
      fun _ ↦ (b : ℝ) - a := by
  have hB : IsPreBrownianReal (fun t ω ↦ X ω t) P := by
    simpa using (hX.isBrownianReal_sub_div hT (LevyTriplet.gaussian_levyMeasure 0 1)
      (by simp)).toIsPreBrownianReal
  have h := hB.tendstoInMeasure_sum_range_sub_sq (l := atTop) (N := fun n : ℕ ↦ n + 1)
    (grid := fun n ↦ NNReal.uniformGrid a b (n + 1)) (a := a) (b := b)
    (δ := fun n ↦ ((b - a : ℝ≥0) : ℝ) / (n + 1 : ℕ))
    (fun n ↦ (NNReal.monotone_uniformGrid a b (n + 1)).monotoneOn _)
    (fun n ↦ NNReal.uniformGrid_zero a b (n + 1))
    (fun n ↦ NNReal.uniformGrid_self hab n.succ_ne_zero)
    (fun n i _ ↦ by simp [NNReal.uniformGrid_succ])
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1))
  -- The grids start at the index `1`.
  refine fun ε hε ↦ (tendsto_add_atTop_iff_nat 1).1 ?_
  simpa only [NNReal.uniformGrid_def, Nat.cast_add, Nat.cast_one] using h ε hε

end TauCeti.Examples.JumpCompensation
