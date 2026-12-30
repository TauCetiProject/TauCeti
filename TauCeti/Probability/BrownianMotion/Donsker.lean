/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Topology.ContinuousMap.Interpolate
import TauCeti.Probability.Process.SkorokhodSpace.Unit.RandomWalk

/-!
# Donsker's theorem for polygonal paths

Let `ξ 0, ξ 1, …` be independent identically distributed square-integrable real variables with mean
`m` and variance `σ²`, and let `S j = ξ 0 + ⋯ + ξ (j - 1)`. **Donsker's theorem** says that the
random polygonal paths on `[0, 1]` through the points `(j / n, (S j - j m) / √n)`, `j ≤ n`, converge
in distribution to `σ B`, where `B` is a Brownian motion on `[0, 1]`, in the space `C([0, 1], ℝ)` of
continuous paths with the uniform topology.

The proof starts from Donsker's theorem for the step paths, in the Skorokhod space `D([0,1]; ℝ)`
(`ProbabilityTheory.iIndepFun.tendstoInDistribution_unitStepPath_brownian`). The distance between
the step path and the polygonal path is at most the largest increment, which is the largest jump of
the step path up to time `1`. Since the limit is continuous, this jump tends to `0` in probability.
So the polygonal paths converge to `σ B` in the Skorokhod space, and therefore uniformly, since the
continuous paths form a closed subspace on which the Skorokhod topology is the uniform one
(`MeasureTheory.TendstoInDistribution.interpolate_of_unitStepPath`).

## Main results

* `ProbabilityTheory.iIndepFun.tendstoInDistribution_interpolate_brownian`: Donsker's theorem in
  `C([0, 1], ℝ)`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 8.2,
  p. 90, for centred steps and `σ > 0`.
* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 5.22, p. 132,
  for centred steps of variance `1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti

/-- **Donsker's theorem** in the space of continuous paths on `[0, 1]`, for the uniform topology.
Let `ξ` be independent identically distributed square-integrable real variables. Then the polygonal
paths through the points `(j / n, (∑ i < j, ξ i - j 𝔼[ξ 0]) / √n)`, `j ≤ n`, converge in
distribution to `σ B`, where `σ²` is the variance of `ξ 0` and `B` is any Brownian motion on
`[0, 1]`, on any probability space. If `σ = 0`, the limit is the zero path. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_interpolate_brownian
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ} {B : Ω' → C(I, ℝ)}
    (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hL2 : MemLp (ξ 0) 2 P) (hB : IsBrownianOnUnit B P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ interpolate n fun j ↦
        (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0])) atTop
      (fun ω ↦ √(Var[ξ 0; P]) • B ω) (fun _ ↦ P) P' :=
  (hξ.tendstoInDistribution_unitStepPath_brownian hident hL2 hB).interpolate_of_unitStepPath

end TauCeti
