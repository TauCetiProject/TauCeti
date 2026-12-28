/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.StepPath
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.InfinitelyDivisible.IidArray
import TauCeti.Probability.Process.SkorokhodSpace.Donsker
import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk
import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk.DomainOfAttraction
import TauCeti.Probability.Process.SkorokhodSpace.Unit.WeakConvergence

/-!
# Limit theorems for random walks in the Skorokhod space of the unit interval

The theorems of Donsker and Skorokhod describe the limits in distribution of the paths of random
walks, as random elements of the space `D([0, ∞); ℝ)` of càdlàg paths on the half-line. This file
gives their versions on `[0, 1]`, the setting of the original statements: the step paths
`t ↦ S ⌊k n t⌋`, `t ∈ [0, 1]`, converge in distribution in `D([0,1]; ℝ)`, for Billingsley's J1
metric.

They do not follow from the theorems on the half-line by continuity alone, since restricting a path
to `[0, 1]` is not a continuous operation at the paths that jump at time `1`. The limits here are
Lévy processes, and those are almost surely continuous at every fixed time.

On `[0, 1]` the value at the final time, the supremum, the infimum and the largest jump are
continuous functions of the path, without any condition at time `1`. So their joint convergence in
distribution follows by the continuous mapping theorem.

## Main results

* `MeasureTheory.TendstoInDistribution.cadlag_restrictUnit_levy`: if random càdlàg paths converge in
  distribution to a Lévy process, so do their restrictions to `[0, T]`, for every `T`.
* `MeasureTheory.TendstoInDistribution.unitStepPath_levy`: **Skorokhod's theorem** on `[0, 1]`, for
  random walks whose step law depends on `n`.
* `TauCeti.IsLevyProcessInLaw.tendstoInDistribution_unitStepPath_iff`: for speeds `k n → ∞`, the
  paths on `[0, 1]` converge to the restriction of a càdlàg Lévy process `Y` if and only if their
  final values converge to `Y 1`.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_unitStepPath_levy`: the case of the normalized
  partial sums of a sequence of independent identically distributed variables.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_unitStepPath_brownian`: **Donsker's theorem**
  in `D([0,1]; ℝ)`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 14.1,
  p. 146, for Donsker's theorem, with centred steps and `σ > 0`.
* A. V. Skorokhod, *Limit theorems for stochastic processes with independent increments*, Theory of
  Probability and its Applications 2 (1957), 138–171, Theorem 2.7, p. 151, under convergence of the
  laws at every time.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.CadlagUnit unitInterval
open scoped NNReal

namespace TauCeti

/-! ### Lévy limits -/

section Levy

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : Ω' → Cadlag ℝ}

/-- If random càdlàg paths converge in distribution, for the J1 topology, to a random path `Y` which
is a Lévy process, then their rescaled restrictions to `[0, T]` converge in distribution to that of
`Y`, for every `T`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlag_restrictUnit_levy {ι : Type*}
    {L : Filter ι} {Ω : ι → Type*} {_ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → Cadlag ℝ}
    (h : TendstoInDistribution X L Y P P') (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P')
    (T : ℝ≥0) :
    TendstoInDistribution (fun i ω ↦ (X i ω).restrictUnit T) L (fun ω ↦ (Y ω).restrictUnit T)
      P P' :=
  h.cadlag_restrictUnit <|
    IsLevyProcess.ae_continuousAt ⟨hY, ae_of_all _ fun ω ↦ (Y ω).isCadlag⟩ T

section Rows

variable {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ}

/-- **Skorokhod's theorem for random walks on a bounded interval.** Let the sums of `k n → ∞`
independent draws from `ρ n` converge in distribution to `ν`, and let `Y` be a random càdlàg path
which is a Lévy process with `Y 1` of law `ν`. Then the paths `t ↦ S ⌊k n T t⌋`, `t ∈ [0, 1]`, of
the partial sums `S` of independent draws from `ρ n` converge in distribution to `t ↦ Y (T t)`, for
the J1 topology on `D([0,1]; ℝ)`. For `T = 1` these are the paths at speed `k n`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.unitStepPath_levy {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop)
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P') (hY1 : P'.map (fun ω ↦ Y ω 1) = ν) (T : ℝ≥0) :
    TendstoInDistribution
      (fun n (ω : ℕ → ℝ) ↦ unitStepPath (k n * T) fun j ↦ ∑ i ∈ range j, ω i) atTop
      (fun ω ↦ (Y ω).restrictUnit T) (fun n ↦ Measure.infinitePi fun _ : ℕ ↦ ρ n) P' := by
  simpa using (hρ.stepPath_levy hk hY hY1).cadlag_restrictUnit_levy hY T

/-- **Convergence of random walks on `[0, 1]` at the final time.** Let `Y` be a random càdlàg path
which is a Lévy process and `k n → ∞`. The step paths at speed `k n` of the partial sums of
independent draws from `ρ n` converge in distribution in `D([0,1]; ℝ)` to the restriction of `Y` to
`[0, 1]` if and only if the sums of `k n` independent draws from `ρ n`, which have the laws of the
final values of these paths, converge in distribution to `Y 1`. Only the reverse implication uses
`k n → ∞`. -/
theorem IsLevyProcessInLaw.tendstoInDistribution_unitStepPath_iff
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P') (hk : Tendsto k atTop atTop) :
    TendstoInDistribution (fun n (ω : ℕ → ℝ) ↦ unitStepPath (k n) fun j ↦ ∑ i ∈ range j, ω i) atTop
        (fun ω ↦ (Y ω).restrictUnit 1) (fun n ↦ Measure.infinitePi fun _ : ℕ ↦ ρ n) P' ↔
      TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop (fun ω ↦ Y ω 1)
        (fun n ↦ Measure.pi fun _ ↦ ρ n) P' := by
  refine ⟨fun h ↦ tendstoInDistribution_sum_range_infinitePi_iff.1 ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using h.continuous_comp continuous_eval_one
  · simpa using ((hY.tendstoInDistribution_stepPath_iff hk).2 h).cadlag_restrictUnit_levy hY 1

end Rows

/-- **Random walks converging to a Lévy process on a bounded interval.** Let `ξ 0, ξ 1, …` be
independent identically distributed real random variables with partial sums `S j`, such that
`(S n - b n) / a n` converges in distribution to `ν`. Let the random càdlàg path `Y` be a Lévy
process with `Y 1` of law `ν`. Then the paths `t ↦ (S ⌊n T t⌋ - ⌊n T t⌋ b n / n) / a n`,
`t ∈ [0, 1]`, converge in distribution to `t ↦ Y (T t)`, for the J1 topology on `D([0,1]; ℝ)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_unitStepPath_levy {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (h : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, ξ i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P') (hY1 : P'.map (fun ω ↦ Y ω 1) = ν) (T : ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ unitStepPath (n * T) fun j ↦
      (∑ i ∈ range j, ξ i ω - j * b n / n) / a n) atTop (fun ω ↦ (Y ω).restrictUnit T)
      (fun _ ↦ P) P' := by
  simpa using
    (hξ.tendstoInDistribution_stepPath_levy hident h hY hY1).cadlag_restrictUnit_levy hY T

end Levy

/-! ### Donsker's theorem -/

/-- **Donsker's theorem** in the space of càdlàg paths on `[0, 1]`, for the J1 topology. Let `ξ` be
independent identically distributed square-integrable real variables. Then the step paths
`t ↦ (∑ i < ⌊n t⌋, ξ i - ⌊n t⌋ 𝔼[ξ 0]) / √n`, `t ∈ [0, 1]`, converge in distribution to `σ B`, where
`σ²` is the variance of `ξ 0` and `B` is any Brownian motion on `[0, 1]`, on any probability space.
If `σ = 0`, the limit is the zero path. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_unitStepPath_brownian
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ}
    {B : Ω' → C(I, ℝ)} (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hL2 : MemLp (ξ 0) 2 P) (hB : IsBrownianOnUnit B P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ unitStepPath n fun j ↦
        (√n)⁻¹ * (∑ i ∈ range j, ξ i ω - j * P[ξ 0])) atTop
      (fun ω ↦ ofContinuous (√(Var[ξ 0; P]) • B ω)) (fun _ ↦ P) P' := by
  -- The limit on the half-line is a multiple of Wiener measure, restricted here to `[0, 1]`.
  let R (ω : C(ℝ≥0, ℝ)) : C(I, ℝ) := ω.comp ⟨toNNReal, toNNReal_continuous⟩
  have hR : IsBrownianOnUnit R wienerMeasure := isBrownianOnUnit_comp_toNNReal_wienerMeasure
  have h := (hξ.tendstoInDistribution_stepPath_brownian hident hL2
    isPreBrownianReal_eval_wienerMeasure
    (Z := fun ω ↦ Cadlag.ofContinuous (√(Var[ξ 0; P]) • ω)) fun t ↦ .of_forall fun ω ↦ by
      simp).cadlag_restrictUnit (t := 1) (.of_forall fun ω ↦
        (Cadlag.mem_range_ofContinuous.1 (Set.mem_range_self _)).continuousAt)
  have hlim (ω : C(ℝ≥0, ℝ)) : (Cadlag.ofContinuous (√(Var[ξ 0; P]) • ω)).restrictUnit 1 =
      ofContinuous (√(Var[ξ 0; P]) • R ω) := by
    ext t
    simp [R]
  simp only [Cadlag.restrictUnit_stepPath, mul_one, hlim] at h
  -- All Brownian motions on `[0, 1]` have the same law.
  have hg : Measurable fun g : C(I, ℝ) ↦ ofContinuous (√(Var[ξ 0; P]) • g) :=
    (isClosedEmbedding_ofContinuous.continuous.comp (continuous_const_smul _)).measurable
  have hRB : IdentDistrib R B wienerMeasure P' := ⟨hR.aemeasurable, hB.aemeasurable, hR.map_eq hB⟩
  exact h.congr_map h.forall_aemeasurable (hg.comp_aemeasurable hB.aemeasurable)
    (.of_forall fun _ ↦ rfl) (hRB.comp hg).map_eq

end TauCeti
