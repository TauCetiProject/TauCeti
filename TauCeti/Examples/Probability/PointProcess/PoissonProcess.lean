/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Poisson
public import TauCeti.Probability.PointProcess.Poisson.Count
public import TauCeti.Probability.PointProcess.Poisson.Laplace
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic
public import TauCeti.Probability.PointProcess.Poisson.Thinning
public import TauCeti.Probability.Renewal.Exponential.Poisson

/-!
# Examples: the homogeneous Poisson process on the half-line

Worked values for homogeneous Poisson random measures on `ℝ≥0`, whose counts `N_t` count the
points in `(0, t]`.

* The arrivals of independent exponential waiting times of rate `r` put a Poisson number of
  points of mean `r (t - s)` in each window `(s, t]`, so the window is empty with probability
  `exp (-r (t - s))`.
* On the grid `Δ ℕ` the counts form the chain started at `0` with transition `i ↦ i + Poi(r Δ)`.
  Two steps of this kernel give `i + Poi(2 r Δ)`, which is the law of `i + N_{2Δ}`.
* Bernoulli thinning with retention probability `0` keeps nothing and discards the whole
  process, and retention probability `1` swaps the two roles. The two parts are independent in
  both cases.
* Independent processes of rates `1` and `2` superpose to a process with no point in `(0, 1]`
  with probability `exp (-3)`. In particular the superposition is not a Poisson random measure of
  rate `2`, the larger of the two rates.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Theorem 3.3, Corollary 5.9 and Chapter 7.
* Vincent Tassion, *Applied Stochastic Processes*, ETH Zürich, Spring 2025, Chapter 9.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.PoissonProcess

open TauCeti.Probability Measure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ≥0}

/-! ### Exponential renewals -/

section Exponential

variable {T : ℕ → Ω → ℝ≥0}

/-- The arrival measure `ξ = ∑ δ_{S_n}` of independent exponential waiting times of rate `r`
puts a Poisson number of points of mean `r (t - s)` in `(s, t]`. Truncated subtraction makes
the window empty when `t ≤ s`. -/
example (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ renewalArrivalMeasure T ω (Ioc s t))
      ((poissonMeasure (r * (t - s))).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  simpa [smul_nnvolume_Ioc] using
    (isPoissonRandomMeasure_renewalArrivalMeasure_of_expMeasure hT hindep hlaw).hasLaw
      measurableSet_Ioc (by rw [smul_nnvolume_Ioc]; exact ENNReal.coe_lt_top)

/-- The window `(s, t]` receives no exponential renewal arrival with probability
`exp (-r (t - s))`. -/
example (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (s t : ℝ≥0) :
    P.real {ω | renewalArrivalMeasure T ω (Ioc s t) = 0} =
      Real.exp (-((r * (t - s) : ℝ≥0) : ℝ)) := by
  rw [(isPoissonRandomMeasure_renewalArrivalMeasure_of_expMeasure hT hindep
    hlaw).measureReal_apply_eq_zero_eq_exp measurableSet_Ioc
    (by rw [smul_nnvolume_Ioc]; exact ENNReal.coe_ne_top),
    smul_nnvolume_Ioc, ENNReal.coe_toReal]

end Exponential

/-! ### The skeleton chain -/

section Skeleton

variable {M : Ω → Measure ℝ≥0}

/-- Two steps of the kernel `i ↦ i + Poi(r Δ)` give `i + Poi(2 r Δ)`. -/
example (Δ : ℝ≥0) (i : ℕ) :
    (additiveWalk (poissonMeasure (r * Δ)) ^ 2) i =
      (poissonMeasure (r * (2 * Δ))).map (i + ·) := by
  rw [additiveWalk_poissonMeasure_pow, additiveWalk_apply]
  congr 2
  push_cast
  ring

/-- The counts of a homogeneous Poisson random measure of rate `r` on the grid `Δ ℕ` form the
chain started at `0` with transition `i ↦ i + Poi(r Δ)`. -/
example (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) (Δ : ℝ≥0) :
    HasLaw (fun ω (n : ℕ) ↦ ⌊(M ω (Ioc 0 ((n : ℝ≥0) * Δ))).toNNReal⌋₊)
      (markovChainLaw (dirac 0) (poissonMeasure (r * Δ)).additiveWalk) P := by
  have : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  refine hasLaw_markovChainLaw_poissonSkeleton hM.measurable_nat_count hM.ae_monotone_nat_count
    (ae_of_all _ fun ω ↦ by simp) hM.hasIndepIncrements_nat_count r Δ fun t ↦ ?_
  simpa using hM.hasLaw_nat_count_sub_smul_nnvolume le_self_add

/-- Started from `i`, the count at time `2Δ` has the two-step law `(κ ^ 2) i` of the skeleton
kernel `κ : i ↦ i + Poi(r Δ)`. -/
example (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) (Δ : ℝ≥0) (i : ℕ) :
    HasLaw (fun ω ↦ i + ⌊(M ω (Ioc 0 (2 * Δ))).toNNReal⌋₊)
      ((additiveWalk (poissonMeasure (r * Δ)) ^ 2) i) P := by
  rw [additiveWalk_poissonMeasure_pow, additiveWalk_apply]
  have h := (hasLaw_map (P := poissonMeasure (r * (2 * Δ - 0)))
    (measurable_const_add i).aemeasurable).fun_comp (hM.hasLaw_nat_count_Ioc_smul_nnvolume 0 _)
  convert h using 3
  rw [tsub_zero]
  push_cast
  ring

end Skeleton

/-! ### Thinning at the boundary probabilities -/

section Thinning

variable {N : Ω → Measure ℝ≥0}

/-- Thinning with retention probability `0` keeps a Poisson random measure of rate `0`, which is
almost surely zero, and discards one of rate `r`, which is almost surely the original process.
The two parts are independent. -/
example (hN : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) :
    ∃ η : Kernel (Measure ℝ≥0) (Measure ℝ≥0 × Measure ℝ≥0), IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.1) 0 ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.2)
        ((r : ℝ≥0∞) • nnvolume) ∧
      IndepFun (fun z ↦ z.2.1) (fun z ↦ z.2.2) (P ⊗ₘ η.comap N hN.measurable) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.1 = 0 ∧ z.2.2 = N z.1 := by
  obtain ⟨η, hη, h₁, h₂, hind, hadd⟩ := hN.exists_bernoulli_thinning_smul_nnvolume 0
  simp only [unitInterval.toNNReal_zero, zero_mul, tsub_zero, one_mul, ENNReal.coe_zero,
    zero_smul] at h₁ h₂
  refine ⟨η, hη, h₁, h₂, hind, ?_⟩
  filter_upwards [h₁.ae_eq_zero_measure, hadd] with z h0 hsum
  exact ⟨h0, by simpa [h0] using hsum⟩

/-- Thinning with retention probability `1` keeps a Poisson random measure of rate `r`, which is
almost surely the original process, and discards one of rate `0`, which is almost surely zero.
The two parts are independent. -/
example (hN : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) :
    ∃ η : Kernel (Measure ℝ≥0) (Measure ℝ≥0 × Measure ℝ≥0), IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.1)
        ((r : ℝ≥0∞) • nnvolume) ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.2) 0 ∧
      IndepFun (fun z ↦ z.2.1) (fun z ↦ z.2.2) (P ⊗ₘ η.comap N hN.measurable) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.1 = N z.1 ∧ z.2.2 = 0 := by
  obtain ⟨η, hη, h₁, h₂, hind, hadd⟩ := hN.exists_bernoulli_thinning_smul_nnvolume 1
  simp only [unitInterval.toNNReal_one, one_mul, tsub_self, zero_mul, ENNReal.coe_zero,
    zero_smul] at h₁ h₂
  refine ⟨η, hη, h₁, h₂, hind, ?_⟩
  filter_upwards [h₂.ae_eq_zero_measure, hadd] with z h0 hsum
  exact ⟨by simpa [h0] using hsum, h0⟩

end Thinning

/-! ### Superposition adds the rates -/

section Superposition

variable {M₁ M₂ : Ω → Measure ℝ≥0}

/-- Independent Poisson processes of rates `1` and `2` together leave `(0, 1]` empty with
probability `exp (-3)`. -/
example (h₁ : IsPoissonRandomMeasure P M₁ nnvolume)
    (h₂ : IsPoissonRandomMeasure P M₂ ((2 : ℝ≥0∞) • nnvolume)) (hind : IndepFun M₁ M₂ P) :
    P.real {ω | (M₁ ω + M₂ ω) (Ioc 0 1) = 0} = Real.exp (-3) := by
  rw [(isPoissonRandomMeasure_add h₁ h₂ hind).measureReal_apply_eq_zero_eq_exp measurableSet_Ioc
    (by simp)]
  norm_num

/-- The superposition of independent Poisson processes of rates `1` and `2` does not have
rate `2`, the larger of the two rates: that rate would leave `(0, 1]` empty with probability
`exp (-2)` instead of `exp (-3)`. -/
example (h₁ : IsPoissonRandomMeasure P M₁ nnvolume)
    (h₂ : IsPoissonRandomMeasure P M₂ ((2 : ℝ≥0∞) • nnvolume)) (hind : IndepFun M₁ M₂ P) :
    ¬ IsPoissonRandomMeasure P (fun ω ↦ M₁ ω + M₂ ω) ((2 : ℝ≥0∞) • nnvolume) := by
  intro h
  have h₃ := (isPoissonRandomMeasure_add h₁ h₂ hind).measureReal_apply_eq_zero_eq_exp
    (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := 1)) (by simp)
  rw [h.measureReal_apply_eq_zero_eq_exp measurableSet_Ioc (by simp)] at h₃
  norm_num at h₃

end Superposition

end TauCeti.Examples.PoissonProcess
