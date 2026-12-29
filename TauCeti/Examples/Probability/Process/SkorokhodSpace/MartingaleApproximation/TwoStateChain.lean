/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import TauCeti.LinearAlgebra.Matrix.TwoStateGenerator
public import TauCeti.Probability.Process.MartingaleApproximation
public import TauCeti.Probability.Process.Poisson.Filtered
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Exponential.TwoStateGenerator
import TauCeti.MeasureTheory.Integral.IntervalIntegral.NNReal
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Ergodic.Bernoulli.TwoSided
import TauCeti.Probability.Martingale.TimeIntegral
import TauCeti.Probability.Process.Poisson.Existence
import TauCeti.Probability.Process.Progressive

/-!
# The two-state chain and its martingale drifts

The continuous-time Markov chain on `{0, 1}` which jumps from `0` to `1` at rate `a` and from `1`
to `0` at rate `b` is built here by uniformization. Let `N` be a Poisson process of rate `a + b`,
the clock, and let `m 0, m 1, …` be independent Bernoulli marks, independent of the clock, equal to
`true` with probability `a / (a + b)`. The chain starts at `0` and at the `k`-th ring of the clock
moves to `1` if `m k` is `true` and to `0` otherwise, whatever its state: its state at time `t` is
`1` exactly when the clock has rung by time `t` and the mark of the last ring is `true`
(`TauCeti.Examples.TwoStateChain.chain`). From `0` it thus jumps to `1` at rate
`(a + b) · a / (a + b) = a`, and from `1` to `0` at rate `b`; its law at time `t` is the row `0` of
`exp (t • twoStateGenerator a b)`
(`TauCeti.Examples.TwoStateChain.integral_chain_eq_exp_smul_twoStateGenerator`).

The same chain is built from exponential holding times in `TauCeti.Probability.twoStateProcess`,
whose finite-dimensional laws are known. In the uniformized construction the conditional law of
the chain given its whole past comes directly from the independence of the increments of the clock
and of the marks, and this is what the martingale property for the natural filtration needs.

The sample space is the product of the space of the clock with the space `ℕ → Bool` of the marks,
under the product of the law of the clock with that of the marks
(`TauCeti.Examples.TwoStateChain.markLaw`). Given the past of the chain up to time `s`, the chain
keeps its state up to time `t` if the clock does not ring in `(s, t]`, which has probability
`e^{-(a + b)(t - s)}`, and is otherwise at `1` with probability `a / (a + b)`, independently of the
past. So for an event `A` of the past up to time `s`
(`TauCeti.Examples.TwoStateChain.setIntegral_chain`),

`E[X t; A] = e^{-(a + b)(t - s)} E[X s; A] + (1 - e^{-(a + b)(t - s)}) (a / (a + b)) P(A)`.

Differentiating in `t`, for every function `f` the process `f (X t) - ∫_0^t A f (X s) ds` is a
martingale for the natural filtration of the chain, where `A f 0 = a (f 1 - f 0)` and
`A f 1 = b (f 0 - f 1)` is the generator of the chain
(`TauCeti.Examples.TwoStateChain.hasMartingaleDrift_chain`). The mean of `|A f (X t)|` is at most
`2 a |f 1 - f 0|`, whatever `b` is
(`TauCeti.Examples.TwoStateChain.integral_abs_generator_chain_le`), so the drifts `A f (X t)` are
bounded in `L¹` on `[0, T]` uniformly in `b`
(`TauCeti.Examples.TwoStateChain.lintegral_eLpNorm_one_generator_chain_le`).

For `a = 1` and `b = n` these are the chains which Ethier and Kurtz, Remark 9.5(a), use to show that
a bound on the drifts in `L¹` does not give the tightness of the laws of the paths that a bound in
`L^p`, `p > 1`, gives: their excursions to `1` last a time of order `1 / n`.

## Main definitions

* `TauCeti.Examples.TwoStateChain.markLaw a b`: the law of the independent marks.
* `TauCeti.Examples.TwoStateChain.chain N t`: the state at time `t`, as a function of the clock
  and the marks.
* `TauCeti.Examples.TwoStateChain.generator a b f`: the generator of the chain.

## Main results

* `TauCeti.Examples.TwoStateChain.setIntegral_chain`: the conditional law of the chain at time `t`
  given its past up to time `s`, integrated over an event of that past.
* `TauCeti.Examples.TwoStateChain.integral_chain`:
  `P(X t = 1) = (a / (a + b)) (1 - e^{-(a + b) t})`, the entry `(0, 1)` of
  `exp (t • twoStateGenerator a b)`.
* `TauCeti.Examples.TwoStateChain.hasMartingaleDrift_chain`: `f (X t)` has martingale drift
  `A f (X t)` for the natural filtration of the chain.
* `TauCeti.Examples.TwoStateChain.lintegral_eLpNorm_one_generator_chain_le`: the bound in `L¹` of
  the drifts, uniform in `b`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Remark 9.5(a), p. 145, for the chains with `a = 1` and `b = n`; Chapter 4, §2, for
  jump processes with bounded rates, run as a Markov chain at the rings of a Poisson clock.
-/

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

public section

namespace TauCeti.Examples.TwoStateChain

/-- The probability `a / (a + b)` that the two-state chain is in state `1` after a ring of its
clock. It is `0` if `a = b = 0`. -/
noncomputable def markProb (a b : ℝ≥0) : I :=
  ⟨a / (a + b), unitInterval.div_mem a.coe_nonneg (by positivity) (by simp)⟩

@[simp]
theorem coe_markProb (a b : ℝ≥0) : (markProb a b : ℝ) = a / (a + b) := (rfl)

/-- The law of the marks of the rings of the clock: independent marks, each `true` with probability
`a / (a + b)`. -/
noncomputable def markLaw (a b : ℝ≥0) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ Ber(true, false, markProb a b)

theorem markLaw_def (a b : ℝ≥0) :
    markLaw a b = Measure.infinitePi fun _ ↦ Ber(true, false, markProb a b) := (rfl)

instance (a b : ℝ≥0) : IsProbabilityMeasure (markLaw a b) := by
  rw [markLaw_def]
  infer_instance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The state at time `t` of the two-state chain driven by the clock `N` and the marks: `1` if the
clock has rung by time `t` and the mark of its last ring is `true`, and `0` otherwise. -/
noncomputable def chain (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω × (ℕ → Bool)) : ℝ :=
  if N t ω.1 ≠ 0 ∧ ω.2 (N t ω.1) = true then 1 else 0

theorem chain_def (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω × (ℕ → Bool)) :
    chain N t ω = if N t ω.1 ≠ 0 ∧ ω.2 (N t ω.1) = true then 1 else 0 := (rfl)

/-- The chain is `0` before the first ring of its clock. -/
theorem chain_of_eq_zero {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0} {ω : Ω × (ℕ → Bool)} (h : N t ω.1 = 0) :
    chain N t ω = 0 := by
  simp [chain_def, h]

/-- After a ring of its clock, the chain is `1` exactly when the mark of the last ring is `true`. -/
theorem chain_of_ne_zero {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0} {ω : Ω × (ℕ → Bool)} (h : N t ω.1 ≠ 0) :
    chain N t ω = if ω.2 (N t ω.1) = true then 1 else 0 := by
  simp [chain_def, h]

/-- The chain only takes the values `0` and `1`. -/
theorem chain_eq_zero_or_eq_one (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω × (ℕ → Bool)) :
    chain N t ω = 0 ∨ chain N t ω = 1 := by
  rw [chain_def]
  split_ifs <;> simp

/-- The state of the chain only depends on the number of rings of the clock and on the marks. -/
theorem chain_eq_of_eq {N : ℝ≥0 → Ω → ℕ} {s t : ℝ≥0} {ω : Ω × (ℕ → Bool)}
    (h : N t ω.1 = N s ω.1) : chain N t ω = chain N s ω := by
  simp only [chain_def, h]

/-- A function of the chain is affine in the state. -/
theorem comp_chain (f : ℝ → ℝ) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω × (ℕ → Bool)) :
    f (chain N t ω) = f 0 + (f 1 - f 0) * chain N t ω := by
  rcases chain_eq_zero_or_eq_one N t ω with h | h <;> simp [h]

/-- The state of the chain, a function of the number of rings and of the marks. -/
private theorem measurable_chain_aux :
    Measurable fun p : ℕ × (ℕ → Bool) ↦ if p.1 ≠ 0 ∧ p.2 p.1 = true then (1 : ℝ) else 0 :=
  measurable_from_prod_countable_right fun k ↦
    (measurable_of_countable fun c : Bool ↦ if k ≠ 0 ∧ c = true then (1 : ℝ) else 0).comp
      (measurable_pi_apply k)

/-- The chain is measurable at every time if the clock is. The statement is for every
σ-algebra on the space of the clock. -/
theorem measurable_chain {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0} (hN : Measurable (N t)) :
    Measurable (chain N t) :=
  measurable_chain_aux.comp ((hN.comp measurable_fst).prodMk measurable_snd)

/-- The chain is integrable for every finite measure, as a bounded measurable function. -/
theorem integrable_chain {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0} (hN : Measurable (N t))
    (μ : Measure (Ω × (ℕ → Bool))) [IsFiniteMeasure μ] : Integrable (chain N t) μ :=
  .of_bound (C := 1) (measurable_chain hN).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rcases chain_eq_zero_or_eq_one N t ω with h | h <;> simp [h])

/-- The chain is strongly measurable at every time if the clock is. -/
theorem stronglyMeasurable_chain {N : ℝ≥0 → Ω → ℕ} (hN : ∀ t, Measurable (N t)) (t : ℝ≥0) :
    StronglyMeasurable (chain N t) :=
  (measurable_chain (hN t)).stronglyMeasurable

/-- The chain has right-continuous paths if its clock does. -/
theorem isRightContinuous_chain {N : ℝ≥0 → Ω → ℕ} (hN : ∀ ω, IsRightContinuous (N · ω))
    (ω : Ω × (ℕ → Bool)) : IsRightContinuous (chain N · ω) := by
  simp only [chain_def]
  exact (hN ω.1).fun_continuous_comp (continuous_of_discreteTopology (f := fun k : ℕ ↦
    if k ≠ 0 ∧ ω.2 k = true then (1 : ℝ) else 0))

/-- The generator of the two-state chain: `A f 0 = a (f 1 - f 0)` and `A f x = b (f 0 - f 1)` for
`x ≠ 0`, in particular `A f 1 = b (f 0 - f 1)`. -/
noncomputable def generator (a b : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then a * (f 1 - f 0) else b * (f 0 - f 1)

theorem generator_def (a b : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) :
    generator a b f x = if x = 0 then a * (f 1 - f 0) else b * (f 0 - f 1) := (rfl)

@[simp]
theorem generator_zero (a b : ℝ≥0) (f : ℝ → ℝ) : generator a b f 0 = a * (f 1 - f 0) := by
  simp [generator_def]

@[simp]
theorem generator_one (a b : ℝ≥0) (f : ℝ → ℝ) : generator a b f 1 = b * (f 0 - f 1) := by
  simp [generator_def]

/-- The generator applied to the chain is affine in the state. -/
theorem generator_chain (a b : ℝ≥0) (f : ℝ → ℝ) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0)
    (ω : Ω × (ℕ → Bool)) :
    generator a b f (chain N t ω) = (f 1 - f 0) * (a - (a + b) * chain N t ω) := by
  rcases chain_eq_zero_or_eq_one N t ω with h | h <;> simp [h] <;> ring

/-- The absolute value of the generator applied to the chain. -/
theorem abs_generator_chain (a b : ℝ≥0) (f : ℝ → ℝ) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0)
    (ω : Ω × (ℕ → Bool)) :
    |generator a b f (chain N t ω)| = |f 1 - f 0| * (a + (b - a) * chain N t ω) := by
  rcases chain_eq_zero_or_eq_one N t ω with h | h <;>
    simp [h, abs_mul, abs_sub_comm (f 0)] <;> ring

/-- The generator applied to the chain is bounded by `|f 1 - f 0| (a + b)`. -/
theorem abs_generator_chain_le (a b : ℝ≥0) (f : ℝ → ℝ) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0)
    (ω : Ω × (ℕ → Bool)) : |generator a b f (chain N t ω)| ≤ |f 1 - f 0| * (a + b) := by
  rw [abs_generator_chain]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases chain_eq_zero_or_eq_one N t ω with h | h <;> simp [h]

/-! ### The law of the chain given its past -/

/-- Integrating the indicator of a later mark over an event of the earlier marks: the mark `j` is
independent of the marks `0, …, i` for `i < j`, and `true` with probability `a / (a + b)`. -/
private theorem setIntegral_mark (a b : ℝ≥0) {i j : ℕ} (hij : i < j) {S : Set (ℕ → Bool)}
    (hS : MeasurableSet[.comap (fun β (k : Finset.Iic i) ↦ β k) inferInstance] S) :
    ∫ β in S, (if β j = true then (1 : ℝ) else 0) ∂markLaw a b =
      a / (a + b) * (markLaw a b).real S := by
  obtain ⟨C, hC, rfl⟩ := hS
  have hind : IndepFun (fun β (k : Finset.Iic i) ↦ β k) (fun β : ℕ → Bool ↦ β j) (markLaw a b) :=
    ((iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id).indepFun_finset
      (Finset.Iic i) {j} (by simpa using hij.not_ge) fun _ ↦ measurable_pi_apply _).comp
        measurable_id (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)
  have hj : (markLaw a b).real ((fun β : ℕ → Bool ↦ β j) ⁻¹' {true}) = a / (a + b) := by
    rw [markLaw_def, ← coe_markProb]
    exact Measure.infinitePi_bernoulli_real_apply_eq_true (markProb a b) j
  have hind' : (markLaw a b).real ((fun β (k : Finset.Iic i) ↦ β k) ⁻¹' C ∩
      (fun β : ℕ → Bool ↦ β j) ⁻¹' {true}) =
      (markLaw a b).real ((fun β (k : Finset.Iic i) ↦ β k) ⁻¹' C) *
        (markLaw a b).real ((fun β : ℕ → Bool ↦ β j) ⁻¹' {true}) := by
    simp only [measureReal_def, ENNReal.toReal_mul,
      hind.measure_inter_preimage_eq_mul _ _ hC (measurableSet_singleton _)]
  calc ∫ β in (fun β (k : Finset.Iic i) ↦ β k) ⁻¹' C, (if β j = true then (1 : ℝ) else 0)
        ∂markLaw a b
      = ∫ β in (fun β (k : Finset.Iic i) ↦ β k) ⁻¹' C,
          ((fun β : ℕ → Bool ↦ β j) ⁻¹' {true}).indicator 1 β ∂markLaw a b := by
        congr with β
        by_cases h : β j = true <;> simp [h]
    _ = (markLaw a b).real ((fun β (k : Finset.Iic i) ↦ β k) ⁻¹' C ∩
          (fun β : ℕ → Bool ↦ β j) ⁻¹' {true}) := by
        rw [setIntegral_indicator ((measurable_pi_apply j) (measurableSet_singleton _))]
        simp [inter_comm]
    _ = a / (a + b) * (markLaw a b).real ((fun β (k : Finset.Iic i) ↦ β k) ⁻¹' C) := by
        rw [hind', hj, mul_comm]

variable {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} {N : ℝ≥0 → Ω → ℕ}

/-- An event of the past of the chain up to time `s` only depends on the past of the clock and on
the marks. -/
private theorem natural_le_prod (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (s : ℝ≥0) :
    Filtration.natural (chain N) (stronglyMeasurable_chain hN.measurable_eval_nat) s ≤
      @Prod.instMeasurableSpace Ω (ℕ → Bool) (𝒢 s) _ := by
  rw [Filtration.natural_eq_comap]
  let : MeasurableSpace Ω := 𝒢 s
  exact (measurable_pi_iff.2 fun r : Iic s ↦
    measurable_chain ((hN.adapted_nat r).mono (𝒢.mono r.property) le_rfl)).comap_le

/-- Given the clock, an event of the past of the chain up to time `s` only depends on the marks of
the rings up to time `s`. -/
private theorem measurableSet_preimage_prodMk (hNm : ∀ t, Measurable (N t))
    (hmono : ∀ ω, Monotone (N · ω)) {s : ℝ≥0} {A : Set (Ω × (ℕ → Bool))}
    (hA : MeasurableSet[Filtration.natural (chain N) (stronglyMeasurable_chain hNm) s] A) (ω : Ω) :
    MeasurableSet[.comap (fun β (k : Finset.Iic (N s ω)) ↦ β k) inferInstance]
      (Prod.mk ω ⁻¹' A) := by
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨C, hC, rfl⟩ := hA
  let m : MeasurableSpace (ℕ → Bool) := .comap (fun β (k : Finset.Iic (N s ω)) ↦ β k) inferInstance
  have hR : Measurable[m] fun β (k : Finset.Iic (N s ω)) ↦ β k := comap_measurable _
  have hΦ : Measurable[m] fun β (r : Iic s) ↦ chain N r (ω, β) := by
    refine @measurable_pi_iff _ _ _ m _ _ |>.2 fun r ↦ ?_
    have hr : N r ω ∈ Finset.Iic (N s ω) := Finset.mem_Iic.2 (hmono ω r.property)
    exact (measurable_of_countable fun c : Bool ↦ if N r ω ≠ 0 ∧ c = true then (1 : ℝ) else 0).comp
      ((measurable_pi_apply (⟨N r ω, hr⟩ : Finset.Iic (N s ω))).comp hR)
  exact hΦ hC

/-- Integrating the chain at time `t` over the marks, for a fixed clock: if the clock does not ring
in `(s, t]` the state is that at time `s`; otherwise it is the indicator of the mark of a ring after
time `s`, which is independent of the section of an event of the past up to time `s`. -/
private theorem integral_indicator_chain_prodMk (hNm : ∀ t, Measurable (N t))
    (hmono : ∀ ω, Monotone (N · ω)) {s t : ℝ≥0} (hst : s ≤ t) {A : Set (Ω × (ℕ → Bool))}
    (hA : MeasurableSet[Filtration.natural (chain N) (stronglyMeasurable_chain hNm) s] A) (ω : Ω) :
    ∫ β, A.indicator (chain N t) (ω, β) ∂markLaw a b =
      if N t ω = N s ω then ∫ β, A.indicator (chain N s) (ω, β) ∂markLaw a b
      else a / (a + b) * (markLaw a b).real (Prod.mk ω ⁻¹' A) := by
  have hS := measurableSet_preimage_prodMk hNm hmono hA ω
  split_ifs with h
  · simp only [indicator, chain_eq_of_eq (ω := (ω, _)) h]
  · have hlt : N s ω < N t ω := (hmono ω hst).lt_of_ne' h
    have hind (β : ℕ → Bool) : A.indicator (chain N t) (ω, β) =
        (Prod.mk ω ⁻¹' A).indicator (fun β ↦ if β (N t ω) = true then (1 : ℝ) else 0) β := by
      simp only [indicator, mem_preimage, chain_of_ne_zero (ω := (ω, β)) (by omega : N t ω ≠ 0)]
      rfl
    simp_rw [hind]
    rw [integral_indicator (MeasurableSpace.comap_le_iff_le_map.2
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).le_map _ hS),
      setIntegral_mark a b hlt hS]

/-- Whether the clock rings in `(s, t]` is independent of its past up to time `s`: for integrable
functions `G` and `H` of that past, the mean of `G` where the clock does not ring in `(s, t]` and of
`ρ H` where it does is `e^{-α(t - s)} E G + (1 - e^{-α(t - s)}) ρ E H`. -/
private theorem integral_ite_eq {α : ℝ≥0}
    (hN : IsFilteredPoissonProcess 𝒢 α (fun t ω ↦ (N t ω : ℝ)) P) {s t : ℝ≥0} (hst : s ≤ t)
    {G H : Ω → ℝ} (hG : StronglyMeasurable[𝒢 s] G) (hH : StronglyMeasurable[𝒢 s] H)
    (hGi : Integrable G P) (hHi : Integrable H P) (ρ : ℝ) :
    ∫ ω, (if N t ω = N s ω then G ω else ρ * H ω) ∂P =
      exp (-(α * (t - s) : ℝ)) * ∫ ω, G ω ∂P +
        (1 - exp (-(α * (t - s) : ℝ))) * ρ * ∫ ω, H ω ∂P := by
  have := hN.isProbabilityMeasure
  set E : Set Ω := {ω | (N t ω : ℝ) - N s ω = 0}
  have hE : MeasurableSet[.comap (fun ω ↦ (N t ω : ℝ) - N s ω) inferInstance] E :=
    ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hEm : MeasurableSet E :=
    ((hN.measurable t).sub (hN.measurable s)) (measurableSet_singleton 0)
  have hindep : IndepFun (E.indicator (1 : Ω → ℝ)) (fun ω ↦ G ω - ρ * H ω) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (hN.indep_sub hst) ?_) ?_
    · let m : MeasurableSpace Ω := .comap (fun ω ↦ (N t ω : ℝ) - N s ω) inferInstance
      have hm : Measurable[m] (E.indicator (1 : Ω → ℝ)) := measurable_const.indicator hE
      exact hm.comap_le
    · exact (hG.measurable.sub (hH.measurable.const_mul _)).comap_le
  have hPE : ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P = exp (-(α * (t - s) : ℝ)) := by
    rw [integral_indicator_one hEm]
    exact hN.measureReal_sub_eq_zero hst
  have hsplit (ω : Ω) : (if N t ω = N s ω then G ω else ρ * H ω) =
      ρ * H ω + E.indicator 1 ω * (G ω - ρ * H ω) := by
    by_cases h : N t ω = N s ω <;> simp [E, h, indicator, sub_eq_zero, Nat.cast_inj]
  have hEi : Integrable (fun ω ↦ E.indicator (1 : Ω → ℝ) ω * (G ω - ρ * H ω)) P := by
    refine (hGi.sub (hHi.const_mul _)).bdd_mul (c := 1) ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (measurable_const.indicator hEm).aestronglyMeasurable
    · by_cases hω : ω ∈ E <;> simp [hω]
  simp_rw [hsplit]
  rw [integral_add (hHi.const_mul _) hEi, hindep.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator hEm).aestronglyMeasurable
    (hGi.sub (hHi.const_mul _)).aestronglyMeasurable, hPE, integral_sub hGi (hHi.const_mul _),
    integral_const_mul]
  ring

/-- **The law of the chain given its past.** Let `A` be an event of the past of the chain up to time
`s ≤ t`. Then
`E[X t; A] = e^{-(a + b)(t - s)} E[X s; A] + (1 - e^{-(a + b)(t - s)}) (a / (a + b)) P(A)`:
the chain keeps its state if its clock does not ring in `(s, t]`, and is otherwise at `1` with
probability `a / (a + b)`, independently of the past. -/
theorem setIntegral_chain
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (hmono : ∀ ω, Monotone (N · ω)) {s t : ℝ≥0} (hst : s ≤ t) {A : Set (Ω × (ℕ → Bool))}
    (hA : MeasurableSet[Filtration.natural (chain N)
      (stronglyMeasurable_chain hN.measurable_eval_nat) s] A) :
    ∫ ω in A, chain N t ω ∂P.prod (markLaw a b) =
      exp (-((a + b) * (t - s) : ℝ)) * ∫ ω in A, chain N s ω ∂P.prod (markLaw a b) +
        (1 - exp (-((a + b) * (t - s) : ℝ))) * (a / (a + b)) * (P.prod (markLaw a b)).real A := by
  have := hN.isProbabilityMeasure
  have hNm := hN.measurable_eval_nat
  have hAm : MeasurableSet A := Filtration.le _ s A hA
  have hA𝒢 := natural_le_prod hN s A hA
  -- Fubini: integrate over the marks first.
  have hfub (r : ℝ≥0) : ∫ ω in A, chain N r ω ∂P.prod (markLaw a b) =
      ∫ ω, ∫ β, A.indicator (chain N r) (ω, β) ∂markLaw a b ∂P := by
    rw [← integral_indicator hAm, integral_prod _ ((integrable_chain (hNm r) _).indicator hAm)]
  have hμA : (P.prod (markLaw a b)).real A =
      ∫ ω, (markLaw a b).real (Prod.mk ω ⁻¹' A) ∂P := by
    simp_rw [measureReal_def]
    rw [Measure.prod_apply hAm, integral_toReal
      (measurable_measure_prodMk_left hAm).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  -- The integrals over the marks are bounded functions of the past of the clock.
  have hG : StronglyMeasurable[𝒢 s] fun ω ↦ ∫ β, A.indicator (chain N s) (ω, β) ∂markLaw a b := by
    let : MeasurableSpace Ω := 𝒢 s
    exact ((measurable_chain (hN.adapted_nat s)).indicator
      hA𝒢).stronglyMeasurable.integral_prod_right'
  have hH : StronglyMeasurable[𝒢 s] fun ω ↦ (markLaw a b).real (Prod.mk ω ⁻¹' A) := by
    let : MeasurableSpace Ω := 𝒢 s
    exact (measurable_measure_prodMk_left hA𝒢).ennreal_toReal.stronglyMeasurable
  have hGi : Integrable (fun ω ↦ ∫ β, A.indicator (chain N s) (ω, β) ∂markLaw a b) P :=
    .of_bound (hG.mono (𝒢.le s)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const 1) (ae_of_all _ fun β ↦ ?_)).trans
        (by simp))
      rcases chain_eq_zero_or_eq_one N s (ω, β) with h | h <;> by_cases hω : (ω, β) ∈ A <;>
        simp [hω, h])
  have hHi : Integrable (fun ω ↦ (markLaw a b).real (Prod.mk ω ⁻¹' A)) P :=
    .of_bound (hH.mono (𝒢.le s)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  rw [hfub t, funext (integral_indicator_chain_prodMk hNm hmono hst hA),
    integral_ite_eq hN hst hG hH hGi hHi, hfub s, hμA, NNReal.coe_add]

/-- The chain starts at `0`. -/
private theorem integral_chain_zero
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P) :
    ∫ ω, chain N 0 ω ∂P.prod (markLaw a b) = 0 := by
  have := hN.isProbabilityMeasure
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN.eval_zero_ae_eq_zero] with ω hω
  exact chain_of_eq_zero (by exact_mod_cast hω)

/-- **The probability that the chain is in state `1`** at time `t` is
`(a / (a + b)) (1 - e^{-(a + b) t})`. -/
theorem integral_chain
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (hmono : ∀ ω, Monotone (N · ω)) (t : ℝ≥0) :
    ∫ ω, chain N t ω ∂P.prod (markLaw a b) = a / (a + b) * (1 - exp (-((a + b) * t : ℝ))) := by
  have := hN.isProbabilityMeasure
  have h := setIntegral_chain hN hmono (zero_le : 0 ≤ t) MeasurableSet.univ
  simp only [Measure.restrict_univ, integral_chain_zero hN, NNReal.coe_zero, sub_zero, mul_zero,
    zero_add, probReal_univ, mul_one] at h
  rw [h, mul_comm]

/-- The law of the chain at time `t` is the row `0` of the transition matrix
`exp (t • twoStateGenerator a b)` of the two-state chain with rates `a` and `b`, as for the chain
`TauCeti.Probability.twoStateProcess` built from exponential holding times. -/
theorem integral_chain_eq_exp_smul_twoStateGenerator
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (hmono : ∀ ω, Monotone (N · ω)) (t : ℝ≥0) :
    ∫ ω, chain N t ω ∂P.prod (markLaw a b) =
      NormedSpace.exp ((t : ℝ) • twoStateGenerator a b) 0 1 := by
  rw [integral_chain hN hmono]
  rcases eq_or_ne ((a : ℝ) + b) 0 with hab | hab
  · obtain rfl : a = 0 := NNReal.coe_eq_zero.1 <|
      le_antisymm (by linarith [b.coe_nonneg]) a.coe_nonneg
    obtain rfl : b = 0 := NNReal.coe_eq_zero.1 (by simpa using hab)
    simp [twoStateGenerator_zero]
  · rw [exp_smul_twoStateGenerator_apply_zero_one hab]

/-- The mean of `f (X t)` over an event `A` is affine in the mean of the chain over `A`. -/
private theorem setIntegral_comp_chain [IsFiniteMeasure P] {Q : Measure (ℕ → Bool)}
    [IsFiniteMeasure Q] (hNm : ∀ t, Measurable (N t)) (f : ℝ → ℝ) (t : ℝ≥0)
    (A : Set (Ω × (ℕ → Bool))) :
    ∫ ω in A, f (chain N t ω) ∂P.prod Q =
      f 0 * (P.prod Q).real A + (f 1 - f 0) * ∫ ω in A, chain N t ω ∂P.prod Q := by
  simp_rw [comp_chain f N t]
  rw [integral_add (integrable_const _) ((integrable_chain (hNm t) _).const_mul _),
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (f 0)]

/-- **Dynkin's formula on events of the past.** For an event `A` of the past of the chain up to time
`s ≤ t`, `E[f (X t); A] - E[f (X s); A] = ∫_s^t E[A f (X r); A] dr`. -/
private theorem setIntegral_comp_chain_sub
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (hmono : ∀ ω, Monotone (N · ω)) (f : ℝ → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set (Ω × (ℕ → Bool))} (hA : MeasurableSet[Filtration.natural (chain N)
      (stronglyMeasurable_chain hN.measurable_eval_nat) s] A) :
    ∫ ω in A, f (chain N t ω) ∂P.prod (markLaw a b) -
        ∫ ω in A, f (chain N s ω) ∂P.prod (markLaw a b) =
      ∫ r in Ioc s t, ∫ ω in A, generator a b f (chain N r ω) ∂P.prod (markLaw a b) ∂nnvolume := by
  have := hN.isProbabilityMeasure
  have hNm := hN.measurable_eval_nat
  set c := ∫ ω in A, chain N s ω ∂P.prod (markLaw a b)
  set q := (P.prod (markLaw a b)).real A
  set ρ : ℝ := a / (a + b)
  set φ : ℝ → ℝ := fun x ↦ ρ * q + exp (-((a + b) * (x - s) : ℝ)) * (c - ρ * q)
  have hφ {r : ℝ≥0} (hr : s ≤ r) : ∫ ω in A, chain N r ω ∂P.prod (markLaw a b) = φ r := by
    rw [setIntegral_chain hN hmono hr hA]
    simp only [φ]
    ring
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ (f 1 - f 0) * φ x)
      ((f 1 - f 0) * (a * q - (a + b) * φ x)) x := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -((a + b) * (x - s) : ℝ)) (-((a + b) : ℝ)) x := by
      simpa using (((hasDerivAt_id x).sub_const (s : ℝ)).const_mul ((a : ℝ) + b)).fun_neg
    refine (((hlin.exp.mul_const (c - ρ * q)).const_add (ρ * q)).const_mul
      (f 1 - f 0)).congr_deriv ?_
    have hρ : ((a : ℝ) + b) * ρ = a :=
      mul_div_cancel_of_imp' fun h ↦ by linarith [a.coe_nonneg, b.coe_nonneg]
    simp only [φ]
    linear_combination (f 1 - f 0) * q * hρ
  have hint (r : ℝ≥0) : ∫ ω in A, generator a b f (chain N r ω) ∂P.prod (markLaw a b) =
      (f 1 - f 0) * (a * q - (a + b) * ∫ ω in A, chain N r ω ∂P.prod (markLaw a b)) := by
    rw [setIntegral_comp_chain hNm, generator_zero, generator_one]
    simp only [q]
    ring
  have hcont : Continuous fun x ↦ (f 1 - f 0) * (a * q - (a + b) * φ x) := by fun_prop
  -- Dynkin's formula is the fundamental theorem of calculus for `(f 1 - f 0) * φ`.
  calc ∫ ω in A, f (chain N t ω) ∂P.prod (markLaw a b) -
        ∫ ω in A, f (chain N s ω) ∂P.prod (markLaw a b)
      = (f 1 - f 0) * φ t - (f 1 - f 0) * φ s := by
        rw [setIntegral_comp_chain hNm, setIntegral_comp_chain hNm, hφ hst, hφ le_rfl]
        ring
    _ = ∫ x in (s : ℝ)..t, (f 1 - f 0) * (a * q - (a + b) * φ x) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          (hcont.intervalIntegrable _ _)).symm
    _ = ∫ r in Ioc s t, (f 1 - f 0) * (a * q - (a + b) * φ r) ∂nnvolume := by
        rw [setIntegral_Ioc_nnvolume _ hst]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hx
        simp only [Real.coe_toNNReal x (s.coe_nonneg.trans hx.1)]
    _ = ∫ r in Ioc s t, ∫ ω in A, generator a b f (chain N r ω) ∂P.prod (markLaw a b) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [hint r, hφ hr.1.le]

/-- **The martingale drifts of the chain.** For every function `f`, the process
`f (X t) - ∫_0^t A f (X s) ds` is a martingale for the natural filtration of the chain, where `A` is
the generator of the chain. -/
theorem hasMartingaleDrift_chain
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (hmono : ∀ ω, Monotone (N · ω)) (hrc : ∀ ω, IsRightContinuous (N · ω)) (f : ℝ → ℝ) :
    HasMartingaleDrift
      (Filtration.natural (chain N) (stronglyMeasurable_chain hN.measurable_eval_nat))
      (P.prod (markLaw a b)) (fun t ω ↦ f (chain N t ω))
      (fun t ω ↦ generator a b f (chain N t ω)) := by
  have := hN.isProbabilityMeasure
  set F := Filtration.natural (chain N) (stronglyMeasurable_chain hN.measurable_eval_nat)
  have hX : StronglyAdapted F (chain N) := Filtration.stronglyAdapted_natural _
  -- The chain has right-continuous paths, so it and its drifts are progressive.
  have hZp : IsStronglyProgressive F fun t ω ↦ generator a b f (chain N t ω) := by
    simp_rw [generator_chain]
    exact fun t ↦ (by fun_prop : Continuous fun x : ℝ ↦ (f 1 - f 0) * (a - (a + b) * x)
      ).comp_stronglyMeasurable
        (hX.isStronglyProgressive_of_isRightContinuous (isRightContinuous_chain hrc) t)
  have hfin (t : ℝ≥0) : IsFiniteMeasure (nnvolume.restrict (Iic t)) :=
    ⟨by simp [ENNReal.coe_lt_top]⟩
  refine ⟨hZp.stronglyMeasurable_uncurry.measurable,
    StronglyAdapted.martingale_sub_setIntegral_Iic (fun t ↦ ?_) (fun t ↦ ?_) hZp
      (fun t ↦ .of_bound hZp.stronglyMeasurable_uncurry.aestronglyMeasurable _
        (ae_of_all _ fun p ↦ abs_generator_chain_le a b f N p.1 p.2))
      fun s t hst A hA ↦ setIntegral_comp_chain_sub hN hmono f hst hA⟩
  · simp_rw [comp_chain f N t]
    exact stronglyMeasurable_const.add (stronglyMeasurable_const.mul (hX t))
  · simp_rw [comp_chain f N t]
    exact (integrable_const _).add ((integrable_chain (hN.measurable_eval_nat t) _).const_mul _)

/-! ### The drifts are bounded in `L¹` uniformly in `b` -/

/-- The mean of `|A f (X t)|` is `|f 1 - f 0| (a + (b - a) (a / (a + b)) (1 - e^{-(a + b) t}))`:
the drift is `a (f 1 - f 0)` in state `0` and `b (f 0 - f 1)` in state `1`. -/
theorem integral_abs_generator_chain
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (hmono : ∀ ω, Monotone (N · ω)) (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ ω, |generator a b f (chain N t ω)| ∂P.prod (markLaw a b) =
      |f 1 - f 0| * (a + (b - a) * (a / (a + b) * (1 - exp (-((a + b) * t : ℝ))))) := by
  have := hN.isProbabilityMeasure
  simp_rw [abs_generator_chain]
  rw [integral_const_mul, integral_add (integrable_const _)
    ((integrable_chain (hN.measurable_eval_nat t) _).const_mul _), integral_const_mul,
    integral_chain hN hmono t]
  simp

/-- **The drifts of the chain are bounded in `L¹`, uniformly in `b`:** the mean of `|A f (X t)|` is
at most `2 a |f 1 - f 0|`. -/
theorem integral_abs_generator_chain_le
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (hmono : ∀ ω, Monotone (N · ω)) (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ ω, |generator a b f (chain N t ω)| ∂P.prod (markLaw a b) ≤ 2 * a * |f 1 - f 0| := by
  rw [integral_abs_generator_chain hN hmono f t, mul_comm (2 * (a : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hx0 : 0 ≤ 1 - exp (-((a + b) * t : ℝ)) := sub_nonneg.2 (exp_le_one_iff.2 (by
    simp only [neg_nonpos]; positivity))
  have hx1 : 1 - exp (-((a + b) * t : ℝ)) ≤ 1 := sub_le_self _ (exp_pos _).le
  have hρ0 : 0 ≤ (a : ℝ) / (a + b) := by positivity
  have ha := a.coe_nonneg
  have hb := b.coe_nonneg
  have hρ : ((a : ℝ) + b) * (a / (a + b)) = a := mul_div_cancel_of_imp' fun h ↦ by linarith
  nlinarith [mul_nonneg hb hρ0, mul_nonneg ha hρ0,
    mul_nonneg (mul_nonneg hb hρ0) (sub_nonneg.2 hx1), mul_nonneg (mul_nonneg ha hρ0) hx0]

/-- **The drifts of the chain are bounded in `L¹` on `[0, T]`, uniformly in `b`:** the mean of the
`L¹` norm of `s ↦ A f (X s)` on `[0, T]` is at most `2 a |f 1 - f 0| T`. -/
theorem lintegral_eLpNorm_one_generator_chain_le
    (hN : IsFilteredPoissonProcess 𝒢 (a + b) (fun t ω ↦ (N t ω : ℝ)) P)
    (hmono : ∀ ω, Monotone (N · ω)) (hrc : ∀ ω, IsRightContinuous (N · ω)) (f : ℝ → ℝ)
    (T : ℝ≥0) :
    ∫⁻ ω, eLpNorm (generator a b f <| chain N · ω) 1 (nnvolume.restrict (Iic T))
      ∂P.prod (markLaw a b) ≤ ENNReal.ofReal (2 * a * |f 1 - f 0| * T) := by
  have := hN.isProbabilityMeasure
  have hZ := (hasMartingaleDrift_chain hN hmono hrc f).measurable_uncurry
  have hbound (t : ℝ≥0) : ∫⁻ ω, ‖generator a b f (chain N t ω)‖ₑ ∂P.prod (markLaw a b) ≤
      ENNReal.ofReal (2 * a * |f 1 - f 0|) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm]
    · exact ENNReal.ofReal_le_ofReal (integral_abs_generator_chain_le hN hmono f t)
    · refine .of_bound (hZ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (|f 1 - f 0| * (a + b)) (ae_of_all _ fun ω ↦ ?_)
      exact abs_generator_chain_le a b f N t ω
  have hZω (ω : Ω × (ℕ → Bool)) : Measurable fun t ↦ generator a b f (chain N t ω) :=
    hZ.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_congr fun ω ↦ eLpNorm_one_eq_lintegral_eNorm (hZω ω).aestronglyMeasurable,
    lintegral_lintegral_swap (hZ.comp measurable_swap).eNorm.aemeasurable]
  calc ∫⁻ t in Iic T, ∫⁻ ω, ‖generator a b f (chain N t ω)‖ₑ ∂P.prod (markLaw a b) ∂nnvolume
      ≤ ∫⁻ _ in Iic T, ENNReal.ofReal (2 * a * |f 1 - f 0|) ∂nnvolume := lintegral_mono hbound
    _ = ENNReal.ofReal (2 * a * |f 1 - f 0| * T) := by
      rw [setLIntegral_const, nnvolume_Iic, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]

/-! ### Existence -/

-- For all rates there is a Poisson clock of rate `a + b` with nondecreasing right-continuous paths,
-- so that the chain exists and has the martingale drifts above.
example (a b : ℝ≥0) (f : ℝ → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ)
      (hN : ∀ t, Measurable (N t)), IsProbabilityMeasure P ∧
        HasMartingaleDrift (Filtration.natural (chain N) (stronglyMeasurable_chain hN))
          (P.prod (markLaw a b)) (fun t ω ↦ f (chain N t ω))
          (fun t ω ↦ generator a b f (chain N t ω)) := by
  obtain ⟨Ω, _, P, N, _, hN, hpath⟩ := exists_isFilteredPoissonProcess (a + b)
  exact ⟨Ω, _, P, N, hN.measurable_eval_nat, hN.isProbabilityMeasure,
    hasMartingaleDrift_chain hN (fun ω ↦ (hpath ω).monotone)
      (fun ω ↦ (hpath ω).isRightContinuous) f⟩

end TauCeti.Examples.TwoStateChain
