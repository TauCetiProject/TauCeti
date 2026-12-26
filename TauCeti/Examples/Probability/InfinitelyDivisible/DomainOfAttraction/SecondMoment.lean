/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.CentralLimitTheorem.SlowVariation
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.SecondMoment
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Norming constants and the second moment: examples

* Let `X i` be independent with the symmetric law `P(|X i| > x) = x⁻²` for `x ≥ 1`, whose variance
  is infinite. The norming constants `a n = n ^ (1 / 2) L(n)` with `L(x) = max 1 √(log x)` give the
  limit `N(0, 1)`. The slowly varying factor `L` tends to infinity, and `L(1) = 1`.
* For the same summands, no centering makes `(S n - b n) / √n` converge in distribution, and every
  sequence of norming constants for the limit `N(0, 1)` is asymptotic to `√(n log n)`.
* For summands with a finite variance `σ²`, every sequence of norming constants `a n` for the limit
  `N(0, 1)` satisfies `a n / √n → σ`.
* The characterization of the finite second moment by `a n = O(√n)` fails when the limit is a point
  mass.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory TauCeti
open TauCeti.Examples.SlowVariationCLT
open scoped Topology

namespace TauCeti.Examples.NormingSecondMoment

/-- The symmetric Pareto law of shape `2` has an infinite second moment. -/
theorem not_memLp_two_id_symmetricPareto : ¬ MemLp id 2 symmetricPareto := by
  intro h
  have h2 := h.integrable_sq
  rw [symmetricPareto_def, integrable_add_measure,
    integrable_smul_measure (by simp) (by simp)] at h2
  exact Probability.not_integrable_sq_paretoMeasure one_pos two_pos le_rfl h2.1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- For the symmetric Pareto law, `S n / (n ^ (1 / 2) L(n))` converges in distribution to `N(0, 1)`,
where `L(x) = max 1 √(log x)` is slowly varying and tends to infinity, and `L(1) = 1`. -/
example (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) symmetricPareto P) {L : ℝ → ℝ}
    (hL : ∀ x, L x = max 1 √(Real.log x)) :
    IsRegularlyVarying 0 L ∧ Tendsto L atTop atTop ∧ L 1 = 1 ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) /
        ((n : ℝ) ^ (2 : ℝ)⁻¹ * L n)) atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  have hlog : ∀ᶠ x in atTop, √(Real.log x) = L x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx
    rw [hL, max_eq_right (Real.one_le_sqrt.2 hx)]
  refine ⟨?_, (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).congr' hlog, by simp [hL], ?_⟩
  · have h := isRegularlyVarying_log.rpow 2⁻¹
    rw [zero_mul] at h
    exact h.congr (hlog.mono fun x hx ↦ by rw [← hx, Real.sqrt_eq_rpow, one_div])
  · have hX (i : ℕ) : AEMeasurable (X i) P := (hlaw i).aemeasurable
    refine (tendstoInDistribution_symmetricPareto hindep hlaw).congr' (fun n ↦ by fun_prop) ?_ .rfl
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog] with n hn
    rw [← hn, Real.sqrt_mul n.cast_nonneg, Real.sqrt_eq_rpow (n : ℝ), one_div]

/-- **The pure power `√n` is not a sequence of norming constants** for the symmetric Pareto law:
whatever the centering constants `b n`, `(S n - b n) / √n` does not converge in distribution. -/
example (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) symmetricPareto P) (b : ℕ → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / √n) atTop id
      (fun _ ↦ P) ν := by
  intro h
  have hX : ¬ MemLp (X 0) 2 P := by
    rw [← Function.id_comp (X 0), ← memLp_map_measure_iff aestronglyMeasurable_id
      (hlaw 0).aemeasurable, (hlaw 0).map_eq]
    exact not_memLp_two_id_symmetricPareto
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ by positivity
  refine not_tendsto_nhds_of_tendsto_atTop (hindep.tendsto_norming_div_sqrt_atTop
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hX hpos h) 1 ?_
  exact tendsto_const_nhds.congr' (hpos.mono fun n hn ↦ (div_self hn.ne').symm)

/-- Every sequence of norming constants for the symmetric Pareto law and the limit `N(0, 1)` is
asymptotic to `√(n log n)`, whatever the centering. -/
example (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) symmetricPareto P) {a b : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) (gaussianReal 0 1)) :
    a ~[atTop] fun n ↦ √(n * Real.log n) := by
  have h' : TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) /
      √(n * Real.log n)) atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
    simpa only [sub_zero] using tendstoInDistribution_symmetricPareto hindep hlaw
  refine isEquivalent_of_tendsto_one (hconv.tendsto_div_and_tendsto_sub_div h' ha ?_ ?_).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := Real.log_pos (Nat.one_lt_cast.2 hn)
    positivity
  · simpa using (isStableLawWithIndex_two_gaussianReal 0 one_ne_zero).not_isDegenerate

/-- For summands with a finite variance `σ²`, which cannot be `0` here, every sequence of norming
constants `a n` for the limit `N(0, 1)` satisfies `a n / √n → σ`. -/
example (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX : MemLp (X 0) 2 P) {a b : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) (gaussianReal 0 1)) :
    Tendsto (fun n : ℕ ↦ a n / √n) atTop (𝓝 √Var[X 0; P]) := by
  simpa [variance_id_gaussianReal] using hindep.tendsto_norming_div_sqrt hident hX ha
    (isStableLawWithIndex_two_gaussianReal 0 one_ne_zero).not_isDegenerate hconv

/-- The limit must not be a point mass in
`ProbabilityTheory.iIndepFun.memLp_two_iff_isBigO_norming`: for summands equal to `0` and `a n = n`,
the normalized sums converge to `0`, the second moment is finite, but `n` is not `O(√n)`. -/
example : TendstoInDistribution (fun (n : ℕ) (_ : Ω) ↦ (∑ _i ∈ Finset.range n, (0 : ℝ) - 0) / n)
      atTop id (fun _ ↦ P) (Measure.dirac 0) ∧ MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 P ∧
    ¬ (fun n : ℕ ↦ (n : ℝ)) =O[atTop] fun n : ℕ ↦ √n := by
  refine ⟨?_, MemLp.zero, fun h ↦ ?_⟩
  · simpa using (TendstoInDistribution.const_const (c := (0 : ℝ))).congr (T := id)
      (fun _ ↦ .rfl) (by simp [Filter.EventuallyEq, ae_dirac_eq])
  · refine not_isBoundedUnder_of_tendsto_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) ?_
    simpa [Function.comp_def, abs_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt] using
      div_isBoundedUnder_of_isBigO h

end TauCeti.Examples.NormingSecondMoment
