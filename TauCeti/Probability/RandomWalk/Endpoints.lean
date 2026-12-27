/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Analysis.Normed.Module.RademacherSum.SimpleRandomWalk
import TauCeti.Algebra.BigOperators.Ring.Int
public import TauCeti.Analysis.Real.Pi.Wallis
import Mathlib.Probability.HasLawExists
import TauCeti.Data.Set.Pi
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# Endpoint probabilities of a simple random walk

The position of the walk driven by `ξ` is `partialSum ξ n`, the sum of its first `n` steps.
Finite path events have probability equal to their number of sign vectors divided by `2 ^ n`.
In particular, the endpoint `n - 2 * k` has probability `n.choose k / 2 ^ n`, and the return
probability at time `2 * n` is `n.centralBinom / 4 ^ n`.
For independent real signs, the same return probability satisfies
`√(2n) · P(S₂ₙ = 0) / 2 → 1 / √(2π)`.
Almost surely the position at time `n` is `n - 2 * j` for some `j ≤ n`. A path event determined
by finitely many steps has the same probability for every simple random walk.
The number of up-steps among the first `m` has the binomial law `Bin(m, 1/2)`: the position at
time `m` is `2 * k - m` with the probability that a binomial variable of parameters `m` and `1 / 2`
is `k` (`IsSimpleRandomWalk.measureReal_partialSum_eq_binomial` for a natural number `k`,
`IsSimpleRandomWalk.measure_partialSum_eq_two_mul_sub` for an integer `k`).

The counting input is `TauCeti.card_filter_sum_units_eq_card_sub_two_mul_eq_choose`.
The probabilistic formulas are those of R. Durrett, *Probability: Theory and Examples*,
fifth edition, §4.9, equation (4.9.1).
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal BigOperators

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- Each position of a simple random walk is almost everywhere measurable. -/
theorem IsSimpleRandomWalk.aemeasurable_partialSum (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    AEMeasurable (partialSum ξ n) P :=
  (aestronglyMeasurable_partialSum fun i _ ↦
    (h.hasLaw i).aemeasurable.aestronglyMeasurable).aemeasurable

/-- Almost surely, the position at time `n` is `n - 2 * j` for some number `j ≤ n` of
down-steps. -/
theorem IsSimpleRandomWalk.ae_exists_partialSum_eq_sub_two_mul (h : IsSimpleRandomWalk P ξ)
    (n : ℕ) : ∀ᵐ ω ∂P, ∃ j ≤ n, partialSum ξ n ω = n - 2 * j := by
  filter_upwards [ae_all_iff.2 fun i ↦ (h.hasLaw i).ae_eq_one_or_eq_neg_one_of_signLaw]
    with ω hω
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨j, hj, hS⟩ := ih
    rw [partialSum_succ, hS]
    rcases hω n with h1 | h1
    · exact ⟨j, by omega, by rw [h1]; push_cast; ring⟩
    · exact ⟨j + 1, by omega, by rw [h1]; push_cast; ring⟩

/-- Every finite path event has the uniform sign-counting probability. The predicate may depend
on the whole vector of the first `n` steps, rather than just their sum. -/
theorem IsSimpleRandomWalk.measure_steps_mem_eq_card (h : IsSimpleRandomWalk P ξ) (n : ℕ)
    (s : Set (Fin n → ℤ))
    [DecidablePred fun ε : Fin n → ℤˣ ↦ (fun i ↦ (ε i : ℤ)) ∈ s] :
    P {ω | (fun i : Fin n ↦ ξ i ω) ∈ s} =
      (Finset.univ.filter fun ε : Fin n → ℤˣ ↦ (fun i ↦ (ε i : ℤ)) ∈ s).card /
        (2 : ℝ≥0∞) ^ n := by
  classical
  rw [(h.hasLaw_steps_fin n).measure_eq (MeasurableSet.of_discrete),
    ← uniformOfFinset_univ_map_pi_val_eq_pi_signLaw,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete),
    Measure.uniformOfFinset_apply]
  simp

/-- A path event determined by the first `n` steps has the same probability for every simple
random walk, on whatever probability space it is defined. -/
theorem IsSimpleRandomWalk.measure_setOf_eq_of_isSimpleRandomWalk
    (h : IsSimpleRandomWalk P ξ) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ' : ℕ → Ω' → ℤ} (h' : IsSimpleRandomWalk P' ξ') {n : ℕ} {p : (ℕ → ℤ) → Prop}
    (hp : ∀ x y, (∀ i < n, x i = y i) → p x → p y) :
    P {ω | p (ξ · ω)} = P' {ω | p (ξ' · ω)} := by
  -- Both events are the preimage of the same set `s` of sign vectors under the first `n` steps.
  set s : Set (Fin n → ℤ) := {v | ∃ x : ℕ → ℤ, (∀ i : Fin n, x i = v i) ∧ p x}
  have hs (x : ℕ → ℤ) : p x ↔ (fun i : Fin n ↦ x i) ∈ s :=
    Set.ext_iff.1 (Set.setOf_eq_preimage_restrict hp) x
  simp only [hs]
  exact ((h.hasLaw_steps_fin n).measure_eq MeasurableSet.of_discrete).trans
    ((h'.hasLaw_steps_fin n).measure_eq MeasurableSet.of_discrete).symm

/-- The probability of an endpoint is the proportion of sign vectors with that sum. -/
theorem IsSimpleRandomWalk.measure_partialSum_eq_card
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) (x : ℤ) :
    P {ω | partialSum ξ n ω = x} =
      (Finset.univ.filter fun ε : Fin n → ℤˣ ↦ ∑ i, (ε i : ℤ) = x).card /
        (2 : ℝ≥0∞) ^ n := by
  have hprob := h.measure_steps_mem_eq_card n {s | ∑ i, s i = x}
  convert hprob using 1
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, partialSum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) n]

/-- The probability of the endpoint with `k` down-steps. This holds also for `k > n`,
when the binomial coefficient and the event both vanish. -/
theorem IsSimpleRandomWalk.measure_partialSum_eq_sub_two_mul
    (h : IsSimpleRandomWalk P ξ) (n k : ℕ) :
    P {ω | partialSum ξ n ω = (n : ℤ) - 2 * k} =
      (n.choose k : ℝ≥0∞) / 2 ^ n := by
  classical
  have hc := TauCeti.card_filter_sum_units_eq_card_sub_two_mul_eq_choose (ι := Fin n) k
  simp only [Fintype.card_fin] at hc
  rw [h.measure_partialSum_eq_card, hc]

/-- The binomial law of a simple random walk, including the zero mass of endpoints outside
`[-n, n]` or of the wrong parity. The binomial index is the number of up-steps. -/
theorem IsSimpleRandomWalk.measure_partialSum_eq
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) (x : ℤ) :
    P {ω | partialSum ξ n ω = x} =
      if |x| ≤ n ∧ Even ((n : ℤ) + x) then
        (n.choose (((n : ℤ) + x) / 2).toNat : ℝ≥0∞) / 2 ^ n else 0 := by
  classical
  by_cases hx : |x| ≤ n ∧ Even ((n : ℤ) + x)
  · rw [ite_eq_left hx]
    have hb := abs_le.mp hx.1
    have he := Int.even_iff.mp hx.2
    have hk : (((n : ℤ) + x) / 2).toNat ≤ n := by omega
    have hx' : x = (n : ℤ) - 2 * (n - (((n : ℤ) + x) / 2).toNat : ℕ) := by omega
    have hprob := h.measure_partialSum_eq_sub_two_mul n
      (n - (((n : ℤ) + x) / 2).toNat)
    rw [← hx', Nat.choose_symm hk] at hprob
    exact hprob
  · rw [ite_eq_right hx]
    rw [h.measure_partialSum_eq_card]
    have hempty : (Finset.univ.filter fun ε : Fin n → ℤˣ ↦ ∑ i, (ε i : ℤ) = x) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro ε _ hε
      apply hx
      rw [Finset.sum_units_eq_card_sub_two_mul_card_filter, Finset.card_univ,
        Fintype.card_fin] at hε
      have hc : (Finset.univ.filter fun i : Fin n ↦ ε i = -1).card ≤ n := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ ε i = -1)
      exact ⟨abs_le.mpr (by constructor <;> omega), Int.even_iff.mpr (by omega)⟩
    simp only [hempty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- The endpoint of a simple random walk has a symmetric law. -/
theorem IsSimpleRandomWalk.measure_partialSum_eq_neg (h : IsSimpleRandomWalk P ξ) (n : ℕ)
    (x : ℤ) : P {ω | partialSum ξ n ω = -x} = P {ω | partialSum ξ n ω = x} := by
  rw [h.measure_partialSum_eq n x, ← h.neg.measure_partialSum_eq]
  simp only [partialSum_neg, Pi.neg_apply, neg_eq_iff_eq_neg]

/-- The walk is at `2 * k - m` at time `m` when it has made `k` up-steps, and the number of up-steps
is binomial of parameters `m` and `1 / 2`. For `k > m` both sides are `0`. -/
theorem IsSimpleRandomWalk.measureReal_partialSum_eq_binomial (h : IsSimpleRandomWalk P ξ)
    (m k : ℕ) :
    P.real {ω | partialSum ξ m ω = 2 * (k : ℤ) - m} = Bin(m, unitInterval.half).real {k} := by
  rw [show 2 * (k : ℤ) - m = -(m - 2 * k) by ring, measureReal_def, h.measure_partialSum_eq_neg,
    h.measure_partialSum_eq_sub_two_mul, binomial_real_singleton, unitInterval.coe_half]
  rcases le_or_gt k m with hk | hk
  · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
    simp [div_eq_mul_inv]
  · simp [Nat.choose_eq_zero_of_lt hk]

/-- The position at time `n` is `2 j - n` with probability `P(Bin(n, 1/2) = j)`: the number of
up-steps among the first `n` steps has the binomial law. This holds for every integer `j`, both
sides vanishing when `j < 0` or `j > n`. -/
theorem IsSimpleRandomWalk.measure_partialSum_eq_two_mul_sub
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) (j : ℤ) :
    P {ω | partialSum ξ n ω = 2 * j - n} = Bin(ℤ, n, half) {j} := by
  rcases lt_or_ge j 0 with hj | hj
  · -- A negative number of up-steps: both sides vanish.
    have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {j} = ∅ := by
      ext m
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre, measure_empty,
      h.measure_partialSum_eq, ite_eq_right]
    rintro ⟨habs, -⟩
    have := neg_le_abs (2 * j - n)
    omega
  · lift j to ℕ using hj
    have := h.indep.isProbabilityMeasure
    rw [← measureReal_eq_measureReal_iff, h.measureReal_partialSum_eq_binomial,
      map_cast_binomial_real_singleton, binomial_real_singleton]

/-- The real-valued form of `IsSimpleRandomWalk.measure_partialSum_eq_two_mul_sub`: the position
at time `n` is `2 j - n` with probability `P(Bin(n, 1/2) = j)`, for every integer `j`. -/
theorem IsSimpleRandomWalk.measureReal_partialSum_eq_two_mul_sub
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) (j : ℤ) :
    P.real {ω | partialSum ξ n ω = 2 * j - n} = Bin(ℤ, n, half).real {j} :=
  congrArg ENNReal.toReal (h.measure_partialSum_eq_two_mul_sub n j)

/-- At even times, the return probability is the central binomial coefficient divided by `4^n`. -/
theorem IsSimpleRandomWalk.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | partialSum ξ (2 * n) ω = 0} = (n.centralBinom : ℝ≥0∞) / 4 ^ n := by
  have hret := h.measure_partialSum_eq_sub_two_mul (2 * n) n
  norm_num [Nat.centralBinom_eq_two_mul_choose, pow_mul] at hret ⊢
  exact hret

/-- At odd times, a simple random walk cannot return to the origin. -/
@[simp] theorem IsSimpleRandomWalk.measure_partialSum_two_mul_add_one_eq_zero
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | partialSum ξ (2 * n + 1) ω = 0} = 0 := by
  rw [h.measure_partialSum_eq]
  simp

open Filter Finset
open scoped Real Topology

/-- The sum of `2k` independent real random signs vanishes with probability `C(2k, k) / 4 ^ k`. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_rademacher_sum_eq_zero_eq_centralBinom_div
    {k : ℕ} {X : Fin (2 * k) → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) rademacherMeasure P) :
    P.real {ω | ∑ i, X i ω = 0} = k.centralBinom / 4 ^ k := by
  -- Transfer the finite joint law to the first steps of an auxiliary walk.
  obtain ⟨Ω', _, Q, Y, _, hY, hi, _⟩ := exists_iid ℕ rademacherMeasure
  have hfin : iIndepFun (fun i : Fin (2 * k) ↦ Y i) Q := hi.precomp Fin.val_injective
  have hs : MeasurableSet {z : Fin (2 * k) → ℝ | ∑ i, z i = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  refine ((hindep.hasLaw_pi hX).measureReal_eq hs).trans ?_
  refine ((hfin.hasLaw_pi (fun i : Fin (2 * k) ↦ hY i)).measureReal_eq hs).symm.trans ?_
  have hae : ∀ᵐ ω ∂Q, ∀ i, (⌊Y i ω⌋ : ℝ) = Y i ω := ae_all_iff.2 fun i ↦
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hY i).map_eq).mono fun ω h ↦ by
      rcases h with h | h <;> norm_num [h]
  have hset : {ω | ∑ i : Fin (2 * k), Y i ω = 0} =ᵐ[Q]
      {ω | partialSum (fun i ω ↦ ⌊Y i ω⌋) (2 * k) ω = 0} := by
    refine eventuallyEqSet_iff.2 (hae.mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, partialSum_apply, ← Int.cast_eq_zero (α := ℝ), Int.cast_sum, hω,
      Fin.sum_univ_eq_sum_range (fun i ↦ Y i ω)]
  rw [measureReal_congr hset, measureReal_def,
    (hi.isSimpleRandomWalk_floor hY).measure_partialSum_two_mul_eq_zero_eq_centralBinom_div]
  simp

/-- The return probability has order `k^(-1/2)`: `√(2k) · P(S₂ₖ = 0) / 2 → 1 / √(2π)` for the sums
`S₂ₖ` of `2k` independent real random signs. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_sqrt_mul_measureReal_rademacher_sum_eq_zero
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) rademacherMeasure P) :
    Tendsto (fun k : ℕ ↦ √(2 * k) * (P.real {ω | ∑ i ∈ range (2 * k), X i ω = 0} / 2)) atTop
      (𝓝 (√(2 * π))⁻¹) := by
  have hk (k : ℕ) : √(2 * k) * (P.real {ω | ∑ i ∈ range (2 * k), X i ω = 0} / 2) =
      (√(2 * π))⁻¹ * (k.centralBinom * √(π * k) / 4 ^ k) := by
    have h : √(2 * k) * √(2 * π) = 2 * √(k * π) := by
      rw [← Real.sqrt_mul (by positivity), show (2 * k * (2 * π) : ℝ) = 2 ^ 2 * (k * π) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have hi : iIndepFun (fun i : Fin (2 * k) ↦ X i) P := hindep.precomp Fin.val_injective
    have hret := hi.measureReal_rademacher_sum_eq_zero_eq_centralBinom_div (fun i ↦ hX i)
    have hsum (ω : Ω) := Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) (2 * k)
    simp only [hsum] at hret
    rw [hret, mul_comm π]
    field_simp
    linear_combination (k.centralBinom : ℝ) * h
  simpa only [hk, mul_one] using
    Nat.tendsto_centralBinom_mul_sqrt_pi_mul_div_four_pow.const_mul (√(2 * π))⁻¹

end TauCeti.Probability
