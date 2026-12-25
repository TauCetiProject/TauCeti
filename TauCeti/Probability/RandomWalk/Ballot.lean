/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.Data.Nat.RevPrefix
import TauCeti.Probability.RandomWalk.Endpoints
import TauCeti.Probability.RandomWalk.HittingTime
import TauCeti.Probability.RandomWalk.MarkovProperty

/-!
# The ballot theorem and walks that avoid zero

Let `S n = partialSum ξ n` be the position of a simple random walk. The ballot theorem says that

  `n · P(S j > 0 for j = 1, ..., n, and S n = k) = k · P(S n = k)`

for all natural numbers `n` and `k`. For `1 ≤ k ≤ n` with `n + k` even, the walk conditioned to
end at `k` stays positive with probability `k / n`. The multiplied form also holds at `n = 0`,
where the divided form fails.

Splitting off the first step gives the version for walks that stay nonnegative,

  `(n + 1) · P(S j ≥ 0 for j ≤ n, and S n = k) = 2 · (k + 1) · P(S (n + 1) = k + 1)`.

Summed over the end points `k = 2 * n - 2 * j`, the ballot theorem gives
`2 · P(S j > 0 for j = 1, ..., 2 * n) = P(S (2 * n) = 0)` for `n ≥ 1`. A walk with steps `±1`
that avoids `0` keeps the sign of its first step, so with the negated walk this gives
`P(S j ≠ 0 for j = 1, ..., 2 * n) = P(S (2 * n) = 0)` for every `n`.

## Main statements

* `TauCeti.Probability.IsSimpleRandomWalk.natCast_mul_measure_forall_pos_and_partialSum_eq`:
  the ballot theorem.
* `TauCeti.Probability.IsSimpleRandomWalk.natCast_mul_measure_forall_nonneg_and_partialSum_eq`:
  the ballot theorem for walks that stay nonnegative.
* `IsSimpleRandomWalk.natCast_mul_measure_forall_lt_nonneg_and_add_partialSum_eq_neg_one`:
  the law of the first time at which the walk started at `k ≥ 0` is at `-1`.
* `TauCeti.Probability.IsSimpleRandomWalk.two_mul_measure_forall_pos_eq`,
  `TauCeti.Probability.IsSimpleRandomWalk.two_mul_measure_forall_neg_eq`: for `n ≥ 1`, the walk
  is positive at all times `1, ..., 2 * n` with half the probability that `S (2 * n) = 0`, and
  likewise negative at all of them.
* `TauCeti.Probability.IsSimpleRandomWalk.setOf_forall_ne_zero_ae_eq_union`,
  `TauCeti.Probability.IsSimpleRandomWalk.measure_inter_forall_ne_zero`: almost surely, a walk
  that avoids `0` at times `1, ..., m` stays positive or stays negative.
* `TauCeti.Probability.IsSimpleRandomWalk.measure_forall_ne_zero_eq`: the walk avoids `0` at
  times `1, ..., 2 * n` with the probability that `S (2 * n) = 0`.

## Implementation notes

The ballot theorem is the hitting-time theorem
`TauCeti.Probability.natCast_mul_measure_firstHit_eq` under time reversal. The steps
`-ξ (n - 1), ..., -ξ 0` again drive a simple random walk, and the walk with these steps started at
`k = S n` is at `S (n - s)` at time `s`. So the event that it stays positive before time `n`
and is at `0` at time `n` is the event that `S` is positive at times `1, ..., n` and ends at `k`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Theorem 4.9.2 and Lemma 4.9.3.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, Lemma 2.12, p. 12, for the
  first passage to `-1`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- **The ballot theorem** (Durrett, Theorem 4.9.2). For every time `n` and every `k : ℕ`, `n`
times the probability that the walk is positive at times `1, ..., n` and ends at `k` is `k` times
the probability that it ends at `k`. -/
theorem IsSimpleRandomWalk.natCast_mul_measure_forall_pos_and_partialSum_eq
    (h : IsSimpleRandomWalk P ξ) (n k : ℕ) :
    (n : ℝ≥0∞) * P {ω | (∀ j ∈ Icc 1 n, 0 < partialSum ξ j ω) ∧ partialSum ξ n ω = k} =
      k * P {ω | partialSum ξ n ω = k} := by
  -- An injective reindexing that reverses the times `0, ..., n - 1`.
  obtain ⟨f, hf, hfn⟩ : ∃ f : ℕ → ℕ, f.Injective ∧ ∀ i < n, f i = n - 1 - i :=
    ⟨n.revPrefix, Nat.revPrefix_injective n, fun _ ↦ Nat.revPrefix_of_lt⟩
  -- The reversed and negated steps drive a simple random walk.
  have hY := h.neg.precomp hf
  -- For `s ≤ n`, the reversed walk at time `s` is `S (n - s) - S n`.
  have hsum (s : ℕ) (hs : s ≤ n) (ω : Ω) :
      ∑ i ∈ range s, (-ξ) (f i) ω = partialSum ξ (n - s) ω - partialSum ξ n ω := by
    have hrev : ∑ i ∈ range s, (-ξ) (f i) ω = partialSum (fun i ↦ (-ξ) (n - 1 - i)) s ω := by
      rw [partialSum_apply]
      exact sum_congr rfl fun i hi ↦ by rw [hfn i (by rw [mem_range] at hi; omega)]
    rw [hrev, partialSum_reflect _ hs]
    simp only [partialSum_neg, Pi.neg_apply]
    ring
  have hend (ω : Ω) : (k : ℤ) + ∑ i ∈ range n, (-ξ) (f i) ω = 0 ↔ partialSum ξ n ω = k := by
    rw [hsum n le_rfl, Nat.sub_self, partialSum_zero, Pi.zero_apply]
    omega
  have hZ : {ω | partialSum ξ n ω = k} = {ω | (k : ℤ) + ∑ i ∈ range n, (-ξ) (f i) ω = 0} := by
    ext ω
    exact (hend ω).symm
  have hE : {ω | (∀ j ∈ Icc 1 n, 0 < partialSum ξ j ω) ∧ partialSum ξ n ω = k} =
      {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, (-ξ) (f i) ω) ∧
        (k : ℤ) + ∑ i ∈ range n, (-ξ) (f i) ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hend]
    refine and_congr_left fun hn ↦ ⟨fun hpos s hs ↦ ?_, fun hpos j hj ↦ ?_⟩
    · have := hpos (n - s) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsum s hs.le, hn]
      omega
    · obtain ⟨hj1, hjn⟩ := mem_Icc.1 hj
      have := hpos (n - j) (by omega)
      rw [hsum _ (by omega), Nat.sub_sub_self hjn, hn] at this
      omega
  rw [hE, hZ]
  exact natCast_mul_measure_firstHit_eq hY.indep
    (fun i ↦ (hY.hasLaw i).identDistrib (hY.hasLaw 0))
    (fun i ↦ (h.hasLaw (f i)).ae_eq_one_or_eq_neg_one_of_signLaw.mono fun ω hω ↦ by
      simp only [Pi.neg_apply]
      omega) k n

/-- **The ballot theorem for walks that stay nonnegative.** For natural numbers `n` and `k`,
`n + 1` times the probability that the walk is nonnegative up to time `n` and ends at `k` is
`2 * (k + 1)` times the probability that it is at `k + 1` at time `n + 1`. -/
theorem IsSimpleRandomWalk.natCast_mul_measure_forall_nonneg_and_partialSum_eq
    (h : IsSimpleRandomWalk P ξ) (n k : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | (∀ j ≤ n, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ n ω = k} =
      2 * (((k + 1 : ℕ) : ℝ≥0∞) * P {ω | partialSum ξ (n + 1) ω = (k + 1 : ℕ)}) := by
  -- A walk that stays positive after time `0` steps to `1`, and restarts from there.
  have hM := h.indep.measure_setOf_and_add_partialSum_shift_eq_mul
    (fun i ↦ (h.hasLaw i).identDistrib (h.hasLaw 0)) (a := 1) (m := n) 0 (u := 1)
    (p := fun s ↦ s 1 = 1) (r := fun s ↦ (∀ j ≤ n, 0 < s j) ∧ s n = (k + 1 : ℕ))
    (fun s t hst hs ↦ (hst 1 le_rfl).symm.trans hs) (fun _ hs ↦ hs)
    (fun s t hst hs ↦ ⟨fun j hj ↦ hst j hj ▸ hs.1 j hj, hst n le_rfl ▸ hs.2⟩)
  have hfirst : P {ω | (0 : ℤ) + partialSum ξ 1 ω = 1} = 2⁻¹ := by
    simpa using h.measure_partialSum_eq_sub_two_mul 1 0
  have hpos : P {ω | (∀ j ∈ Icc 1 (n + 1), 0 < partialSum ξ j ω) ∧
      partialSum ξ (n + 1) ω = (k + 1 : ℕ)} =
      2⁻¹ * P {ω | (∀ j ≤ n, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ n ω = k} := by
    rw [← hfirst]
    convert hM using 1
    · refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [(h.hasLaw 0).ae_eq_one_or_eq_neg_one_of_signLaw] with ω hω
      have h1 : partialSum ξ 1 ω = ξ 0 ω := by simp [partialSum_apply]
      simp only [zero_add, h1, add_comm 1]
      constructor
      · rintro ⟨hj, hn⟩
        have := hj 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
        exact ⟨by omega, fun j hjn ↦ hj _ (mem_Icc.2 ⟨by omega, by omega⟩), hn⟩
      · rintro ⟨-, hj, hn⟩
        refine ⟨fun j hjn ↦ ?_, hn⟩
        obtain ⟨hj1, hjn⟩ := mem_Icc.1 hjn
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        exact hj i (by omega)
    · congr 2
      ext ω
      simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
      exact and_congr (forall₂_congr fun j _ ↦ by omega) (by omega)
  have hballot := h.natCast_mul_measure_forall_pos_and_partialSum_eq (n + 1) (k + 1)
  rw [hpos, mul_left_comm] at hballot
  rw [← hballot, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **The first passage to `-1`.** For natural numbers `n` and `k`, `n` times the probability that
the walk started at `k` is nonnegative before time `n` and at `-1` at time `n` is `k + 1` times the
probability that the walk started at `0` is at `k + 1` at time `n`. -/
theorem IsSimpleRandomWalk.natCast_mul_measure_forall_lt_nonneg_and_add_partialSum_eq_neg_one
    (h : IsSimpleRandomWalk P ξ) (n k : ℕ) :
    (n : ℝ≥0∞) * P {ω | (∀ j < n, 0 ≤ (k : ℤ) + partialSum ξ j ω) ∧
        (k : ℤ) + partialSum ξ n ω = -1} =
      ((k + 1 : ℕ) : ℝ≥0∞) * P {ω | partialSum ξ n ω = (k + 1 : ℕ)} := by
  have hhit := natCast_mul_measure_firstHit_eq h.indep
    (fun i ↦ (h.hasLaw i).identDistrib (h.hasLaw 0))
    (fun i ↦ (h.hasLaw i).ae_eq_one_or_eq_neg_one_of_signLaw.mono fun ω hω ↦ by omega) (k + 1) n
  -- By symmetry, the walk is at `-(k + 1)` as often as at `k + 1`.
  have hsymm : P {ω | partialSum ξ n ω = (k + 1 : ℕ)} =
      P {ω | ((k + 1 : ℕ) : ℤ) + ∑ i ∈ range n, ξ i ω = 0} := by
    rw [← h.measure_partialSum_eq_neg]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, partialSum_apply]
    omega
  rw [hsymm, ← hhit]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, partialSum_apply, Nat.cast_add, Nat.cast_one]
  exact and_congr (forall₂_congr fun j _ ↦ by omega) (by omega)

/-- `m` times the probability that the walk is positive at times `1, ..., m` and ends at
`m - 2 * j` is `(m - 2 * j) * C(m, j) / 2 ^ m`, with truncated subtraction in `ℕ`: for `m < 2 * j`
both sides are `0`. -/
theorem IsSimpleRandomWalk.natCast_mul_measure_forall_pos_and_partialSum_eq_sub_two_mul
    (h : IsSimpleRandomWalk P ξ) (m j : ℕ) :
    (m : ℝ≥0∞) * P {ω | (∀ i ∈ Icc 1 m, 0 < partialSum ξ i ω) ∧
      partialSum ξ m ω = ((m - 2 * j : ℕ) : ℤ)} =
      (((m - 2 * j) * m.choose j : ℕ) : ℝ≥0∞) / 2 ^ m := by
  rw [h.natCast_mul_measure_forall_pos_and_partialSum_eq]
  rcases le_or_gt (2 * j) m with hj | hj
  · have hcast : ((m - 2 * j : ℕ) : ℤ) = (m : ℤ) - 2 * j := by omega
    rw [hcast, h.measure_partialSum_eq_sub_two_mul, Nat.cast_mul, mul_div_assoc]
  · simp [Nat.sub_eq_zero_of_le hj.le]

/-! ### Walks that avoid zero -/

/-- The event that the walk is positive at times `1, ..., m` is null measurable. -/
theorem IsSimpleRandomWalk.nullMeasurableSet_forall_pos (h : IsSimpleRandomWalk P ξ) (m : ℕ) :
    NullMeasurableSet {ω | ∀ j ∈ Icc 1 m, 0 < partialSum ξ j ω} P := by
  have hset : {ω | ∀ j ∈ Icc 1 m, 0 < partialSum ξ j ω} =
      ⋂ (j : ℕ) (_ : j ∈ Icc 1 m), {ω | 0 < partialSum ξ j ω} := by
    ext ω
    simp
  rw [hset]
  exact .biInter (Set.to_countable _) fun j _ ↦
    (h.aemeasurable_partialSum j).nullMeasurable (MeasurableSet.of_discrete (s := Set.Ioi 0))

/-- For `n ≥ 1`, twice the probability that the walk is positive at times `1, ..., 2 * n` is the
probability that it is at `0` at time `2 * n` (Durrett, proof of Lemma 4.9.3). -/
theorem IsSimpleRandomWalk.two_mul_measure_forall_pos_eq (h : IsSimpleRandomWalk P ξ) {n : ℕ}
    (hn : n ≠ 0) :
    2 * P {ω | ∀ j ∈ Icc 1 (2 * n), 0 < partialSum ξ j ω} =
      P {ω | partialSum ξ (2 * n) ω = 0} := by
  have hS := h.aemeasurable_partialSum
  -- `E j`: the walk is positive at times `1, ..., 2 * n` and ends at `2 * n - 2 * j`.
  set E : ℕ → Set Ω := fun j ↦ {ω | (∀ i ∈ Icc 1 (2 * n), 0 < partialSum ξ i ω) ∧
    partialSum ξ (2 * n) ω = ((2 * n - 2 * j : ℕ) : ℤ)} with hE
  have hA := h.nullMeasurableSet_forall_pos (2 * n)
  have hm : ∀ j ∈ range n, NullMeasurableSet (E j) P := fun j _ ↦ by
    simp only [hE]
    rw [Set.ofPred_and]
    exact hA.inter ((hS _).nullMeasurableSet_preimage (measurableSet_singleton _))
  have hd : Set.Pairwise ↑(range n) (Function.onFun (AEDisjoint P) E) := fun j hj j' hj' hjj' ↦ by
    simp only [coe_range, Set.mem_Iio] at hj hj'
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun ω h1 h2 ↦ hjj' ?_)
    simp only [hE, Set.mem_ofPred_eq] at h1 h2
    omega
  -- A positive path ends at a positive point `2 * n - 2 * j`, so almost surely `j < n`.
  have hsplit : P {ω | ∀ i ∈ Icc 1 (2 * n), 0 < partialSum ξ i ω} = ∑ j ∈ range n, P (E j) := by
    rw [← measure_biUnion_finset₀ hd hm]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [h.ae_exists_partialSum_eq_sub_two_mul (2 * n)] with ω hω
    obtain ⟨k, -, hω⟩ := hω
    simp only [hE, Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop]
    refine ⟨fun hpos ↦ ?_, fun ⟨_, _, hpos, _⟩ ↦ hpos⟩
    have hend := hpos (2 * n) (mem_Icc.2 ⟨by omega, le_rfl⟩)
    exact ⟨k, by omega, hpos, by omega⟩
  have hzero : P {ω | partialSum ξ (2 * n) ω = 0} =
      ((2 * n).choose n : ℝ≥0∞) * (2 ^ (2 * n))⁻¹ := by
    have h0 : ((2 * n : ℕ) : ℤ) - 2 * (n : ℤ) = 0 := by omega
    rw [← h0, h.measure_partialSum_eq_sub_two_mul, div_eq_mul_inv]
  -- The weighted binomial sum telescopes to `n * C(2 * n, n)`.
  have hmain : (n : ℝ≥0∞) * (2 * P {ω | ∀ i ∈ Icc 1 (2 * n), 0 < partialSum ξ i ω}) =
      n * P {ω | partialSum ξ (2 * n) ω = 0} := by
    calc (n : ℝ≥0∞) * (2 * P {ω | ∀ i ∈ Icc 1 (2 * n), 0 < partialSum ξ i ω})
        = ∑ j ∈ range n, ((2 * n : ℕ) : ℝ≥0∞) * P (E j) := by
          rw [hsplit, ← mul_sum, ← mul_assoc]
          push_cast
          ring
      _ = ∑ j ∈ range n, (((2 * n - 2 * j) * (2 * n).choose j : ℕ) : ℝ≥0∞) *
          (2 ^ (2 * n))⁻¹ := sum_congr rfl fun j _ ↦ by
          -- By the ballot theorem and the binomial law of the end point.
          simp only [hE]
          rw [h.natCast_mul_measure_forall_pos_and_partialSum_eq_sub_two_mul, div_eq_mul_inv]
      _ = ((n * (2 * n).choose n : ℕ) : ℝ≥0∞) * (2 ^ (2 * n))⁻¹ := by
          rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_sub_two_mul_mul_choose (by omega)]
      _ = n * P {ω | partialSum ξ (2 * n) ω = 0} := by
          rw [hzero, Nat.cast_mul, mul_assoc]
  exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n)).1 hmain

/-- For `n ≥ 1`, twice the probability that the walk is negative at times `1, ..., 2 * n` is the
probability that it is at `0` at time `2 * n`. -/
theorem IsSimpleRandomWalk.two_mul_measure_forall_neg_eq (h : IsSimpleRandomWalk P ξ) {n : ℕ}
    (hn : n ≠ 0) :
    2 * P {ω | ∀ j ∈ Icc 1 (2 * n), partialSum ξ j ω < 0} =
      P {ω | partialSum ξ (2 * n) ω = 0} := by
  -- The negated walk is positive exactly when the walk is negative.
  simpa only [partialSum_neg, Pi.neg_apply, neg_pos, neg_eq_zero] using
    h.neg.two_mul_measure_forall_pos_eq hn

/-- Almost surely, a walk that avoids `0` at times `1, ..., m` is positive at all of these times
or negative at all of them: its steps are `1` or `-1`, so it keeps the sign of its first step. -/
theorem IsSimpleRandomWalk.setOf_forall_ne_zero_ae_eq_union (h : IsSimpleRandomWalk P ξ)
    (m : ℕ) :
    {ω | ∀ j ∈ Icc 1 m, partialSum ξ j ω ≠ 0} =ᵐ[P]
      {ω | ∀ j ∈ Icc 1 m, 0 < partialSum ξ j ω} ∪
        {ω | ∀ j ∈ Icc 1 m, partialSum ξ j ω < 0} := by
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (h.hasLaw i).ae_eq_one_or_eq_neg_one_of_signLaw]
    with ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · rcases hω 0 with h0 | h0
    · refine Or.inl (forall_partialSum_pos_of_forall_ne_zero (fun i _ ↦ ?_) (by omega) hne)
      rcases hω i with hi | hi <;> omega
    · have hnpos := forall_partialSum_pos_of_forall_ne_zero (ξ := -ξ) (ω := ω) (m := m)
        (fun i _ ↦ by rcases hω i with hi | hi <;> simp [hi])
        (by simp [h0]) (fun j hj ↦ by simpa [partialSum_neg] using hne j hj)
      refine Or.inr fun j hj ↦ ?_
      simpa [partialSum_neg] using hnpos j hj
  · rintro (hp | hn) j hj
    · exact (hp j hj).ne'
    · exact (hn j hj).ne

/-- For `m ≥ 1`, an event `F` together with the event that the walk avoids `0` at times
`1, ..., m` splits into `F` with a walk positive at these times and `F` with a walk negative at
these times. -/
theorem IsSimpleRandomWalk.measure_inter_forall_ne_zero (h : IsSimpleRandomWalk P ξ) (F : Set Ω)
    {m : ℕ} (hm : m ≠ 0) :
    P (F ∩ {ω | ∀ j ∈ Icc 1 m, partialSum ξ j ω ≠ 0}) =
      P (F ∩ {ω | ∀ j ∈ Icc 1 m, 0 < partialSum ξ j ω}) +
        P (F ∩ {ω | ∀ j ∈ Icc 1 m, partialSum ξ j ω < 0}) := by
  have hlast : m ∈ Icc 1 m := mem_Icc.2 ⟨by omega, le_rfl⟩
  rw [measure_congr ((by rfl : F =ᵐ[P] F).inter (h.setOf_forall_ne_zero_ae_eq_union m)),
    ← measure_inter_add_sdiff₀ _ (h.nullMeasurableSet_forall_pos m)]
  congr 2 <;> ext ω <;>
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
  · exact ⟨fun ⟨⟨hF, _⟩, hp⟩ ↦ ⟨hF, hp⟩, fun ⟨hF, hp⟩ ↦ ⟨⟨hF, Or.inl hp⟩, hp⟩⟩
  · exact ⟨fun ⟨⟨hF, hω⟩, hnp⟩ ↦ ⟨hF, hω.resolve_left hnp⟩,
      fun ⟨hF, hn⟩ ↦ ⟨⟨hF, Or.inr hn⟩, fun hp ↦ lt_asymm (hp m hlast) (hn m hlast)⟩⟩

/-- **Avoiding zero** (Durrett, Lemma 4.9.3). The walk avoids `0` at times `1, ..., 2 * n` with
the probability that it is at `0` at time `2 * n`. -/
theorem IsSimpleRandomWalk.measure_forall_ne_zero_eq (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | ∀ j ∈ Icc 1 (2 * n), partialSum ξ j ω ≠ 0} = P {ω | partialSum ξ (2 * n) ω = 0} := by
  rcases eq_or_ne n 0 with rfl | hn
  · congr 1
    ext ω
    simp
  have hpos := h.two_mul_measure_forall_pos_eq hn
  have hneg := h.two_mul_measure_forall_neg_eq hn
  -- A walk that avoids `0` stays positive or stays negative.
  have hsplit := h.measure_inter_forall_ne_zero Set.univ (m := 2 * n) (by omega)
  simp only [Set.univ_inter] at hsplit
  have htwo : 2 * P {ω | ∀ j ∈ Icc 1 (2 * n), partialSum ξ j ω ≠ 0} =
      2 * P {ω | partialSum ξ (2 * n) ω = 0} := by
    rw [hsplit, mul_add, hpos, hneg]
    exact (two_mul _).symm
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 htwo

end TauCeti.Probability
