/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.RandomWalk.HittingTime

/-!
# The ballot theorem for the simple random walk

Let `S n = partialSum ξ n` be the position of a simple random walk. The ballot theorem says that

  `n · P(S j > 0 for j = 1, ..., n, and S n = k) = k · P(S n = k)`

for all natural numbers `n` and `k`. For `1 ≤ k ≤ n` with `n + k` even, the walk conditioned to
end at `k` stays positive with probability `k / n`. The multiplied form also holds at `n = 0`,
where the divided form fails.

## Main statements

* `TauCeti.Probability.IsSimpleRandomWalk.natCast_mul_measure_forall_pos_and_partialSum_eq`:
  the ballot theorem.

## Implementation notes

The ballot theorem is the hitting-time theorem
`TauCeti.Probability.natCast_mul_measure_firstHit_eq` under time reversal. The steps
`-ξ (n - 1), ..., -ξ 0` again drive a simple random walk, and the walk with these steps started at
`k = S n` is at `S (n - s)` at time `s`. So the event that it stays positive before time `n`
and is at `0` at time `n` is the event that `S` is positive at times `1, ..., n` and ends at `k`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Theorem 4.9.2.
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
    ⟨fun i ↦ if i < n then n - 1 - i else i, fun a b hab ↦ by
      simp only at hab
      split_ifs at hab <;> omega, fun i hi ↦ ite_eq_left hi⟩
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
    (fun i ↦ (h.ae_eq_one_or_eq_neg_one (f i)).mono fun ω hω ↦ by
      simp only [Pi.neg_apply]
      omega) k n

end TauCeti.Probability
