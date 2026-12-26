/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Markov property of a random walk at fixed times

Let `S j = partialSum ξ j` be the walk whose steps `ξ 0, ξ 1, …` are independent and identically
distributed, with values in a countable additive commutative monoid, and start it at `x`. After a
time `a` at which it is at `u`, it behaves as the walk started at `u`, independently of the
past. This file states this for events about finitely many positions, and deduces the joint law of
the positions at finitely many times of a walk that has to stay in a set `A`: it is a product of
one factor for each gap between consecutive times.

The events are not required to be measurable: the steps take countably many values, so every event
about finitely many of them is null measurable.

## Main results

* `ProbabilityTheory.iIndepFun.measure_setOf_and_add_partialSum_shift_eq_mul`: the Markov property
  at a fixed time.
* `ProbabilityTheory.iIndepFun.measure_forall_mem_and_forall_add_partialSum_eq`: the product
  formula for the positions at finitely many times of a walk that stays in `A`.
* `ProbabilityTheory.iIndepFun.measure_forall_lt_mem_and_add_partialSum_eq_and_forall`: the same for
  a walk that stays in `A` before a later time `n`, at which it is at a given point of the monoid.
-/

public section

open Finset MeasureTheory TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace α]
  [MeasurableSingletonClass α] [Countable α] [AddCommMonoid α] {ξ : ℕ → Ω → α}

/-- **The Markov property of a random walk at a fixed time.** Let `S j` be the partial sums of
independent and identically distributed variables with values in a countable monoid. Let `p` be a
property of the positions up to time `a` which forces the position at time `a` to be `u`, and `r` a
property of the positions up to time `m`. Then the walk started at `x` has property `p`
and, after time `a`, property `r` with probability the product of the probability of `p` for this
walk and of the probability of `r` for the walk started at `u`. -/
theorem measure_setOf_and_add_partialSum_shift_eq_mul (hind : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) {a m : ℕ} (x : α) {u : α}
    {p r : (ℕ → α) → Prop} (hp : ∀ s t, (∀ j ≤ a, s j = t j) → p s → p t)
    (hpu : ∀ s, p s → s a = u) (hr : ∀ s t, (∀ j ≤ m, s j = t j) → r s → r t) :
    P {ω | (p fun j ↦ x + partialSum ξ j ω) ∧ r fun j ↦ x + partialSum ξ (a + j) ω} =
      P {ω | p fun j ↦ x + partialSum ξ j ω} * P {ω | r fun j ↦ u + partialSum ξ j ω} := by
  -- Positions up to time `n` are determined by the first `n` steps.
  have hsum {n : ℕ} (v : α) {s t : ℕ → α} (h : ∀ i < n, s i = t i) (j : ℕ) (hj : j ≤ n) :
      v + ∑ i ∈ range j, s i = v + ∑ i ∈ range j, t i :=
    congrArg (v + ·) (sum_congr rfl fun i hi ↦ h i ((mem_range.1 hi).trans_le hj))
  have hq : ∀ s t : ℕ → α, (∀ i < m, s i = t i) →
      (r fun j ↦ u + ∑ i ∈ range j, s i) → r fun j ↦ u + ∑ i ∈ range j, t i :=
    fun s t h ↦ hr _ _ (hsum u h)
  simp only [partialSum_apply]
  have hset : {ω | (p fun j ↦ x + ∑ i ∈ range j, ξ i ω) ∧
        r fun j ↦ x + ∑ i ∈ range (a + j), ξ i ω} =
      {ω | (p fun j ↦ x + ∑ i ∈ range j, ξ i ω) ∧
        r fun j ↦ u + ∑ i ∈ range j, ξ (a + i) ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    refine and_congr_right fun hω ↦ ?_
    simp only [sum_range_add, ← add_assoc, hpu _ hω]
  rw [hset, hind.measure_setOf_and_shift_eq_mul (fun i ↦ (hident i).aemeasurable_fst)
    (p := fun s ↦ p fun j ↦ x + ∑ i ∈ range j, s i)
    (q := fun s ↦ r fun j ↦ u + ∑ i ∈ range j, s i) (fun s t h ↦ hp _ _ (hsum x h)) hq,
    hind.measure_setOf_comp_eq (Set.finite_Iio m) (add_right_injective a).injOn
      (fun i _ ↦ (hident (a + i)).trans (hident i).symm)
      fun s t h ↦ propext ⟨hq s t h, hq t s fun i hi ↦ (h i hi).symm⟩]

/-- Splitting a constrained path at the last prescribed time `k p`, at which it is at `y p`. The
walk stays in `A` before time `k p + b` and is at `z` at time `k p + d`. For `b = 0` the constraint
does not include time `k p`, so `y p ∈ A` is assumed. -/
private theorem measure_forall_lt_add_mem_and_forall_eq_mul (hind : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (A : Set α) (x z : α) {p b d : ℕ}
    {k : Fin (p + 1) → ℕ} (hk : ∀ i, k i ≤ k (Fin.last p)) {y : Fin (p + 1) → α}
    (hy : b = 0 → y (Fin.last p) ∈ A) :
    P {ω | ((∀ j < k (Fin.last p) + b, x + partialSum ξ j ω ∈ A) ∧
        x + partialSum ξ (k (Fin.last p) + d) ω = z) ∧ ∀ i, x + partialSum ξ (k i) ω = y i} =
      P {ω | (∀ j ≤ k (Fin.last p), x + partialSum ξ j ω ∈ A) ∧
          ∀ i, x + partialSum ξ (k i) ω = y i} *
        P {ω | (∀ j < b, y (Fin.last p) + partialSum ξ j ω ∈ A) ∧
          y (Fin.last p) + partialSum ξ d ω = z} := by
  set a := k (Fin.last p)
  have hM := hind.measure_setOf_and_add_partialSum_shift_eq_mul hident (a := a) (m := max b d) x
    (u := y (Fin.last p))
    (p := fun s ↦ (∀ j ≤ a, s j ∈ A) ∧ ∀ i, s (k i) = y i)
    (r := fun s ↦ (∀ j < b, s j ∈ A) ∧ s d = z)
    (fun s t h hs ↦ ⟨fun j hj ↦ h j hj ▸ hs.1 j hj, fun i ↦ h _ (hk i) ▸ hs.2 i⟩)
    (fun s hs ↦ hs.2 (Fin.last p))
    (fun s t h hs ↦ ⟨fun j hj ↦ h j (by omega) ▸ hs.1 j hj, h d (le_max_right b d) ▸ hs.2⟩)
  beta_reduce at hM
  rw [← hM]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hA, hz⟩, hky⟩
    refine ⟨⟨fun j hj ↦ ?_, hky⟩, fun j hj ↦ hA _ (by omega), hz⟩
    by_cases hjb : j < a + b
    · exact hA j hjb
    · obtain rfl : j = a := by omega
      exact (hky (Fin.last p)).symm ▸ hy (by omega)
  · rintro ⟨⟨hA, hky⟩, hA', hz⟩
    refine ⟨⟨fun j hj ↦ ?_, hz⟩, hky⟩
    rcases le_total j a with hja | hja
    · exact hA j hja
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hja
      exact hA' i (by omega)

/-- **The positions at finitely many times of a walk that stays in `A`.** For times
`k 0 ≤ ⋯ ≤ k p`, the walk started at `x` stays in `A` up to time `k p` and is at `y i` at each
time `k i` with probability the product, over the gaps between consecutive times, of the
probability to go from one prescribed position to the next while staying in `A`. -/
theorem measure_forall_mem_and_forall_add_partialSum_eq (hind : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (A : Set α) (x : α) {p : ℕ}
    {k : Fin (p + 1) → ℕ} (hk : Monotone k) (y : Fin (p + 1) → α) :
    P {ω | (∀ j ≤ k (Fin.last p), x + partialSum ξ j ω ∈ A) ∧
        ∀ i, x + partialSum ξ (k i) ω = y i} =
      P {ω | (∀ j ≤ k 0, x + partialSum ξ j ω ∈ A) ∧ x + partialSum ξ (k 0) ω = y 0} *
        ∏ i : Fin p, P {ω |
          (∀ j ≤ k i.succ - k i.castSucc, y i.castSucc + partialSum ξ j ω ∈ A) ∧
            y i.castSucc + partialSum ξ (k i.succ - k i.castSucc) ω = y i.succ} := by
  induction p with
  | zero => simp [Fin.forall_fin_one]
  | succ p ih =>
    -- Split the path at the last but one time; the last gap is `d`.
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hk (Fin.le_last (Fin.last p).castSucc))
    have hk' : Monotone fun i : Fin (p + 1) ↦ k i.castSucc :=
      hk.comp Fin.strictMono_castSucc.monotone
    have hsplit := hind.measure_forall_lt_add_mem_and_forall_eq_mul hident A x
      (y (Fin.last (p + 1))) (b := d + 1) (d := d) (fun i ↦ hk' i.le_last)
      (y := fun i ↦ y i.castSucc) (by simp)
    simp only [← add_assoc, Nat.lt_add_one_iff, ← hd] at hsplit
    rw [ih hk' fun i ↦ y i.castSucc] at hsplit
    simp only [Fin.forall_fin_succ' (n := p + 1), Fin.prod_univ_castSucc, Fin.succ_castSucc,
      Fin.succ_last, ← mul_assoc, hd, Nat.add_sub_cancel_left] at hsplit ⊢
    rw [← Fin.castSucc_zero, ← hsplit]
    simp only [and_assoc, and_comm, and_left_comm]

/-- **The positions of a walk that stays in `A` before a final time.** For times
`k 0 ≤ ⋯ ≤ k p ≤ n`, the walk started at `x` stays in `A` before time `n`, is at `z` at time `n` and
at `y i` at each time `k i` with probability the product of the probabilities of the moves from one
prescribed position to the next while staying in `A`, and of the probability that the walk started
at `y p` stays in `A` before time `n - k p`, at which it is at `z`. If `k p = n`, then `y p ∈ A` is
assumed, since the walk is not required to be in `A` at time `n`. The point `z` can be outside `A`;
then `n` is the time at which the walk leaves `A`. -/
theorem measure_forall_lt_mem_and_add_partialSum_eq_and_forall (hind : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (A : Set α) (x z : α) {p n : ℕ}
    {k : Fin (p + 1) → ℕ} (hk : Monotone k) (hkn : k (Fin.last p) ≤ n) {y : Fin (p + 1) → α}
    (hy : k (Fin.last p) = n → y (Fin.last p) ∈ A) :
    P {ω | ((∀ j < n, x + partialSum ξ j ω ∈ A) ∧ x + partialSum ξ n ω = z) ∧
        ∀ i, x + partialSum ξ (k i) ω = y i} =
      P {ω | (∀ j ≤ k 0, x + partialSum ξ j ω ∈ A) ∧ x + partialSum ξ (k 0) ω = y 0} *
        (∏ i : Fin p, P {ω |
          (∀ j ≤ k i.succ - k i.castSucc, y i.castSucc + partialSum ξ j ω ∈ A) ∧
            y i.castSucc + partialSum ξ (k i.succ - k i.castSucc) ω = y i.succ}) *
        P {ω | (∀ j < n - k (Fin.last p), y (Fin.last p) + partialSum ξ j ω ∈ A) ∧
          y (Fin.last p) + partialSum ξ (n - k (Fin.last p)) ω = z} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left, ← hind.measure_forall_mem_and_forall_add_partialSum_eq hident A x hk,
    hind.measure_forall_lt_add_mem_and_forall_eq_mul hident A x z (fun i ↦ hk i.le_last)
      fun hd ↦ hy (by rw [hd, add_zero])]

end ProbabilityTheory.iIndepFun
