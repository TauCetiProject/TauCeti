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
    hind.measure_setOf_comp_eq hident (add_right_injective a) hq]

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
    -- Split the path at the last but one time `a`; the last gap is `d`.
    set a := k (Fin.last p).castSucc
    set d := k (Fin.last (p + 1)) - a with hd
    have had : a + d = k (Fin.last (p + 1)) := Nat.add_sub_cancel' (hk (Fin.le_last _))
    have hka (i : Fin (p + 1)) : k i.castSucc ≤ a := hk (Fin.castSucc_le_castSucc_iff.2 i.le_last)
    have hM := hind.measure_setOf_and_add_partialSum_shift_eq_mul hident (a := a) (m := d) x
      (u := y (Fin.last p).castSucc)
      (p := fun s ↦ (∀ j ≤ a, s j ∈ A) ∧ ∀ i : Fin (p + 1), s (k i.castSucc) = y i.castSucc)
      (r := fun s ↦ (∀ j ≤ d, s j ∈ A) ∧ s d = y (Fin.last (p + 1)))
      (fun s t h hs ↦ ⟨fun j hj ↦ h j hj ▸ hs.1 j hj, fun i ↦ h _ (hka i) ▸ hs.2 i⟩)
      (fun s hs ↦ hs.2 (Fin.last p))
      (fun s t h hs ↦ ⟨fun j hj ↦ h j hj ▸ hs.1 j hj, h d le_rfl ▸ hs.2⟩)
    have hset : {ω | (∀ j ≤ k (Fin.last (p + 1)), x + partialSum ξ j ω ∈ A) ∧
          ∀ i, x + partialSum ξ (k i) ω = y i} =
        {ω | ((∀ j ≤ a, x + partialSum ξ j ω ∈ A) ∧
            ∀ i : Fin (p + 1), x + partialSum ξ (k i.castSucc) ω = y i.castSucc) ∧
          (∀ j ≤ d, x + partialSum ξ (a + j) ω ∈ A) ∧
            x + partialSum ξ (a + d) ω = y (Fin.last (p + 1))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ' (n := p + 1), ← had]
      constructor
      · rintro ⟨hA, hy, hlast⟩
        exact ⟨⟨fun j hj ↦ hA j (by omega), hy⟩, fun j hj ↦ hA _ (by omega), hlast⟩
      · rintro ⟨⟨hA, hy⟩, hA', hlast⟩
        refine ⟨fun j hj ↦ ?_, hy, hlast⟩
        rcases le_total j a with hja | hja
        · exact hA j hja
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hja
          exact hA' i (by omega)
    beta_reduce at hM
    rw [hset, hM, ih (k := fun i ↦ k i.castSucc) (hk.comp Fin.strictMono_castSucc.monotone)
      fun i ↦ y i.castSucc, Fin.prod_univ_castSucc, mul_assoc]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last, hd, a]

/-- **The positions of a walk that stays in `A` before a final time.** For times
`k 0 ≤ ⋯ ≤ k p ≤ n` and `y p ∈ A`, the walk started at `x` stays in `A` before time `n`, is at `z`
at time `n` and at `y i` at each time `k i` with probability the product of the probabilities of
the moves from one prescribed position to the next while staying in `A`, and of the probability
that the walk started at `y p` stays in `A` before time `n - k p`, at which it is at `z`. The point
`z` can be outside `A`; then `n` is the time at which the walk leaves `A`. -/
theorem measure_forall_lt_mem_and_add_partialSum_eq_and_forall (hind : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (A : Set α) (x z : α) {p n : ℕ}
    {k : Fin (p + 1) → ℕ} (hk : Monotone k) (hkn : k (Fin.last p) ≤ n) {y : Fin (p + 1) → α}
    (hy : y (Fin.last p) ∈ A) :
    P {ω | ((∀ j < n, x + partialSum ξ j ω ∈ A) ∧ x + partialSum ξ n ω = z) ∧
        ∀ i, x + partialSum ξ (k i) ω = y i} =
      P {ω | (∀ j ≤ k 0, x + partialSum ξ j ω ∈ A) ∧ x + partialSum ξ (k 0) ω = y 0} *
        (∏ i : Fin p, P {ω |
          (∀ j ≤ k i.succ - k i.castSucc, y i.castSucc + partialSum ξ j ω ∈ A) ∧
            y i.castSucc + partialSum ξ (k i.succ - k i.castSucc) ω = y i.succ}) *
        P {ω | (∀ j < n - k (Fin.last p), y (Fin.last p) + partialSum ξ j ω ∈ A) ∧
          y (Fin.last p) + partialSum ξ (n - k (Fin.last p)) ω = z} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  set a := k (Fin.last p)
  have hM := hind.measure_setOf_and_add_partialSum_shift_eq_mul hident (a := a) (m := d) x
    (u := y (Fin.last p))
    (p := fun s ↦ (∀ j ≤ a, s j ∈ A) ∧ ∀ i, s (k i) = y i)
    (r := fun s ↦ (∀ j < d, s j ∈ A) ∧ s d = z)
    (fun s t h hs ↦ ⟨fun j hj ↦ h j hj ▸ hs.1 j hj, fun i ↦ h _ (hk i.le_last) ▸ hs.2 i⟩)
    (fun s hs ↦ hs.2 (Fin.last p))
    (fun s t h hs ↦ ⟨fun j hj ↦ h j hj.le ▸ hs.1 j hj, h d le_rfl ▸ hs.2⟩)
  beta_reduce at hM
  rw [Nat.add_sub_cancel_left, ← hind.measure_forall_mem_and_forall_add_partialSum_eq hident A x hk,
    ← hM]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hA, hz⟩, hky⟩
    refine ⟨⟨fun j hj ↦ ?_, hky⟩, fun j hj ↦ hA _ (by omega), hz⟩
    rcases hj.eq_or_lt with rfl | hj
    · exact (hky (Fin.last p)).symm ▸ hy
    · exact hA j (by omega)
  · rintro ⟨⟨hA, hky⟩, hA', hz⟩
    refine ⟨⟨fun j hj ↦ ?_, hz⟩, hky⟩
    rcases le_total j a with hja | hja
    · exact hA j hja
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hja
      exact hA' i (by omega)

end ProbabilityTheory.iIndepFun
