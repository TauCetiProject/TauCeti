/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring

/-!
# Counting injections between finite types

For the maps `f : Fin k → Fin n`, this file counts the injections, the injections sending a given
coordinate to a given value, and the maps sending two distinct coordinates into a given small
set. These counts govern the second moment of a U-statistic: the injections `f` index its terms,
and two terms whose index sets share at least two values are few.

## Main results

* `Fin.card_filter_injective`: there are `n.descFactorial k` injections `Fin k → Fin n`.
* `Fin.card_filter_injective_apply_eq`: every value `i` is the `j`-th value of equally many
  injections.
* `Fin.natCast_mul_sum_filter_injective_sum_apply`: summing a function of one value over all
  coordinates of all injections, `n ∑_f ∑_j φ (f j) = k (n)ₖ ∑_i φ i`.
* `Fin.card_filter_apply_mem_and_apply_mem_le`: at most `k² n^(k - 2)` maps send two given
  distinct coordinates into a set of at most `k` values.
* `Fin.card_filter_exists_ne_apply_mem_range_le`: for a fixed `f`, at most
  `k³ (k - 1) n^(k - 2)` maps `f'` have two distinct coordinates with values in the range of `f`.
* `Nat.mul_pow_sub_two_mul_sq_le_descFactorial`: `m n^(m - 1) n² ≤ m 2^(m + 1) (n)ₘ₊₁` for
  `n ≥ 2 (m + 1)`, which turns the last count into a rate `O(n⁻²)` relative to `(n)ₘ₊₁²`.

The results are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Asymptotics/UStatistics/Projection.lean`.
-/

public section

open Finset

namespace Fin

/-- There are `n.descFactorial k` injections `Fin k → Fin n`. -/
theorem card_filter_injective (k n : ℕ) :
    #{f : Fin k → Fin n | Function.Injective f} = n.descFactorial k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Every value `i` is the `j`-th value of equally many injections `Fin k → Fin n`. -/
theorem card_filter_injective_apply_eq (k n : ℕ) (j : Fin k) (i i' : Fin n) :
    #{f : Fin k → Fin n | Function.Injective f ∧ f j = i} =
      #{f : Fin k → Fin n | Function.Injective f ∧ f j = i'} := by
  refine card_bij (fun f _ ↦ Equiv.swap i i' ∘ f) (fun f hf ↦ ?_)
    (fun f _ f' _ hff' ↦ ?_) (fun f hf ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact ⟨(Equiv.injective _).comp hf.1, by simp [hf.2]⟩
  · funext x
    exact (Equiv.injective _) (congrFun hff' x)
  · simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨Equiv.swap i i' ∘ f, ⟨(Equiv.injective _).comp hf.1, by simp [hf.2]⟩, ?_⟩
    funext x
    simp

/-- Summing a function of one value over all coordinates of all injections `f : Fin k → Fin n`:
`n ∑_f ∑_j φ (f j) = k (n)ₖ ∑_i φ i`, since every value is taken at every coordinate by
`(n)ₖ / n` injections. -/
theorem natCast_mul_sum_filter_injective_sum_apply {R : Type*} [CommSemiring R] (k n : ℕ)
    (φ : Fin n → R) :
    (n : R) * ∑ f with Function.Injective f, ∑ j : Fin k, φ (f j) =
      k * n.descFactorial k * ∑ i, φ i := by
  set c : Fin k → Fin n → ℕ := fun j i ↦ #{f : Fin k → Fin n | Function.Injective f ∧ f j = i}
  have hsum (j : Fin k) : ∑ f with Function.Injective f, φ (f j) = ∑ i, (c j i : R) * φ i := by
    rw [← sum_fiberwise_of_maps_to (g := fun f ↦ f j) (t := univ) fun _ _ ↦ mem_univ _]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_congr rfl fun f hf ↦ by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul,
      filter_filter]
  have hc (j : Fin k) (i : Fin n) : (n : R) * c j i = n.descFactorial k := by
    have htot : ∑ i', c j i' = n.descFactorial k := by
      rw [← card_filter_injective k n]
      simp only [c, ← filter_filter]
      exact (card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _).symm
    have : ∑ i', c j i' = n * c j i := by
      rw [sum_congr rfl fun i' _ ↦ card_filter_injective_apply_eq k n j i' i, sum_const,
        card_univ, Fintype.card_fin, smul_eq_mul]
    have := congrArg (Nat.cast : ℕ → R) (this.symm.trans htot)
    push_cast at this
    exact this
  rw [sum_comm, mul_sum]
  simp_rw [hsum, mul_sum, ← mul_assoc, hc]
  simp [sum_const, mul_sum, mul_assoc]

/-- At most `k² n^(k - 2)` maps `Fin k → Fin n` send two given distinct coordinates into a set of
at most `k` values. -/
theorem card_filter_apply_mem_and_apply_mem_le {k n : ℕ} (R : Finset (Fin n)) (hR : #R ≤ k)
    {a b : Fin k} (hab : a ≠ b) :
    #{f : Fin k → Fin n | f a ∈ R ∧ f b ∈ R} ≤ k ^ 2 * n ^ (k - 2) := by
  classical
  set t : Fin k → Finset (Fin n) := fun j ↦ if j = a ∨ j = b then R else univ
  have heq : ({f : Fin k → Fin n | f a ∈ R ∧ f b ∈ R} : Finset _) = Fintype.piFinset t := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨ha, hb⟩ j
      split_ifs with h
      · rcases h with rfl | rfl <;> assumption
      · exact mem_univ _
    · intro h
      exact ⟨by simpa using h a, by simpa using h b⟩
  rw [heq, Fintype.card_piFinset]
  simp only [t, apply_ite Finset.card, card_univ, Fintype.card_fin]
  rw [prod_ite, prod_const, prod_const]
  have h2 : #{j : Fin k | j = a ∨ j = b} = 2 := by
    rw [show ({j : Fin k | j = a ∨ j = b} : Finset _) = {a, b} by ext; simp]
    exact card_pair hab
  have h3 : #{j : Fin k | ¬(j = a ∨ j = b)} = k - 2 := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), h2, card_univ, Fintype.card_fin]
  rw [h2, h3]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR 2)

/-- For a fixed map `f : Fin k → Fin n`, at most `k³ (k - 1) n^(k - 2)` maps `f'` have two
distinct coordinates with values in the range of `f`. -/
theorem card_filter_exists_ne_apply_mem_range_le {k n : ℕ} (f : Fin k → Fin n) :
    #{f' : Fin k → Fin n | ∃ a b, a ≠ b ∧ f' a ∈ Set.range f ∧ f' b ∈ Set.range f} ≤
      k ^ 3 * (k - 1) * n ^ (k - 2) := by
  classical
  set R := univ.image f
  have hR : #R ≤ k := card_image_le.trans (by simp)
  have hsub : ({f' : Fin k → Fin n | ∃ a b, a ≠ b ∧ f' a ∈ Set.range f ∧
      f' b ∈ Set.range f} : Finset _) ⊆
      ({p : Fin k × Fin k | p.1 ≠ p.2} : Finset _).biUnion
        fun p ↦ ({f' : Fin k → Fin n | f' p.1 ∈ R ∧ f' p.2 ∈ R} : Finset _) := by
    intro f' hf'
    simp only [mem_filter, mem_univ, true_and] at hf'
    obtain ⟨a, b, hab, ⟨j, hj⟩, ⟨j', hj'⟩⟩ := hf'
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, Prod.exists]
    exact ⟨a, b, hab, mem_image.2 ⟨j, mem_univ _, hj⟩, mem_image.2 ⟨j', mem_univ _, hj'⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun p hp ↦ card_filter_apply_mem_and_apply_mem_le R hR
    (mem_filter.1 hp).2).trans ?_
  rw [sum_const, smul_eq_mul]
  have : #{p : Fin k × Fin k | p.1 ≠ p.2} = k * (k - 1) := by
    rw [show ({p : Fin k × Fin k | p.1 ≠ p.2} : Finset _) = (univ : Finset (Fin k)).offDiag by
      ext; simp, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
  rw [this]
  exact le_of_eq (by ring)

end Fin

/-- `m n^(m - 1) n² ≤ m 2^(m + 1) (n)ₘ₊₁` for `n ≥ 2 (m + 1)`: the descending factorial
`(n)ₘ₊₁` is at least `(n / 2)^(m + 1)`. -/
theorem Nat.mul_pow_sub_two_mul_sq_le_descFactorial {m n : ℕ} (hn : 2 * (m + 1) ≤ n) :
    m * n ^ (m + 1 - 2) * n ^ 2 ≤ m * 2 ^ (m + 1) * n.descFactorial (m + 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 : n ≤ 2 * (n + 1 - (m + 1 + 1)) := by omega
    have h2 := Nat.pow_le_pow_left h1 (m + 1 + 1)
    have h3 := Nat.pow_sub_le_descFactorial n (m + 1 + 1)
    rw [mul_pow] at h2
    calc (m + 1) * n ^ (m + 1 + 1 - 2) * n ^ 2 = (m + 1) * n ^ (m + 1 + 1) := by
          rw [show m + 1 + 1 - 2 = m by omega]; ring
      _ ≤ (m + 1) * (2 ^ (m + 1 + 1) * (n + 1 - (m + 1 + 1)) ^ (m + 1 + 1)) := by gcongr
      _ ≤ (m + 1) * (2 ^ (m + 1 + 1) * n.descFactorial (m + 1 + 1)) := by gcongr
      _ = _ := by ring
