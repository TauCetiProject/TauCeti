/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases

/-!
# Involutions of finite types

An involution of a finite type is a product of disjoint transpositions, so its cycle type is a
multiset of `2`s (Mathlib's `Equiv.Perm.cycleType_of_pow_prime_eq_one`). This file records the
resulting list of cycle types on at most six letters, and the cycle type of a product of three
disjoint transpositions, the analogue of Mathlib's `Equiv.Perm.cycleType_swap_mul_swap_of_nodup`.
It also shows that a permutation `p` of `Fin m` is an involution if `p (i + 1) = p i - 1` whenever
`p (i + 1) < p i`.

## Main results

* `Equiv.Perm.cycleType_swap_mul_swap_mul_swap_of_nodup`: three disjoint transpositions multiply to
  a permutation of cycle type `{2, 2, 2}`.
* `Equiv.Perm.cycleType_eq_of_sq_eq_one_of_card_le_six`: an involution of at most six letters is
  the identity, a transposition, a double transposition or a triple transposition.
* `Equiv.Perm.apply_apply_eq_of_forall_lt_or_add_one_eq`: a permutation of `Fin m` whose descents
  are descents by one is an involution.
* `Equiv.Perm.apply_apply_eq_apply_of_forall_lt_or_add_one_eq`: a tuple which is constant
  along the descents of such a permutation is invariant under it.
-/

public section

namespace Equiv.Perm

variable {α : Type*}

/-- A product of three disjoint transpositions has cycle type `{2, 2, 2}`. -/
theorem cycleType_swap_mul_swap_mul_swap_of_nodup [DecidableEq α] [Fintype α]
    {x y z t u v : α} (h : [x, y, z, t, u, v].Nodup) :
    (swap x y * swap z t * swap u v).cycleType = {2, 2, 2} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at h
  have hd : Disjoint (swap x y * swap z t) (swap u v) :=
    (disjoint_swap_swap (by simp [*, Ne.symm])).mul_left
      (disjoint_swap_swap (by simp [*, Ne.symm]))
  rw [hd.cycleType_mul, cycleType_swap_mul_swap_of_nodup (by simp [*, Ne.symm]),
    isSwap_iff_cycleType.mp ⟨u, v, by simp [*], rfl⟩]
  simp

/-- An involution of at most six letters is the identity, a transposition, a double transposition
or a triple transposition. -/
theorem cycleType_eq_of_sq_eq_one_of_card_le_six [DecidableEq α] [Fintype α]
    (hα : Fintype.card α ≤ 6) {σ : Perm α} (hσ : σ ^ 2 = 1) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {2, 2, 2} := by
  have h := cycleType_of_pow_prime_eq_one hσ
  have hle := σ.sum_cycleType_le
  rw [h, Multiset.sum_replicate, smul_eq_mul] at hle
  rw [h]
  generalize Multiset.card σ.cycleType = k at hle ⊢
  have hk : k ≤ 3 := by omega
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### Permutations whose descents are descents by one -/

section Step

variable {m : ℕ} {M : Type*} {p : Perm (Fin m)} {c : Fin m → M}

/-- If `p` ascends from `k` to `k + 1`, then `p i < p (k + 1)` for all `i ≤ k`. -/
private theorem lt_of_ascent
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    {k l : Fin m} (hkl : (k : ℕ) + 1 = l) (hp : p k < p l) (i : Fin m) (hi : i ≤ k) :
    p i < p l := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hi)
  induction t generalizing i with
  | zero => rwa [show i = k from Fin.ext ht.symm]
  | succ t ih =>
    let j : Fin m := ⟨i + 1, by omega⟩
    have hj := ih j (Fin.le_def.2 (by simp only [j]; omega)) (by simp only [j]; omega)
    rcases h i j rfl with h' | ⟨h', -⟩
    · exact h'.trans hj
    · have hne : (p i : ℕ) ≠ p l := fun h ↦ by
        have := congrArg Fin.val (p.injective (Fin.ext h))
        omega
      rw [Fin.lt_def] at hj ⊢
      omega

/-- At an inversion of `p`, every step between the two indices is a descent by one. -/
private theorem add_eq_add_of_inversion
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    {i j : Fin m} (hij : i < j) (hp : p j < p i) : (p i + i : ℕ) = p j + j ∧ c j = c i := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hij)
  induction t generalizing j with
  | zero =>
    obtain h' | ⟨h', hc⟩ := h i j (by omega)
    · exact absurd h' hp.not_gt
    · exact ⟨by omega, hc⟩
  | succ t ih =>
    let k : Fin m := ⟨i + t + 1, by omega⟩
    have hik : i < k := Fin.lt_def.2 (by simp only [k]; omega)
    have hkj : (k : ℕ) + 1 = j := by simp only [k]; omega
    obtain h' | ⟨h', hc⟩ := h k j hkj
    · exact absurd (lt_of_ascent h hkj h' i hik.le) hp.not_gt
    · have hne : (p i : ℕ) ≠ p k := fun h ↦ hik.ne (p.injective (Fin.ext h))
      have := ih hik (Fin.lt_def.2 (by rw [Fin.lt_def] at hp; omega)) rfl
      exact ⟨by omega, hc.trans this.2⟩

/-- The common proof of the next two theorems. -/
private theorem apply_apply_eq_and_apply_eq
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i ∧ c j = c i)
    (i : Fin m) : p (p i) = i ∧ c (p i) = c i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (p i) i with hi | hi | hi
    · have := ih _ hi
      have hpi := p.injective this.1
      exact ⟨hpi, by rw [← this.2, hpi]⟩
    · exact ⟨by rw [hi, hi], by rw [hi]⟩
    · obtain ⟨k, rfl⟩ := p.surjective i
      rcases lt_trichotomy k (p k) with hk | hk | hk
      · exact absurd hi (by rw [(ih k hk).1]; exact hk.not_gt)
      · exact absurd hi (by rw [← hk, ← hk]; exact lt_irrefl _)
      · have := add_eq_add_of_inversion h hk hi
        have hk' : k = p (p k) := Fin.ext (by omega)
        exact ⟨congrArg p hk'.symm, hk' ▸ this.2⟩

/-- A permutation of `Fin m` each of whose steps is an ascent or a descent by one is an
involution. -/
theorem apply_apply_eq_of_forall_lt_or_add_one_eq
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i) (i : Fin m) :
    p (p i) = i :=
  (apply_apply_eq_and_apply_eq (c := fun _ ↦ ()) (fun i j hij ↦ (h i j hij).imp_right (⟨·, rfl⟩))
    i).1

/-- Let `p` be a permutation of `Fin m` each of whose steps is an ascent or a descent by one. If a
tuple is constant along the descents of `p`, then it is invariant under `p`. -/
theorem apply_apply_eq_apply_of_forall_lt_or_add_one_eq
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → p i < p j ∨ (p j : ℕ) + 1 = p i)
    (hc : ∀ i j : Fin m, (i : ℕ) + 1 = j → (p j : ℕ) + 1 = p i → c j = c i) (i : Fin m) :
    c (p i) = c i :=
  (apply_apply_eq_and_apply_eq (fun i j hij ↦ (h i j hij).imp_right fun h' ↦ ⟨h', hc i j hij h'⟩)
    i).2

end Step

end Equiv.Perm
