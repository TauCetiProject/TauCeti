/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.FairDivision.Allocation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.EquivFin

/-!
# Balanced EF1 allocations via the round-robin protocol

For additive valuations with nonnegative values in a totally preordered additive commutative
monoid, the round-robin protocol produces an allocation that is both envy-free up to one good
(`IsEF1`) and balanced, meaning any two players' bundles differ in size by at most one.

Players take turns cyclically according to `Fin.ofNat n`, each picking a remaining good of
maximum value to itself. In any resulting round-robin picking order (`IsRoundRobinOrder`),
every player prefers its round-`r` good to every good picked later; in particular, it prefers
its round-`r` good to any other player's round-`(r + 1)` good, so dropping the other player's
round-`0` good removes any envy. When `ι` is infinite and `α` is finite, any injective allocation
gives every player at most one good and is both balanced and EF1.

## Main definitions and results

* `TauCeti.FairDivision.IsRoundRobinOrder`: greedy characterization of a round-robin picking order.
* `TauCeti.FairDivision.roundRobinAlloc`: the allocation induced by a picking order.
* `TauCeti.FairDivision.exists_isRoundRobinOrder`: every valuation profile admits a round-robin
  picking order.
* `TauCeti.FairDivision.card_bundle_roundRobinAlloc_le`: every round-robin allocation is balanced.
* `TauCeti.FairDivision.IsRoundRobinOrder.isEF1`: every round-robin allocation for nonnegative
  additive valuations is EF1.
* `TauCeti.FairDivision.exists_isEF1_balanced`: existence of a balanced EF1 allocation for
  additive nonnegative valuations.

## References

* I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang,
  *The Unreasonable Fairness of Maximum Nash Welfare*, ACM Trans. Econ. Comput. 7(3) (2019),
  Article 12, Section 3, p. 12:7.
-/

public section

namespace TauCeti.FairDivision

variable {ι α R : Type*}

/-- A picking order `e : Fin (Fintype.card α) ≃ α` is a round-robin picking order for valuations
`v : Fin n → α → R` if at every step `s`, the active player `Fin.ofNat n s.val` values its picked
good `e s` at least as much as every good `e t` picked at or after step `s`. -/
def IsRoundRobinOrder {n : ℕ} [NeZero n] [Fintype α] [LE R]
    (v : Fin n → α → R) (e : Fin (Fintype.card α) ≃ α) : Prop :=
  ∀ s t : Fin (Fintype.card α), s ≤ t →
    v (Fin.ofNat n s.val) (e t) ≤ v (Fin.ofNat n s.val) (e s)

/-- The round-robin allocation determined by a picking order `e : Fin (Fintype.card α) ≃ α`:
good `g` is assigned to the player whose turn it was when `g` was picked. -/
def roundRobinAlloc {n : ℕ} [NeZero n] [Fintype α]
    (e : Fin (Fintype.card α) ≃ α) (g : α) : Fin n :=
  Fin.ofNat n (e.symm g).val

section RoundLemmas

private theorem round_lt_round_succ {n : ℕ} (r : ℕ) (i j : Fin n) :
    r * n + i.val < (r + 1) * n + j.val := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (Nat.le_add_right _ _)

variable {n : ℕ} [NeZero n]

private theorem fin_ofNat_round (r : ℕ) (i : Fin n) :
    Fin.ofNat n (r * n + i.val) = i := by
  apply Fin.ext
  rw [Fin.val_ofNat, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- A good lies in player `i`'s bundle under `roundRobinAlloc e` iff it was picked on a step
congruent to `i` modulo `n`. -/
theorem mem_bundle_roundRobinAlloc_iff [Fintype α] (e : Fin (Fintype.card α) ≃ α)
    (i : Fin n) (g : α) :
    g ∈ bundle (roundRobinAlloc e) i ↔ (e.symm g).val % n = i.val := by
  rw [mem_bundle, roundRobinAlloc, Fin.ext_iff, Fin.val_ofNat]

/-- Player `i` receives the good picked at step `r * n + i` (its round-`r` good). -/
theorem roundRobinAlloc_apply_round [Fintype α] (e : Fin (Fintype.card α) ≃ α)
    (r : ℕ) (i : Fin n) (h : r * n + i.val < Fintype.card α) :
    roundRobinAlloc e (e ⟨r * n + i.val, h⟩) = i := by
  rw [roundRobinAlloc, Equiv.symm_apply_apply]
  exact fin_ofNat_round r i

/-- In a round-robin picking order, player `i` prefers its round-`r` good to every good picked
at or after step `r * n + i`. -/
theorem IsRoundRobinOrder.round_le_of_le [Fintype α] [LE R]
    {v : Fin n → α → R} {e : Fin (Fintype.card α) ≃ α} (he : IsRoundRobinOrder v e)
    (r : ℕ) (i : Fin n) (h : r * n + i.val < Fintype.card α)
    (t : Fin (Fintype.card α)) (ht : r * n + i.val ≤ t.val) :
    v i (e t) ≤ v i (e ⟨r * n + i.val, h⟩) := by
  have hle := he ⟨r * n + i.val, h⟩ t ht
  rwa [fin_ofNat_round r i] at hle

/-- In a round-robin picking order, player `i` prefers its round-`r` good to player `j`'s
round-`(r + 1)` good. -/
theorem IsRoundRobinOrder.round_succ_le_round [Fintype α] [LE R]
    {v : Fin n → α → R} {e : Fin (Fintype.card α) ≃ α} (he : IsRoundRobinOrder v e)
    (r : ℕ) (i j : Fin n) (hj : (r + 1) * n + j.val < Fintype.card α) :
    v i (e ⟨(r + 1) * n + j.val, hj⟩) ≤
      v i (e ⟨r * n + i.val, by
        have := i.isLt; rw [Nat.add_mul, Nat.one_mul] at hj; omega⟩) :=
  he.round_le_of_le r i ((round_lt_round_succ r i j).trans hj)
    ⟨(r + 1) * n + j.val, hj⟩ (round_lt_round_succ r i j).le

/-- If `i ≤ j` in the round-robin order, player `i` prefers its round-`r` good to player `j`'s
round-`r` good. -/
theorem IsRoundRobinOrder.round_le_of_player_le [Fintype α] [LE R]
    {v : Fin n → α → R} {e : Fin (Fintype.card α) ≃ α} (he : IsRoundRobinOrder v e)
    (r : ℕ) {i j : Fin n} (hij : i ≤ j) (hj : r * n + j.val < Fintype.card α) :
    v i (e ⟨r * n + j.val, hj⟩) ≤
      v i (e ⟨r * n + i.val, Nat.lt_of_le_of_lt (Nat.add_le_add_left hij _) hj⟩) :=
  he.round_le_of_le r i (Nat.lt_of_le_of_lt (Nat.add_le_add_left hij _) hj)
    ⟨r * n + j.val, hj⟩ (Nat.add_le_add_left hij _)

end RoundLemmas

section StepsAndBalance

private def playerSteps {n : ℕ} (m : ℕ) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun t => t.val % n = i.val

private theorem mem_playerSteps {n m : ℕ} {i : Fin n} {t : Fin m} :
    t ∈ playerSteps m i ↔ t.val % n = i.val := by
  simp [playerSteps]

private theorem playerSteps_eq_empty_of_le {n m : ℕ} {i : Fin n} (hi : m ≤ i.val) :
    playerSteps m i = ∅ :=
  Finset.eq_empty_of_forall_notMem fun t ht => by
    have hmod : t.val % n = i.val := mem_playerSteps.1 ht
    exact Nat.not_lt.2 hi (hmod ▸ (Nat.mod_le t.val n).trans_lt t.isLt)

private theorem bundle_roundRobinAlloc_eq_map {n : ℕ} [NeZero n] [Fintype α]
    (e : Fin (Fintype.card α) ≃ α) (i : Fin n) :
    bundle (roundRobinAlloc e) i = (playerSteps (Fintype.card α) i).map e.toEmbedding := by
  ext g
  simp only [mem_bundle_roundRobinAlloc_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    mem_playerSteps]
  constructor
  · intro h; exact ⟨e.symm g, h, e.apply_symm_apply g⟩
  · rintro ⟨t, ht, rfl⟩; simpa using ht

private theorem erase_bundle_roundRobinAlloc_eq_map {n : ℕ} [NeZero n] [Fintype α] [DecidableEq α]
    (e : Fin (Fintype.card α) ≃ α) (j : Fin n) (hj : j.val < Fintype.card α) :
    (bundle (roundRobinAlloc e) j).erase (e ⟨j.val, hj⟩) =
      ((playerSteps (Fintype.card α) j).erase ⟨j.val, hj⟩).map e.toEmbedding := by
  rw [bundle_roundRobinAlloc_eq_map]
  ext g
  simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hne, t, ht, rfl⟩
    exact ⟨t, ⟨fun h => hne (congrArg e h), ht⟩, rfl⟩
  · rintro ⟨t, ⟨hne, ht⟩, rfl⟩
    exact ⟨fun h => hne (e.injective h), t, ht, rfl⟩

private def prevRoundStep {n m : ℕ} (i : Fin n) (t : Fin m) : Fin m :=
  if h : (t.val / n - 1) * n + i.val < m then ⟨(t.val / n - 1) * n + i.val, h⟩ else t

private theorem div_pos_of_mod_eq_of_ne {n : ℕ} {t k : ℕ} (hmod : t % n = k) (hne : t ≠ k) :
    1 ≤ t / n := by
  by_contra h
  push Not at h
  have h0 : t / n = 0 := Nat.lt_one_iff.1 h
  have hd := Nat.div_add_mod t n
  rw [h0, Nat.mul_zero, Nat.zero_add, hmod] at hd
  exact hne hd.symm

private theorem prevRoundStep_lt {n m : ℕ} (i j : Fin n) {t : Fin m}
    (ht : t.val % n = j.val) (hne : t.val ≠ j.val) :
    (t.val / n - 1) * n + i.val < t.val := by
  have hpos := div_pos_of_mod_eq_of_ne ht hne
  have hdiv : (t.val / n - 1 + 1) * n + j.val = t.val := by
    rw [Nat.sub_add_cancel hpos, Nat.mul_comm, ← ht, Nat.div_add_mod]
  calc (t.val / n - 1) * n + i.val
    _ < (t.val / n - 1 + 1) * n + j.val := round_lt_round_succ (t.val / n - 1) i j
    _ = t.val := hdiv

private theorem prevRoundStep_val {n m : ℕ} (i j : Fin n) {t : Fin m}
    (ht : t.val % n = j.val) (hne : t.val ≠ j.val) :
    (prevRoundStep i t).val = (t.val / n - 1) * n + i.val := by
  have hlt := (prevRoundStep_lt i j ht hne).trans t.isLt
  simp [prevRoundStep, hlt]

private theorem prevRoundStep_mem {n m : ℕ} (i j : Fin n) {t : Fin m}
    (ht : t.val % n = j.val) (hne : t.val ≠ j.val) :
    prevRoundStep i t ∈ playerSteps m i := by
  rw [mem_playerSteps, prevRoundStep_val i j ht hne, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt i.isLt]

private theorem prevRoundStep_injOn {n m : ℕ} [NeZero n] (i j : Fin n) (hj : j.val < m) :
    Set.InjOn (prevRoundStep i) ((playerSteps m j).erase ⟨j.val, hj⟩ : Set (Fin m)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.mem_coe, Finset.mem_erase, mem_playerSteps] at ht₁ ht₂
  have hne₁ : t₁.val ≠ j.val := fun h => ht₁.1 (Fin.ext h)
  have hne₂ : t₂.val ≠ j.val := fun h => ht₂.1 (Fin.ext h)
  have hval := congrArg Fin.val heq
  rw [prevRoundStep_val i j ht₁.2 hne₁, prevRoundStep_val i j ht₂.2 hne₂] at hval
  have hq : t₁.val / n - 1 = t₂.val / n - 1 :=
    Nat.eq_of_mul_eq_mul_right (NeZero.pos n) (Nat.add_right_cancel hval)
  have h1 := div_pos_of_mod_eq_of_ne ht₁.2 hne₁
  have h2 := div_pos_of_mod_eq_of_ne ht₂.2 hne₂
  have hdiv : t₁.val / n = t₂.val / n := by omega
  apply Fin.ext
  rw [← Nat.div_add_mod t₁.val n, ← Nat.div_add_mod t₂.val n, hdiv, ht₁.2, ht₂.2]

/-- Every round-robin allocation is balanced: any two players' bundle sizes differ by at most
one. -/
theorem card_bundle_roundRobinAlloc_le {n : ℕ} [NeZero n] [Fintype α]
    (e : Fin (Fintype.card α) ≃ α) (i j : Fin n) :
    (bundle (roundRobinAlloc e) i).card ≤ (bundle (roundRobinAlloc e) j).card + 1 := by
  rw [bundle_roundRobinAlloc_eq_map, bundle_roundRobinAlloc_eq_map,
    Finset.card_map, Finset.card_map]
  rcases lt_or_ge i.val (Fintype.card α) with hi | hi
  · have hmem : ⟨i.val, hi⟩ ∈ playerSteps (Fintype.card α) i := by
      rw [mem_playerSteps]; exact Nat.mod_eq_of_lt i.isLt
    have hcard : ((playerSteps (Fintype.card α) i).erase ⟨i.val, hi⟩).card ≤
        (playerSteps (Fintype.card α) j).card := by
      refine Finset.card_le_card_of_injOn (prevRoundStep j) (fun t ht => ?_)
        (prevRoundStep_injOn j i hi)
      simp only [Finset.mem_coe, Finset.mem_erase, mem_playerSteps] at ht
      exact prevRoundStep_mem j i ht.2 fun h => ht.1 (Fin.ext h)
    rw [← Finset.card_erase_add_one hmem]
    exact Nat.add_le_add_right hcard 1
  · rw [playerSteps_eq_empty_of_le hi, Finset.card_empty]
    exact Nat.zero_le _

end StepsAndBalance

section EnvyFree

private theorem sum_le_sum_of_injOn {β : Type*}
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {A B : Finset β} {f : β → β} {w : β → R}
    (hmaps : ∀ x ∈ A, f x ∈ B) (hinj : Set.InjOn f A)
    (hle : ∀ x ∈ A, w x ≤ w (f x)) (hnonneg : ∀ y ∈ B, 0 ≤ w y) :
    ∑ x ∈ A, w x ≤ ∑ y ∈ B, w y := by
  classical
  calc ∑ x ∈ A, w x
    _ ≤ ∑ x ∈ A, w (f x) := Finset.sum_le_sum hle
    _ = ∑ y ∈ A.image f, w y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ B, w y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.2 hmaps) fun y hy _ => hnonneg y hy

private def sameRoundStep {n m : ℕ} (i : Fin n) (t : Fin m) : Fin m :=
  if h : t.val / n * n + i.val < m then ⟨t.val / n * n + i.val, h⟩ else t

private theorem sameRoundStep_le {n m : ℕ} {i j : Fin n} (hij : i ≤ j) {t : Fin m}
    (ht : t.val % n = j.val) :
    t.val / n * n + i.val ≤ t.val :=
  calc t.val / n * n + i.val
    _ ≤ t.val / n * n + j.val := Nat.add_le_add_left hij _
    _ = t.val := by rw [Nat.mul_comm, ← ht, Nat.div_add_mod]

private theorem sameRoundStep_val {n m : ℕ} {i j : Fin n} (hij : i ≤ j) {t : Fin m}
    (ht : t.val % n = j.val) :
    (sameRoundStep i t).val = t.val / n * n + i.val := by
  have hlt : t.val / n * n + i.val < m := (sameRoundStep_le hij ht).trans_lt t.isLt
  simp [sameRoundStep, hlt]

private theorem sameRoundStep_injOn {n m : ℕ} [NeZero n] {i j : Fin n} (hij : i ≤ j) :
    Set.InjOn (sameRoundStep i) (playerSteps m j : Set (Fin m)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.mem_coe, mem_playerSteps] at ht₁ ht₂
  have hval := congrArg Fin.val heq
  rw [sameRoundStep_val hij ht₁, sameRoundStep_val hij ht₂] at hval
  have hdiv : t₁.val / n = t₂.val / n :=
    Nat.eq_of_mul_eq_mul_right (NeZero.pos n) (Nat.add_right_cancel hval)
  apply Fin.ext
  rw [← Nat.div_add_mod t₁.val n, ← Nat.div_add_mod t₂.val n, hdiv, ht₁, ht₂]

/-- If `i ≤ j` in the round-robin order and player `i`'s valuations are nonnegative, then player
`i` does not envy player `j` at all. -/
theorem IsRoundRobinOrder.sum_bundle_le_of_le {n : ℕ} [NeZero n] [Fintype α]
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {v : Fin n → α → R} {e : Fin (Fintype.card α) ≃ α} (he : IsRoundRobinOrder v e)
    {i j : Fin n} (hij : i ≤ j) (hv : ∀ g, 0 ≤ v i g) :
    ∑ g ∈ bundle (roundRobinAlloc e) j, v i g ≤ ∑ g ∈ bundle (roundRobinAlloc e) i, v i g := by
  rw [bundle_roundRobinAlloc_eq_map, bundle_roundRobinAlloc_eq_map,
    Finset.sum_map, Finset.sum_map]
  refine sum_le_sum_of_injOn (f := sameRoundStep i) (fun t ht => ?_) (sameRoundStep_injOn hij)
    (fun t ht => ?_) (fun _ _ => hv _)
  · rw [mem_playerSteps] at ht ⊢
    rw [sameRoundStep_val hij ht, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  · rw [mem_playerSteps] at ht
    have hval := sameRoundStep_val hij ht
    have hle : (sameRoundStep i t).val ≤ t.val := hval ▸ sameRoundStep_le hij ht
    have hturn : Fin.ofNat n (sameRoundStep i t).val = i := by
      rw [hval]; exact fin_ofNat_round (t.val / n) i
    simpa only [Equiv.coe_toEmbedding, hturn] using he (sameRoundStep i t) t hle

/-- In any round-robin allocation for nonnegative additive valuations, removing player `j`'s
round-`0` good from `j`'s bundle eliminates any envy of player `i` toward player `j`. -/
theorem IsRoundRobinOrder.sum_erase_roundZero_le {n : ℕ} [NeZero n] [Fintype α] [DecidableEq α]
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {v : Fin n → α → R} {e : Fin (Fintype.card α) ≃ α} (he : IsRoundRobinOrder v e)
    (i j : Fin n) (hv : ∀ g, 0 ≤ v i g) (hj : j.val < Fintype.card α) :
    ∑ g ∈ (bundle (roundRobinAlloc e) j).erase (e ⟨j.val, hj⟩), v i g ≤
      ∑ g ∈ bundle (roundRobinAlloc e) i, v i g := by
  rw [erase_bundle_roundRobinAlloc_eq_map e j hj, bundle_roundRobinAlloc_eq_map,
    Finset.sum_map, Finset.sum_map]
  refine sum_le_sum_of_injOn (f := prevRoundStep i) (fun t ht => ?_)
    (prevRoundStep_injOn i j hj) (fun t ht => ?_) (fun _ _ => hv _)
  · simp only [Finset.mem_erase, mem_playerSteps] at ht
    exact prevRoundStep_mem i j ht.2 fun h => ht.1 (Fin.ext h)
  · simp only [Finset.mem_erase, mem_playerSteps] at ht
    have hne : t.val ≠ j.val := fun h => ht.1 (Fin.ext h)
    have hval := prevRoundStep_val i j ht.2 hne
    have hle : (prevRoundStep i t).val ≤ t.val := by
      rw [hval]; exact (prevRoundStep_lt i j ht.2 hne).le
    have hturn : Fin.ofNat n (prevRoundStep i t).val = i := by
      rw [hval]; exact fin_ofNat_round (t.val / n - 1) i
    simpa only [Equiv.coe_toEmbedding, hturn] using he (prevRoundStep i t) t hle

/-- Every round-robin allocation for nonnegative additive valuations is envy-free up to one
good. -/
theorem IsRoundRobinOrder.isEF1 {n : ℕ} [NeZero n] [Fintype α] [DecidableEq α]
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {v : Fin n → α → R} {e : Fin (Fintype.card α) ≃ α} (he : IsRoundRobinOrder v e)
    (hv : ∀ i g, 0 ≤ v i g) :
    IsEF1 (fun i A => ∑ g ∈ A, v i g) (roundRobinAlloc e) := by
  refine isEF1_iff.2 fun i j => ?_
  rcases lt_or_ge j.val (Fintype.card α) with hj | hj
  · refine Or.inr ⟨e ⟨j.val, hj⟩, ?_, he.sum_erase_roundZero_le i j (hv i) hj⟩
    rw [mem_bundle_roundRobinAlloc_iff, Equiv.symm_apply_apply]
    exact Nat.mod_eq_of_lt j.isLt
  · refine Or.inl ?_
    rw [bundle_roundRobinAlloc_eq_map, playerSteps_eq_empty_of_le hj, Finset.map_empty,
      Finset.sum_empty]
    exact Finset.sum_nonneg fun g _ => hv i g

end EnvyFree

section Existence

private theorem exists_max_of_total [Preorder R] [@Std.Total R (· ≤ ·)]
    {S : Finset α} (hS : S.Nonempty) (f : α → R) :
    ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun y hy => by
        rw [Finset.mem_singleton.1 hy]⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs
      rcases total_of (· ≤ ·) (f a) (f m) with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hys
        · exact ham
        · exact hmax y hys
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hys
        · exact le_rfl
        · exact (hmax y hys).trans hma

private def equivFinSuccOfMem [DecidableEq α] {k : ℕ} {S : Finset α} {g₀ : α}
    (hg₀ : g₀ ∈ S) (e' : Fin k ≃ {x // x ∈ S.erase g₀}) :
    Fin (k + 1) ≃ {x // x ∈ S} where
  toFun := Fin.cases ⟨g₀, hg₀⟩ fun i => ⟨(e' i).val, Finset.mem_of_mem_erase (e' i).prop⟩
  invFun x := if hx : x.val = g₀ then 0 else (e'.symm ⟨x.val, Finset.mem_erase.2 ⟨hx, x.prop⟩⟩).succ
  left_inv := Fin.cases (by simp) fun i => by
    have hne : (e' i).val ≠ g₀ := (Finset.mem_erase.1 (e' i).prop).1
    simp [hne]
  right_inv x := by
    by_cases hx : x.val = g₀
    · apply Subtype.ext; simp [hx]
    · apply Subtype.ext; simp [hx]

private theorem exists_greedy_order_on [Preorder R] [@Std.Total R (· ≤ ·)]
    (v : ι → α → R) :
    ∀ (k : ℕ) (S : Finset α), S.card = k → ∀ turn : ℕ → ι,
      ∃ e : Fin k ≃ {x // x ∈ S},
        ∀ s t : Fin k, s ≤ t → v (turn s.val) (e t).val ≤ v (turn s.val) (e s).val := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS _
    have hempty : IsEmpty {x // x ∈ S} :=
      ⟨fun x => Nat.not_lt_zero _ (hS ▸ Finset.card_pos.2 ⟨x.val, x.prop⟩)⟩
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) {x // x ∈ S}, fun s => Fin.elim0 s⟩
  | succ k ih =>
    intro S hS turn
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨g₀, hg₀, hmax⟩ := exists_max_of_total hne (v (turn 0))
    have hS' : (S.erase g₀).card = k := by
      have := Finset.card_erase_of_mem hg₀; omega
    obtain ⟨e', he'⟩ := ih (S.erase g₀) hS' fun t => turn (t + 1)
    refine ⟨equivFinSuccOfMem hg₀ e', fun s => Fin.cases ?_ (fun s' t hst => ?_) s⟩
    · intro t _
      simpa [equivFinSuccOfMem] using hmax (equivFinSuccOfMem hg₀ e' t).val
        (equivFinSuccOfMem hg₀ e' t).prop
    · rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
      · exact False.elim (Nat.not_lt_zero s'.val hst)
      · have hle : s' ≤ t' := Nat.le_of_succ_le_succ hst
        simpa [equivFinSuccOfMem] using he' s' t' hle

/-- Every valuation profile into a total preorder admits a round-robin picking order. -/
theorem exists_isRoundRobinOrder {n : ℕ} [NeZero n] [Fintype α] [Preorder R]
    [@Std.Total R (· ≤ ·)] (v : Fin n → α → R) :
    ∃ e : Fin (Fintype.card α) ≃ α, IsRoundRobinOrder v e := by
  obtain ⟨e₀, he₀⟩ := exists_greedy_order_on v (Fintype.card α) Finset.univ
    Finset.card_univ (Fin.ofNat n)
  let univEquiv : {x // x ∈ (Finset.univ : Finset α)} ≃ α :=
    ⟨Subtype.val, fun g => ⟨g, Finset.mem_univ g⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e₀.trans univEquiv, fun s t hst => he₀ s t hst⟩

/-- A chosen round-robin picking order for valuations `v : Fin n → α → R`. -/
noncomputable def roundRobinOrder {n : ℕ} [NeZero n] [Fintype α] [Preorder R]
    [@Std.Total R (· ≤ ·)] (v : Fin n → α → R) : Fin (Fintype.card α) ≃ α :=
  Classical.choose (exists_isRoundRobinOrder v)

/-- `roundRobinOrder v` satisfies `IsRoundRobinOrder v`. -/
theorem isRoundRobinOrder_roundRobinOrder {n : ℕ} [NeZero n] [Fintype α] [Preorder R]
    [@Std.Total R (· ≤ ·)] (v : Fin n → α → R) :
    IsRoundRobinOrder v (roundRobinOrder v) :=
  Classical.choose_spec (exists_isRoundRobinOrder v)

/-- **Balanced EF1 allocations for additive valuations.** With at least one player, finitely many
goods, and nonnegative additive valuations into a totally preordered additive commutative monoid,
some allocation of all the goods is both envy-free up to one good and balanced (any two players'
bundle sizes differ by at most one). -/
theorem exists_isEF1_balanced [DecidableEq ι] [Nonempty ι] [Fintype α] [DecidableEq α]
    [AddCommMonoid R] [Preorder R] [@Std.Total R (· ≤ ·)] [IsOrderedAddMonoid R]
    (v : ι → α → R) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a : α → ι, IsEF1 (fun i A => ∑ g ∈ A, v i g) a ∧
      ∀ i j, (bundle a i).card ≤ (bundle a j).card + 1 := by
  by_cases hfin : Finite ι
  · have : Fintype ι := Fintype.ofFinite ι
    let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
    let v' : Fin (Fintype.card ι) → α → R := fun k g => v (σ.symm k) g
    let e := roundRobinOrder v'
    have he : IsRoundRobinOrder v' e := isRoundRobinOrder_roundRobinOrder v'
    have hef1 := he.isEF1 fun k g => hv (σ.symm k) g
    refine ⟨σ.symm ∘ roundRobinAlloc e, isEF1_iff.2 fun i j => ?_, fun i j => ?_⟩
    · simpa only [bundle_equiv_comp, Equiv.symm_symm, v', Equiv.symm_apply_apply] using
        isEF1_iff.1 hef1 (σ i) (σ j)
    · simpa only [bundle_equiv_comp, Equiv.symm_symm] using
        card_bundle_roundRobinAlloc_le e (σ i) (σ j)
  · have : Infinite ι := ⟨hfin⟩
    let a : α → ι := fun g => Infinite.natEmbedding ι (Fintype.equivFin α g).val
    have ha : Function.Injective a :=
      (Infinite.natEmbedding ι).injective.comp
        (Fin.val_injective.comp (Fintype.equivFin α).injective)
    refine ⟨a, isEF1_of_injective (fun i B => by
      simpa only [Finset.sum_empty] using Finset.sum_nonneg fun g _ => hv i g) ha, fun i j => ?_⟩
    have hcard : (bundle a i).card ≤ 1 := Finset.card_le_one.2 fun g₁ hg₁ g₂ hg₂ =>
      ha ((mem_bundle.1 hg₁).trans (mem_bundle.1 hg₂).symm)
    exact hcard.trans (Nat.le_add_left 1 _)

end Existence

section SharpnessChecks

/-! ### Sharpness checks -/

/-- Nonnegativity of `v` is necessary: with two players and one good valued `-1` by both,
no allocation is EF1. -/
example : ¬ ∃ a : Fin 1 → Fin 2,
    IsEF1 (fun _ A => ∑ _g ∈ A, (-1 : ℤ)) a := by
  rintro ⟨a, ha⟩
  let i : Fin 2 := a 0
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : j ≠ i := by
    change (if i = 0 then (1 : Fin 2) else 0) ≠ i
    split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  have hbi : bundle a i = {0} := by
    ext g; rw [Fin.eq_zero g, mem_bundle, Finset.mem_singleton]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hbj : bundle a j = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun g hg => hij ?_
    rw [Fin.eq_zero g, mem_bundle] at hg
    exact hg.symm
  rcases isEF1_iff.1 ha i j with hle | ⟨g, hg, _⟩
  · simp [hbi, hbj] at hle
  · simp [hbj] at hg

/-- Nonemptiness of the player set is necessary when there is at least one good. -/
example : ¬ ∃ a : Fin 1 → Fin 0,
    IsEF1 (fun _ A => ∑ _g ∈ A, (0 : ℤ)) a :=
  fun ⟨a, _⟩ => Fin.elim0 (a 0)

/-- Totality of the order on `R` is necessary: with nonnegative values `(2, 0), (1, 1), (0, 2)`
in the product partial order `ℕ × ℕ`, two identical players have no EF1 allocation. -/
example : ¬ ∃ a : Fin 3 → Fin 2,
    IsEF1 (fun _ A => ∑ g ∈ A,
      (match g with | 0 => (2, 0) | 1 => (1, 1) | 2 => (0, 2) : ℕ × ℕ)) a := by
  rintro ⟨a, ha⟩
  set v : Fin 3 → ℕ × ℕ := fun g => match g with | 0 => (2, 0) | 1 => (1, 1) | 2 => (0, 2)
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
    ext g; match g with | 0 | 1 | 2 => simp
  have hsum3 : ∀ f : Fin 3 → ℕ × ℕ, ∑ g : Fin 3, f g = f 0 + (f 1 + f 2) := fun f => by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsum : ∀ i, ∑ g ∈ bundle a i, v g = ∑ g : Fin 3, if a g = i then v g else 0 := fun i => by
    rw [bundle_def, Finset.sum_filter]
  have herase : ∀ j g, ∑ h ∈ (bundle a j).erase g, v h =
      ∑ h : Fin 3, if h ≠ g ∧ a h = j then v h else 0 := fun j g => by
    rw [← Finset.sum_filter]; congr 1; ext h; simp [mem_bundle]
  have hbad : ∀ i j : Fin 2,
      (∑ g : Fin 3, if a g = j then v g else 0) ≤ (∑ g : Fin 3, if a g = i then v g else 0) ∨
      ∃ g : Fin 3, a g = j ∧
        (∑ h : Fin 3, if h ≠ g ∧ a h = j then v h else 0) ≤
          (∑ h : Fin 3, if a h = i then v h else 0) := fun i j => by
    simpa only [hsum, herase, mem_bundle] using isEF1_iff.1 ha i j
  have heq : a = fun g => match g with | 0 => a 0 | 1 => a 1 | 2 => a 2 := by
    funext g; match g with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [heq] at hbad
  simp only [hsum3] at hbad
  generalize a 0 = c0, a 1 = c1, a 2 = c2 at hbad
  revert hbad
  match c0, c1, c2 with
  | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1
  | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => decide

/-- Concrete check with two players and three goods valued `1` each: giving all three goods to
player `0` is neither balanced nor EF1, while round-robin gives bundle sizes `2` and `1` and is
both balanced and EF1. -/
example :
    (¬ IsEF1 (fun (_ : Fin 2) A => ∑ _g ∈ A, (1 : ℤ)) (fun _ : Fin 3 => (0 : Fin 2))) ∧
    (¬ ∀ i j : Fin 2, (bundle (fun _ : Fin 3 => (0 : Fin 2)) i).card ≤
      (bundle (fun _ : Fin 3 => (0 : Fin 2)) j).card + 1) ∧
    (let a := roundRobinAlloc (n := 2) (finCongr (Fintype.card_fin 3))
     IsEF1 (fun (_ : Fin 2) A => ∑ _g ∈ A, (1 : ℤ)) a ∧
     (bundle a 0).card = 2 ∧ (bundle a 1).card = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases isEF1_iff.1 h 1 0 with hle | ⟨g, hg, hle⟩
    · simp [bundle_def] at hle
    · have hcard := Finset.card_erase_of_mem hg
      simp [bundle_def] at hcard hle
  · intro h
    have := h 0 1
    simp [bundle_def] at this
  · let a := roundRobinAlloc (n := 2) (finCongr (Fintype.card_fin 3))
    refine ⟨IsRoundRobinOrder.isEF1 (v := fun (_ : Fin 2) (_ : Fin 3) => (1 : ℤ))
      (fun _ _ _ => le_rfl) (fun _ _ => zero_le_one), ?_, ?_⟩
    · have hb0 : bundle a 0 = {0, 2} := by
        ext g; simp only [mem_bundle_roundRobinAlloc_iff, Finset.mem_insert,
          Finset.mem_singleton, a, finCongr_symm, finCongr_apply, Fin.val_cast]
        match g with | 0 | 1 | 2 => decide
      rw [hb0]; decide
    · have hb1 : bundle a 1 = {1} := by
        ext g; simp only [mem_bundle_roundRobinAlloc_iff, Finset.mem_singleton, a,
          finCongr_symm, finCongr_apply, Fin.val_cast]
        match g with | 0 | 1 | 2 => decide
      rw [hb1]; decide

end SharpnessChecks

end TauCeti.FairDivision
