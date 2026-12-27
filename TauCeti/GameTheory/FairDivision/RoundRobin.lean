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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite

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
* `TauCeti.FairDivision.card_bundle_roundRobinAlloc`,
  `TauCeti.FairDivision.bundle_roundRobinAlloc_eq_empty_iff`,
  `TauCeti.FairDivision.card_bundle_roundRobinAlloc_le_add_one`,
  `TauCeti.FairDivision.card_bundle_roundRobinAlloc_le_of_le`: exact bundle sizes, emptiness,
  balancedness, and monotonicity in turn order for every round-robin allocation.
* `TauCeti.FairDivision.IsRoundRobinOrder.sum_bundle_le_of_le`,
  `TauCeti.FairDivision.IsRoundRobinOrder.sum_erase_roundZero_le`,
  `TauCeti.FairDivision.IsRoundRobinOrder.isEF1`: envy comparison and EF1 for round-robin
  allocations under additive valuations.
* `TauCeti.FairDivision.exists_isRoundRobinOrder`, `TauCeti.FairDivision.roundRobinOrder`:
  existence and choice of a round-robin picking order for valuations into a total preorder.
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

/-- A picking order `e : Fin m ≃ α` is a round-robin picking order for valuations
`v : Fin n → α → R` if at every step `s`, the active player `Fin.ofNat n s.val` values its picked
good `e s` at least as much as every good `e t` picked at or after step `s`. -/
def IsRoundRobinOrder {n m : ℕ} [NeZero n] [LE R]
    (v : Fin n → α → R) (e : Fin m ≃ α) : Prop :=
  ∀ s t : Fin m, s ≤ t →
    v (Fin.ofNat n s.val) (e t) ≤ v (Fin.ofNat n s.val) (e s)

/-- Characterization of `IsRoundRobinOrder` in terms of picking steps. -/
theorem isRoundRobinOrder_iff {n m : ℕ} [NeZero n] [LE R]
    {v : Fin n → α → R} {e : Fin m ≃ α} :
    IsRoundRobinOrder v e ↔
      ∀ s t : Fin m, s ≤ t →
        v (Fin.ofNat n s.val) (e t) ≤ v (Fin.ofNat n s.val) (e s) :=
  .rfl

/-- The round-robin allocation for `n` players determined by a picking order `e : Fin m ≃ α`:
good `g` is assigned to the player whose turn it was when `g` was picked. -/
def roundRobinAlloc (n : ℕ) [NeZero n] {m : ℕ} (e : Fin m ≃ α) (g : α) : Fin n :=
  Fin.ofNat n (e.symm g).val

/-- Evaluation of `roundRobinAlloc` at a good `g`. -/
@[simp]
theorem roundRobinAlloc_apply {n m : ℕ} [NeZero n] (e : Fin m ≃ α) (g : α) :
    roundRobinAlloc n e g = Fin.ofNat n (e.symm g).val := by
  rfl

section RoundLemmas

private theorem fin_ofNat_round {n : ℕ} [NeZero n] (r : ℕ) (i : Fin n) :
    Fin.ofNat n (r * n + i.val) = i := by
  apply Fin.ext
  rw [Fin.val_ofNat, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- A good lies in player `i`'s bundle under `roundRobinAlloc n e` iff it was picked on a step
congruent to `i` modulo `n`. -/
theorem mem_bundle_roundRobinAlloc_iff {n m : ℕ} [NeZero n] [Fintype α]
    (e : Fin m ≃ α) (i : Fin n) (g : α) :
    g ∈ bundle (roundRobinAlloc n e) i ↔ (e.symm g).val % n = i.val := by
  rw [mem_bundle, roundRobinAlloc_apply, Fin.ext_iff, Fin.val_ofNat]

/-- Player `i` receives the good picked at step `r * n + i` (its round-`r` good). -/
theorem roundRobinAlloc_apply_round {n m : ℕ} [NeZero n] (e : Fin m ≃ α)
    (r : ℕ) (i : Fin n) (h : r * n + i.val < m) :
    roundRobinAlloc n e (e ⟨r * n + i.val, h⟩) = i := by
  rw [roundRobinAlloc_apply, Equiv.symm_apply_apply]
  exact fin_ofNat_round r i

/-- In a round-robin picking order, player `i` prefers its round-`r` good to every good picked
at or after step `r * n + i`. -/
theorem IsRoundRobinOrder.le_round_of_le {n m : ℕ} [NeZero n] [LE R]
    {v : Fin n → α → R} {e : Fin m ≃ α} (he : IsRoundRobinOrder v e)
    (r : ℕ) (i : Fin n) (h : r * n + i.val < m)
    (t : Fin m) (ht : r * n + i.val ≤ t.val) :
    v i (e t) ≤ v i (e ⟨r * n + i.val, h⟩) := by
  have hle := isRoundRobinOrder_iff.1 he ⟨r * n + i.val, h⟩ t ht
  rwa [fin_ofNat_round r i] at hle

/-- In a round-robin picking order, player `i` prefers its round-`r` good to player `j`'s
round-`(r + 1)` good. -/
theorem IsRoundRobinOrder.round_succ_le_round {n m : ℕ} [NeZero n] [LE R]
    {v : Fin n → α → R} {e : Fin m ≃ α} (he : IsRoundRobinOrder v e)
    (r : ℕ) (i j : Fin n) (hj : (r + 1) * n + j.val < m) :
    v i (e ⟨(r + 1) * n + j.val, hj⟩) ≤
      v i (e ⟨r * n + i.val, by
        have := i.isLt; rw [Nat.add_mul, Nat.one_mul] at hj; omega⟩) :=
  he.le_round_of_le r i (by have := i.isLt; rw [Nat.add_mul, Nat.one_mul] at hj; omega)
    ⟨(r + 1) * n + j.val, hj⟩
    (by dsimp only; have := i.isLt; rw [Nat.add_mul, Nat.one_mul]; omega)

/-- If `i ≤ j` in the round-robin order, player `i` prefers its round-`r` good to player `j`'s
round-`r` good. -/
theorem IsRoundRobinOrder.round_le_round_of_le {n m : ℕ} [NeZero n] [LE R]
    {v : Fin n → α → R} {e : Fin m ≃ α} (he : IsRoundRobinOrder v e)
    (r : ℕ) {i j : Fin n} (hij : i ≤ j) (hj : r * n + j.val < m) :
    v i (e ⟨r * n + j.val, hj⟩) ≤
      v i (e ⟨r * n + i.val, Nat.lt_of_le_of_lt (Nat.add_le_add_left hij _) hj⟩) :=
  he.le_round_of_le r i (Nat.lt_of_le_of_lt (Nat.add_le_add_left hij _) hj)
    ⟨r * n + j.val, hj⟩ (Nat.add_le_add_left hij _)

end RoundLemmas

section Balance

private def roundCount (m : ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  m / n + if i.val < m % n then 1 else 0

private theorem round_lt_iff_lt_roundCount {m n : ℕ} (r : ℕ) (i : Fin n) :
    r * n + i.val < m ↔ r < roundCount m i := by
  have hmod : m % n < n := Nat.mod_lt m i.pos
  have hdiv : m / n * n + m % n = m := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hi : i.val < n := i.isLt
  dsimp [roundCount]
  rcases lt_trichotomy r (m / n) with hlt | rfl | hgt
  · have h1 : r * n + i.val < m := by
      calc r * n + i.val < (r + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ m / n * n := Nat.mul_le_mul_right n hlt
        _ ≤ m := by omega
    exact iff_of_true h1 (by split_ifs <;> omega)
  · split_ifs <;> omega
  · have h1 : m < r * n + i.val := by
      calc m < (m / n + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ r * n := Nat.mul_le_mul_right n hgt
        _ ≤ r * n + i.val := Nat.le_add_right _ _
    exact iff_of_false (not_lt.2 h1.le) (by split_ifs <;> omega)

private def roundGood {n m : ℕ} (e : Fin m ≃ α) (i : Fin n) : Fin (roundCount m i) ↪ α :=
  ⟨fun r => e ⟨r.val * n + i.val, (round_lt_iff_lt_roundCount r.val i).2 r.isLt⟩,
    fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_right i.pos
      (Nat.add_right_cancel (congrArg Fin.val (e.injective h))))⟩

private theorem roundGood_apply {n m : ℕ} (e : Fin m ≃ α) (i : Fin n) (r : Fin (roundCount m i)) :
    roundGood e i r = e ⟨r.val * n + i.val, (round_lt_iff_lt_roundCount r.val i).2 r.isLt⟩ :=
  rfl

private theorem bundle_roundRobinAlloc_eq_map {n m : ℕ} [NeZero n] [Fintype α]
    (e : Fin m ≃ α) (i : Fin n) :
    bundle (roundRobinAlloc n e) i = Finset.univ.map (roundGood e i) := by
  ext g
  simp only [mem_bundle_roundRobinAlloc_iff, Finset.mem_map, Finset.mem_univ, true_and,
    roundGood_apply]
  constructor
  · intro h
    have hlt : (e.symm g).val / n * n + i.val < m := by
      rw [Nat.mul_comm, ← h, Nat.div_add_mod]; exact (e.symm g).isLt
    refine ⟨⟨(e.symm g).val / n, (round_lt_iff_lt_roundCount _ i).1 hlt⟩, ?_⟩
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    dsimp
    rw [Nat.mul_comm, ← h, Nat.div_add_mod]
  · rintro ⟨r, rfl⟩
    rw [Equiv.symm_apply_apply, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Exact size of player `i`'s bundle under `roundRobinAlloc n e`. -/
theorem card_bundle_roundRobinAlloc {n m : ℕ} [NeZero n] [Fintype α]
    (e : Fin m ≃ α) (i : Fin n) :
    (bundle (roundRobinAlloc n e) i).card = m / n + if i.val < m % n then 1 else 0 := by
  rw [bundle_roundRobinAlloc_eq_map, Finset.card_map, Finset.card_fin, roundCount]

/-- Player `i`'s bundle under `roundRobinAlloc n e` is empty iff there are at most `i` goods. -/
theorem bundle_roundRobinAlloc_eq_empty_iff {n m : ℕ} [NeZero n] [Fintype α]
    (e : Fin m ≃ α) (i : Fin n) :
    bundle (roundRobinAlloc n e) i = ∅ ↔ m ≤ i.val := by
  rw [← Finset.card_eq_zero, bundle_roundRobinAlloc_eq_map, Finset.card_map, Finset.card_fin,
    ← Nat.le_zero, ← not_lt, ← round_lt_iff_lt_roundCount 0 i, Nat.zero_mul, Nat.zero_add, not_lt]

/-- Every round-robin allocation is balanced: any two players' bundle sizes differ by at most
one. -/
theorem card_bundle_roundRobinAlloc_le_add_one {n m : ℕ} [NeZero n] [Fintype α]
    (e : Fin m ≃ α) (i j : Fin n) :
    (bundle (roundRobinAlloc n e) i).card ≤ (bundle (roundRobinAlloc n e) j).card + 1 := by
  rw [card_bundle_roundRobinAlloc, card_bundle_roundRobinAlloc]
  split_ifs <;> omega

/-- Earlier players in the round-robin order receive at least as many goods as later players. -/
theorem card_bundle_roundRobinAlloc_le_of_le {n m : ℕ} [NeZero n] [Fintype α]
    (e : Fin m ≃ α) {i j : Fin n} (hij : i ≤ j) :
    (bundle (roundRobinAlloc n e) j).card ≤ (bundle (roundRobinAlloc n e) i).card := by
  rw [card_bundle_roundRobinAlloc, card_bundle_roundRobinAlloc]
  split_ifs <;> omega

end Balance

section EnvyFree

/-- If `i ≤ j` in the round-robin order and player `i` values every good in its own bundle
nonnegatively, then player `i` does not envy player `j` at all. -/
theorem IsRoundRobinOrder.sum_bundle_le_of_le {n m : ℕ} [NeZero n] [Fintype α]
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {v : Fin n → α → R} {e : Fin m ≃ α} (he : IsRoundRobinOrder v e)
    {i j : Fin n} (hij : i ≤ j)
    (hv : ∀ g ∈ bundle (roundRobinAlloc n e) i, 0 ≤ v i g) :
    ∑ g ∈ bundle (roundRobinAlloc n e) j, v i g ≤ ∑ g ∈ bundle (roundRobinAlloc n e) i, v i g := by
  rw [bundle_roundRobinAlloc_eq_map, bundle_roundRobinAlloc_eq_map,
    Finset.sum_map, Finset.sum_map]
  have hk : roundCount m j ≤ roundCount m i := by
    dsimp [roundCount]; split_ifs <;> omega
  refine Finset.sum_le_sum_of_injOn (Fin.castLE hk) (Fin.castLE_injective hk).injOn
    (Finset.subset_univ _) (fun r _ => ?_) fun r _ _ => hv (roundGood e i r) ?_
  · simpa only [roundGood_apply, Fin.val_castLE] using he.round_le_round_of_le r.val hij _
  · rw [bundle_roundRobinAlloc_eq_map]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ r)

/-- In any round-robin allocation, if player `i` values every good in its own bundle nonnegatively,
removing player `j`'s round-`0` good from `j`'s bundle eliminates any envy of `i` toward `j`. -/
theorem IsRoundRobinOrder.sum_erase_roundZero_le {n m : ℕ} [NeZero n] [Fintype α] [DecidableEq α]
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {v : Fin n → α → R} {e : Fin m ≃ α} (he : IsRoundRobinOrder v e)
    (i j : Fin n) (hv : ∀ g ∈ bundle (roundRobinAlloc n e) i, 0 ≤ v i g) (hj : j.val < m) :
    ∑ g ∈ (bundle (roundRobinAlloc n e) j).erase (e ⟨j.val, hj⟩), v i g ≤
      ∑ g ∈ bundle (roundRobinAlloc n e) i, v i g := by
  have hpos : 0 < roundCount m j := (round_lt_iff_lt_roundCount 0 j).1 (by simpa using hj)
  have hjk : roundCount m j = roundCount m j - 1 + 1 := (Nat.sub_add_cancel hpos).symm
  have hk : roundCount m j - 1 ≤ roundCount m i :=
    Nat.sub_le_of_le_add (by simp only [roundCount]; split_ifs <;> omega)
  have h0 : roundGood e j ⟨0, hpos⟩ = e ⟨j.val, hj⟩ := by
    rw [roundGood_apply]; simp
  have h0' : (finCongr hjk.symm).toEmbedding 0 = ⟨0, hpos⟩ := Fin.ext rfl
  have herase : (Finset.univ : Finset (Fin (roundCount m j))).erase ⟨0, hpos⟩ =
      (Finset.univ.map (Fin.succEmb (roundCount m j - 1))).map (finCongr hjk.symm).toEmbedding := by
    rw [← Finset.map_univ_equiv (finCongr hjk.symm), Fin.univ_succ, Finset.map_cons,
      Finset.cons_eq_insert, h0', Finset.erase_insert (by simp [← h0'])]
    dsimp [Fin.succEmb]
  rw [bundle_roundRobinAlloc_eq_map e j, ← h0, ← Finset.map_erase, herase,
    bundle_roundRobinAlloc_eq_map e i, Finset.sum_map, Finset.sum_map, Finset.sum_map,
    Finset.sum_map]
  refine Finset.sum_le_sum_of_injOn (Fin.castLE hk) (Fin.castLE_injective hk).injOn
    (Finset.subset_univ _) (fun r _ => ?_) fun r _ _ => hv (roundGood e i r) ?_
  · simpa only [roundGood_apply, Equiv.coe_toEmbedding, finCongr_apply, Fin.coe_succEmb,
      Fin.val_cast, Fin.val_succ, Fin.val_castLE] using he.round_succ_le_round r.val i j _
  · rw [bundle_roundRobinAlloc_eq_map]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ r)

/-- Every round-robin allocation in which each good has nonnegative value to its recipient is
envy-free up to one good. -/
theorem IsRoundRobinOrder.isEF1 {n m : ℕ} [NeZero n] [Fintype α] [DecidableEq α]
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {v : Fin n → α → R} {e : Fin m ≃ α} (he : IsRoundRobinOrder v e)
    (hv : ∀ g, 0 ≤ v (roundRobinAlloc n e g) g) :
    IsEF1 (fun i A => ∑ g ∈ A, v i g) (roundRobinAlloc n e) := by
  have hbi : ∀ i, ∀ g ∈ bundle (roundRobinAlloc n e) i, 0 ≤ v i g := fun i g hg =>
    mem_bundle.1 hg ▸ hv g
  refine isEF1_iff.2 fun i j => ?_
  rcases lt_or_ge j.val m with hj | hj
  · refine Or.inr ⟨e ⟨j.val, hj⟩, ?_, he.sum_erase_roundZero_le i j (hbi i) hj⟩
    rw [mem_bundle_roundRobinAlloc_iff, Equiv.symm_apply_apply]
    exact Nat.mod_eq_of_lt j.isLt
  · refine Or.inl ?_
    rw [(bundle_roundRobinAlloc_eq_empty_iff e j).2 hj, Finset.sum_empty]
    exact Finset.sum_nonneg (hbi i)

end EnvyFree

section Existence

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
    obtain ⟨g₀, hg₀, hmax⟩ := S.exists_maximalFor (v (turn 0)) hne
    have hS' : (S.erase g₀).card = k := by
      have := Finset.card_erase_of_mem hg₀; omega
    obtain ⟨e', he'⟩ := ih (S.erase g₀) hS' fun t => turn (t + 1)
    let e : Fin (k + 1) ≃ {x // x ∈ S} :=
      (finSuccEquiv k).trans ((Equiv.optionCongr e').trans
        ((Finset.subtypeInsertEquivOption (Finset.notMem_erase g₀ S)).symm.trans
          (Equiv.subtypeEquivRight fun x => by rw [Finset.insert_erase hg₀])))
    refine ⟨e, fun s => Fin.cases ?_ (fun s' t hst => ?_) s⟩
    · intro t _
      have he0 : (e 0).val = g₀ := by simp [e, Finset.subtypeInsertEquivOption]
      rw [he0]
      exact (total_of (· ≤ ·) _ _).elim id (hmax (e t).prop)
    · rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
      · exact False.elim (Nat.not_lt_zero s'.val hst)
      · have hesucc (r : Fin k) : (e r.succ).val = (e' r).val := by
          simp [e, Finset.subtypeInsertEquivOption]
        rw [hesucc, hesucc]
        exact he' s' t' (Nat.le_of_succ_le_succ hst)

/-- Every valuation profile into a total preorder admits a round-robin picking order. -/
theorem exists_isRoundRobinOrder {n : ℕ} [NeZero n] [Fintype α] [Preorder R]
    [@Std.Total R (· ≤ ·)] (v : Fin n → α → R) :
    ∃ e : Fin (Fintype.card α) ≃ α, IsRoundRobinOrder v e := by
  obtain ⟨e₀, he₀⟩ := exists_greedy_order_on v (Fintype.card α) Finset.univ
    Finset.card_univ (Fin.ofNat n)
  exact ⟨e₀.trans (Equiv.subtypeUnivEquiv Finset.mem_univ),
    isRoundRobinOrder_iff.2 fun s t hst => he₀ s t hst⟩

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
    have hef1 := he.isEF1 fun g => hv _ g
    refine ⟨σ.symm ∘ roundRobinAlloc (Fintype.card ι) e, isEF1_iff.2 fun i j => ?_, fun i j => ?_⟩
    · simpa only [bundle_equiv_comp, Equiv.symm_symm, v', Equiv.symm_apply_apply] using
        isEF1_iff.1 hef1 (σ i) (σ j)
    · simpa only [bundle_equiv_comp, Equiv.symm_symm] using
        card_bundle_roundRobinAlloc_le_add_one e (σ i) (σ j)
  · have : Infinite ι := ⟨hfin⟩
    let a : α ↪ ι := (Fintype.equivFin α).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding ι))
    refine ⟨a, isEF1_of_injective (fun i B => by
      simpa only [Finset.sum_empty] using Finset.sum_nonneg fun g _ => hv i g) a.injective,
      fun i j => ?_⟩
    have hcard : (bundle a i).card ≤ 1 := Finset.card_le_one.2 fun g₁ hg₁ g₂ hg₂ =>
      a.injective ((mem_bundle.1 hg₁).trans (mem_bundle.1 hg₂).symm)
    exact hcard.trans (Nat.le_add_left 1 _)

end Existence

section SharpnessChecks

/-! ### Sharpness checks -/

-- Nonnegativity of `v` is necessary: with two players and one good valued `-1` by both,
-- no allocation is EF1.
example : ¬ ∃ a : Fin 1 → Fin 2,
    IsEF1 (fun _ A => ∑ _g ∈ A, (-1 : ℤ)) a := by
  rintro ⟨a, ha⟩
  let i : Fin 2 := a 0
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : j ≠ i := by
    change (if i = 0 then (1 : Fin 2) else 0) ≠ i
    match i with | 0 | 1 => decide
  have hbi : bundle a i = {0} := by
    ext g; rw [Fin.eq_zero g, mem_bundle, Finset.mem_singleton]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hbj : bundle a j = ∅ := Finset.eq_empty_of_forall_notMem fun g hg =>
    hij (by rw [Fin.eq_zero g, mem_bundle] at hg; exact hg.symm)
  rcases isEF1_iff.1 ha i j with hle | ⟨g, hg, _⟩
  · simp [hbi, hbj] at hle
  · simp [hbj] at hg

-- Nonemptiness of the player set is necessary when there is at least one good.
example : ¬ ∃ a : Fin 1 → Fin 0,
    IsEF1 (fun _ A => ∑ _g ∈ A, (0 : ℕ)) a :=
  fun ⟨a, _⟩ => Fin.elim0 (a 0)

-- Totality of the order on `R` is necessary: with nonnegative values `(2, 0), (1, 1), (0, 2)`
-- in the product partial order `ℕ × ℕ`, two identical players have no EF1 allocation.
example : ¬ ∃ a : Fin 3 → Fin 2,
    IsEF1 (fun _ A => ∑ g ∈ A,
      (match g with | 0 => (2, 0) | 1 => (1, 1) | 2 => (0, 2) : ℕ × ℕ)) a := by
  rintro ⟨a, ha⟩
  set v : Fin 3 → ℕ × ℕ := fun g => match g with | 0 => (2, 0) | 1 => (1, 1) | 2 => (0, 2)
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
    funext g; match g with | 0 | 1 | 2 => rfl
  rw [heq] at hbad
  simp only [Fin.sum_univ_three] at hbad
  generalize a 0 = c0, a 1 = c1, a 2 = c2 at hbad
  revert hbad
  match c0, c1, c2 with
  | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1
  | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => decide

-- Concrete check with two players and three goods valued `1` each: giving all three goods to
-- player `0` is neither balanced nor EF1, while round-robin gives bundle sizes `2` and `1` and is
-- both balanced and EF1.
example :
    (¬ IsEF1 (fun (_ : Fin 2) A => ∑ _g ∈ A, (1 : ℕ)) (fun _ : Fin 3 => (0 : Fin 2))) ∧
    (¬ ∀ i j : Fin 2, (bundle (fun _ : Fin 3 => (0 : Fin 2)) i).card ≤
      (bundle (fun _ : Fin 3 => (0 : Fin 2)) j).card + 1) ∧
    (let a := roundRobinAlloc 2 (Equiv.refl (Fin 3))
     IsEF1 (fun (_ : Fin 2) A => ∑ _g ∈ A, (1 : ℕ)) a ∧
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
  · refine ⟨IsRoundRobinOrder.isEF1 (v := fun (_ : Fin 2) (_ : Fin 3) => (1 : ℕ))
      (isRoundRobinOrder_iff.2 fun _ _ _ => le_rfl) (fun _ => zero_le_one), ?_, ?_⟩
    · rw [card_bundle_roundRobinAlloc]; decide
    · rw [card_bundle_roundRobinAlloc]; decide

end SharpnessChecks

end TauCeti.FairDivision
