/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import TauCeti.Combinatorics.ComparisonTree.Selection
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Finding the second smallest item

`TauCeti.isComparisonComplexity_second` gives the exact worst-case number of comparisons:
`n + ⌈log₂ n⌉ - 2` for `n ≥ 2`. A balanced knockout tournament leaves only the opponents
beaten directly by its winner to scan with `CompTree.scanMin`.

For the lower bound we use a variant of Kislitsyn's adversary. Each undefeated item `i` has
a set `L i` of possible runners-up that have lost only to `i`. Give `i` weight `2 ^ #(L i)`.
When two undefeated items meet, the heavier wins and doubles its weight, so the total weight
does not decrease. Any other comparison can at worst halve the total. At a correct leaf only
one undefeated item and at most one of its possible runners-up remain. Thus the number of
undefeated items plus the ceiling of the binary logarithm of the total weight drops by at most
one per comparison, from `n + ⌈log₂ n⌉` to at most two.

## References

* Sergey S. Kislitsyn, *On the selection of the k-th element of an ordered set by pairwise
  comparisons*, Sibirskii Matematicheskii Zhurnal 5 (1964), 557–564.
* Carnegie Mellon University, *Algorithms* (15-451), Fall 2011, Lecture 6, Claim 6.7 and
  §6.4.3 (dual problem, second largest).
* Jeff Erickson, *Algorithms*, Fall 2013, Lecture 13, Exercise 5.
-/

open Finset

namespace TauCeti.CompTree

variable {n : ℕ}

/-! ### The adversary -/

-- `R a b` records a comparison in which `a` beat `b`. Only the contenders in `active`
-- need lists of possible runners-up. An injective key witnesses consistency of the answers.
private structure SecondState (n : ℕ) where
  R : Fin n → Fin n → Prop
  active : Finset (Fin n)
  losers : Fin n → Finset (Fin n)
  feasible : ∃ x : Fin n → ℕ, Function.Injective x ∧ ∀ a b, R a b → x a < x b
  live : active.Nonempty
  fresh : ∀ i ∈ active, ∀ a, ¬R a i
  lost : ∀ i ∈ active, ∀ j ∈ losers i, j ∉ active ∧ ∀ a, R a j → a = i

namespace SecondState

private def potential (s : SecondState n) : ℕ :=
  #s.active + Nat.clog 2 (∑ i ∈ s.active, 2 ^ #(s.losers i))

variable (s : SecondState n) {i j : Fin n}

-- Place `i` first and `j` next, keeping all other keys in their original order.
-- Taking `j = i` just places `i` first.
private theorem front (hi : i ∈ s.active) (hj : ∀ a, s.R a j → a = i) :
    ∃ x : Fin n → ℕ, Function.Injective x ∧ (∀ a b, s.R a b → x a < x b) ∧
      (∀ k ≠ i, x i < x k) ∧ ∀ k, x k < x j ↔ k = i ∧ i ≠ j := by
  obtain ⟨y, hy, hr⟩ := s.feasible
  let x (k : Fin n) := if k = i then 0 else if k = j then 1 else y k + 2
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    unfold x at hab
    split_ifs at hab <;> grind [Function.Injective]
  · intro a b hab
    have := hr a b hab
    have hbi : b ≠ i := fun h => s.fresh i hi a (h ▸ hab)
    have hbj : b = j → a = i := fun h => hj a (h ▸ hab)
    unfold x
    split_ifs <;> grind
  · intro k hk
    simp [x, hk]
    split <;> omega
  · intro k
    unfold x
    split_ifs <;> grind

-- A contender can beat any other item, regardless of earlier answers.
private theorem first (hi : i ∈ s.active) :
    ∃ x : Fin n → ℕ, Function.Injective x ∧ (∀ a b, s.R a b → x a < x b) ∧
      (∀ k ≠ i, x i < x k) ∧ #{k | x k < x i} = 0 := by
  obtain ⟨x, hx, hr, hfirst, hlt⟩ := s.front hi (j := i) fun k h => (s.fresh i hi k h).elim
  exact ⟨x, hx, hr, hfirst, by simp [hlt]⟩

private theorem terminal (a : Fin n)
    (ha : ∀ x : Fin n → ℕ, Function.Injective x → (∀ i j, s.R i j → x i < x j) →
      #{k | x k < x a} = 1) : s.potential ≤ 2 := by
  have second {i j} (hi : i ∈ s.active) (hj : ∀ k, s.R k j → k = i) (hne : i ≠ j) :
      j = a := by
    obtain ⟨x, hx, hr, -, hlt⟩ := s.front hi hj
    have hcard : #{k | x k < x j} = 1 := card_eq_one.mpr ⟨i, by ext; simp [hlt, hne]⟩
    apply (Tuple.sort x).symm.injective
    apply Fin.ext
    rw [Tuple.val_sort_symm_apply (fun _ h => hx h),
      Tuple.val_sort_symm_apply (fun _ h => hx h), hcard, ha x hx hr]
  have ne (i) (hi : i ∈ s.active) : i ≠ a := by
    obtain ⟨x, hx, hr, -, hzero⟩ := s.first hi
    rintro rfl
    exact Nat.zero_ne_one (hzero.symm.trans (ha x hx hr))
  obtain ⟨i, hi⟩ := s.live
  have hone : s.active = {i} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
    by_contra hji
    exact ne j hj (second hi (fun k h => (s.fresh j hj k h).elim) (Ne.symm hji))
  have hsub : s.losers i ⊆ {a} := by
    intro j hj
    obtain ⟨hout, hpred⟩ := s.lost i hi j hj
    exact mem_singleton.mpr (second hi hpred (fun h => hout (h ▸ hi)))
  have hcard : #(s.losers i) ≤ 1 := by simpa using card_le_card hsub
  simp [potential, hone, Nat.clog_pow _ _ (by decide : 1 < 2)]
  omega

-- A win against an undefeated opponent doubles the winner's weight.
private theorem merge_weight (hi : i ∈ s.active) (hj : j ∈ s.active) (hne : i ≠ j)
    (hw : #(s.losers j) ≤ #(s.losers i)) :
    (∑ k ∈ s.active, 2 ^ #(s.losers k) : ℕ) ≤
      ∑ k ∈ s.active.erase j, 2 ^ #((Function.update s.losers i (insert j (s.losers i))) k) := by
  have hij := mem_erase.mpr ⟨hne, hi⟩
  have hnew : j ∉ s.losers i := fun h => (s.lost i hi j h).1 hj
  simp only [Function.apply_update (fun _ (t : Finset (Fin n)) => (2 : ℕ) ^ #t)]
  rw [sum_update_of_mem hij, sdiff_singleton_eq_erase, card_insert_of_notMem hnew, pow_succ,
    ← add_sum_erase _ _ hj, ← add_sum_erase _ _ hij]
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  omega

-- Restrict to the branch in which `i` beats `j`, losing at most one unit of potential.
private def CanBeat (i j : Fin n) : Prop :=
  ∃ u : SecondState n, s.potential ≤ u.potential + 1 ∧
    ∀ x : Fin n → ℕ, (∀ a b, u.R a b → x a < x b) →
      (∀ a b, s.R a b → x a < x b) ∧ x i < x j

private theorem duel (hi : i ∈ s.active) (hj : j ∈ s.active) (hne : i ≠ j)
    (hw : #(s.losers j) ≤ #(s.losers i)) : s.CanBeat i j := by
  obtain ⟨x, hx, hr, hfirst, -⟩ := s.first hi
  let u : SecondState n := {
    R := fun a b => s.R a b ∨ (a = i ∧ b = j)
    active := s.active.erase j
    losers := Function.update s.losers i (insert j (s.losers i))
    feasible := ⟨x, hx, by grind⟩
    live := ⟨i, mem_erase.mpr ⟨hne, hi⟩⟩
    fresh := by
      intro k hk a
      obtain ⟨hkj, hk⟩ := mem_erase.mp hk
      exact not_or.mpr ⟨s.fresh k hk a, fun h => hkj h.2⟩
    lost := by
      intro k hk b hb
      have hk' := (mem_erase.mp hk).2
      by_cases h : k = i
      · subst k
        rw [Function.update_self] at hb
        rcases mem_insert.mp hb with rfl | hb
        · exact ⟨notMem_erase _ _, fun a h => h.elim (fun h => (s.fresh b hj a h).elim) And.left⟩
        · have := s.lost i hi b hb
          grind
      · rw [Function.update_of_ne h] at hb
        have := s.lost k hk' b hb
        grind }
  refine ⟨u, ?_, fun y hy => ⟨fun a b h => hy a b (.inl h), hy i j (.inr ⟨rfl, rfl⟩)⟩⟩
  have := Nat.clog_mono_right 2 (s.merge_weight hi hj hne hw)
  have := card_erase_add_one hj
  dsimp only [potential, u]
  omega

-- If the loser was already defeated, simply drop it from every shortlist.
private theorem discard (hj : j ∉ s.active) {x : Fin n → ℕ} (hx : Function.Injective x)
    (hr : ∀ a b, s.R a b → x a < x b) (hij : x i < x j) : s.CanBeat i j := by
  let u : SecondState n := {
    R := fun a b => s.R a b ∨ (a = i ∧ b = j)
    active := s.active
    losers := fun k => (s.losers k).erase j
    feasible := ⟨x, hx, by grind⟩
    live := s.live
    fresh := fun k hk a => not_or.mpr ⟨s.fresh k hk a, fun h => hj (h.2 ▸ hk)⟩
    lost := by
      intro k hk b hb
      obtain ⟨hbj, hb⟩ := mem_erase.mp hb
      have := s.lost k hk b hb
      grind }
  refine ⟨u, ?_, fun y hy => ⟨fun a b h => hy a b (.inl h), hy i j (.inr ⟨rfl, rfl⟩)⟩⟩
  unfold potential
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1 < 2) _))
  rw [Nat.mul_two, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← Nat.mul_two, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_iff_le_add.mp card_sub_one_le_card_erase)

private theorem step (hne : i ≠ j) : s.CanBeat i j ∨ s.CanBeat j i := by
  by_cases hi : i ∈ s.active
  · by_cases hj : j ∈ s.active
    · rcases le_total #(s.losers j) #(s.losers i) with h | h
      · exact .inl (s.duel hi hj hne h)
      · exact .inr (s.duel hj hi hne.symm h)
    obtain ⟨x, hx, hr, hfirst, -⟩ := s.first hi
    exact .inl (s.discard hj hx hr (hfirst j hne.symm))
  by_cases hj : j ∈ s.active
  · obtain ⟨x, hx, hr, hfirst, -⟩ := s.first hj
    exact .inr (s.discard hi hx hr (hfirst i hne))
  obtain ⟨x, hx, hr⟩ := s.feasible
  rcases lt_or_gt_of_ne (hx.ne hne) with h | h
  · exact .inl (s.discard hj hx hr h)
  · exact .inr (s.discard hi hx hr h)

private theorem bound (t : CompTree n (Fin n))
    (ht : ∀ x : Fin n → ℕ, Function.Injective x → (∀ i j, s.R i j → x i < x j) →
      #{k | x k < x (t.eval x)} = 1) :
    ∃ x : Fin n → ℕ, Function.Injective x ∧ (∀ i j, s.R i j → x i < x j) ∧
      s.potential ≤ t.cost x + 2 := by
  induction t generalizing s with
  | leaf a =>
    obtain ⟨x, hx, hr⟩ := s.feasible
    exact ⟨x, hx, hr, by simpa using s.terminal a (by simpa using ht)⟩
  | node i j l r ihl ihr =>
    rcases eq_or_ne i j with rfl | hne
    · obtain ⟨x, hx, hr, hc⟩ := ihr s (by simpa using ht)
      exact ⟨x, hx, hr, by simp; omega⟩
    rcases s.step hne with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
    · obtain ⟨x, hx, hr, hc⟩ := ihl u fun y hy hr => by
        simpa [(h y hr).2] using ht y hy (h y hr).1
      exact ⟨x, hx, (h x hr).1, by simp [(h x hr).2]; omega⟩
    · obtain ⟨x, hx, hr, hc⟩ := ihr u fun y hy hr => by
        simpa [(h y hr).2.not_gt] using ht y hy (h y hr).1
      exact ⟨x, hx, (h x hr).1, by simp [(h x hr).2.not_gt]; omega⟩

end SecondState

/-- Every comparison tree selecting rank one makes at least `n + ⌈log₂ n⌉ - 2` comparisons
on some ranking. -/
public theorem Solves.exists_second_le_cost {t : CompTree n (Fin n)}
    (ht : t.Solves Set.univ fun σ a => (σ a : ℕ) = 1) :
    ∃ σ : Equiv.Perm (Fin n), n + Nat.clog 2 n - 2 ≤ t.cost ⇑σ := by
  let s : SecondState n := {
    R := fun _ _ => False
    active := univ
    losers := fun _ => ∅
    feasible := ⟨Fin.val, Fin.val_injective, by simp⟩
    live := ⟨t.eval Fin.val, mem_univ _⟩
    fresh := by simp
    lost := by simp }
  have hpot : s.potential = n + Nat.clog 2 n := by simp [SecondState.potential, s]
  obtain ⟨x, hx, -, hc⟩ := s.bound t fun y hy _ => by
    have h := solves_iff.mp ht (Tuple.sort y).symm (Set.mem_univ _)
    rwa [t.eval_sort_symm hy, Tuple.val_sort_symm_apply (fun _ he => hy he)] at h
  exact ⟨(Tuple.sort x).symm, by rw [t.cost_sort_symm hx]; omega⟩

/-! ### A balanced knockout tournament -/

-- Each opponent on the shortlist is larger than the winner. Every other entrant is
-- bounded below by some opponent on the shortlist, so none can improve on its minimum.
private structure Shortlist (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (h : ℕ)
    (p : Fin n × List (Fin n)) : Prop where
  winner : p.1 ∈ s
  length_le : p.2.length ≤ h
  beaten : ∀ i ∈ p.2, σ p.1 < σ i
  cover : ∀ i ∈ s, i ≠ p.1 → ∃ j ∈ p.2, σ j ≤ σ i

namespace Shortlist

variable {σ : Equiv.Perm (Fin n)} {s t : Finset (Fin n)} {h : ℕ}
  {p q : Fin n × List (Fin n)}

private theorem le (hp : Shortlist σ s h p) {i : Fin n} (hi : i ∈ s) : σ p.1 ≤ σ i := by
  rcases eq_or_ne i p.1 with rfl | hne
  · exact le_rfl
  obtain ⟨j, hj, hji⟩ := hp.cover i hi hne
  exact (hp.beaten j hj).le.trans hji

private theorem win (hp : Shortlist σ s h p) (hq : Shortlist σ t h q) (hlt : σ p.1 < σ q.1) :
    Shortlist σ (s ∪ t) (h + 1) (p.1, q.1 :: p.2) where
  winner := mem_union_left _ hp.winner
  length_le := Nat.succ_le_succ hp.length_le
  beaten := by simpa only [List.forall_mem_cons] using And.intro hlt hp.beaten
  cover i hi hne := by
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨j, hj, hji⟩ := hp.cover i hi hne
      exact ⟨j, List.mem_cons_of_mem _ hj, hji⟩
    · exact ⟨q.1, List.mem_cons_self .., hq.le hi⟩

-- After the two sub-tournaments the final match adds just one opponent, not the
-- losing side's whole list.
private theorem combine (hd : Disjoint s t)
    {l r : CompTree n (Fin n × List (Fin n))}
    (hl : l.depth ≤ #s - 1) (hr : r.depth ≤ #t - 1)
    (hleft : ∀ σ : Equiv.Perm (Fin n), Shortlist σ s h (l.eval ⇑σ))
    (hright : ∀ σ : Equiv.Perm (Fin n), Shortlist σ t h (r.eval ⇑σ)) :
    ∃ u : CompTree n (Fin n × List (Fin n)), u.depth ≤ #(s ∪ t) - 1 ∧
      ∀ σ : Equiv.Perm (Fin n), Shortlist σ (s ∪ t) (h + 1) (u.eval ⇑σ) := by
  let final (p q : Fin n × List (Fin n)) :=
    node p.1 q.1 (leaf (p.1, q.1 :: p.2)) (leaf (q.1, p.1 :: q.2))
  refine ⟨l.bind fun p => r.bind (final p), ?_, fun σ => ?_⟩
  · have hfinal (p q) : (final p q).depth = 1 := by simp [final]
    rw [depth_bind _ _ (fun p => depth_bind r _ (hfinal p)), card_union_of_disjoint hd]
    have hs : 0 < #s := card_pos.mpr ⟨_, (hleft 1).winner⟩
    have ht : 0 < #t := card_pos.mpr ⟨_, (hright 1).winner⟩
    omega
  · have hp := hleft σ
    have hq := hright σ
    have hne := σ.injective.ne (hd.forall_ne_finset hp.winner hq.winner)
    simp only [eval_bind, final, eval_node, eval_leaf]
    split_ifs with hlt
    · exact hp.win hq hlt
    · rw [union_comm]
      exact hq.win hp (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)

private theorem exists_knockout (h : ℕ) (s : Finset (Fin n)) (hs : s.Nonempty)
    (hsize : #s ≤ 2 ^ h) :
    ∃ u : CompTree n (Fin n × List (Fin n)), u.depth ≤ #s - 1 ∧
      ∀ σ : Equiv.Perm (Fin n), Shortlist σ s h (u.eval ⇑σ) := by
  have single (a : Fin n) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
      Shortlist σ {a} k (a, []) := by constructor <;> simp
  induction h generalizing s with
  | zero =>
    have hsmall : #s = 1 := le_antisymm (by simpa using hsize) (card_pos.mpr hs)
    obtain ⟨a, rfl⟩ := card_eq_one.mp hsmall
    exact ⟨leaf (a, []), by simp, fun σ => by simpa using single a 0 σ⟩
  | succ h ih =>
    by_cases hsmall : #s = 1
    · obtain ⟨a, rfl⟩ := card_eq_one.mp hsmall
      exact ⟨leaf (a, []), by simp, fun σ => by simpa using single a (h + 1) σ⟩
    rw [pow_succ] at hsize
    have := card_pos.mpr hs
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (s := s) (Nat.div_le_self #s 2)
    have hdiff := card_sdiff_of_subset hts
    have ht' : t.Nonempty := card_pos.mp (by omega)
    have hu : (s \ t).Nonempty := card_pos.mp (by omega)
    obtain ⟨l, hl, hleft⟩ := ih t ht' (by omega)
    obtain ⟨r, hr, hright⟩ := ih (s \ t) hu (by omega)
    simpa only [union_sdiff_of_subset hts] using
      combine disjoint_sdiff hl hr hleft hright

private theorem scan (hn : 2 ≤ n) (hp : Shortlist σ univ h p) :
    ∃ a as, p.2 = a :: as ∧ (σ ((scanMin a as).eval ⇑σ) : ℕ) = 1 := by
  have hzero := hp.le (mem_univ (σ.symm ⟨0, by omega⟩))
  simp only [Equiv.apply_symm_apply, Fin.le_def, Nat.le_zero] at hzero
  let b := σ.symm ⟨1, hn⟩
  have hb : (σ b : ℕ) = 1 := by simp [b]
  have hne : b ≠ p.1 := by rintro he; rw [he] at hb; omega
  obtain ⟨j, hj, hle⟩ := hp.cover b (mem_univ _) hne
  cases he : p.2 with
  | nil => simp [he] at hj
  | cons a as =>
    rw [he] at hj
    have hu := (eval_scanMin_le a as (⇑σ) j hj).trans hle
    have hl := hp.beaten _ (he.symm ▸ eval_scanMin_mem a as (⇑σ))
    rw [Fin.le_def] at hu
    rw [Fin.lt_def] at hl
    exact ⟨a, as, rfl, by omega⟩

end Shortlist

/-- For at least two items, a comparison tree of depth at most `n + ⌈log₂ n⌉ - 2`
selects the second smallest item on every ranking. -/
public theorem exists_solves_second_depth_le (hn : 2 ≤ n) :
    ∃ t : CompTree n (Fin n), (t.Solves Set.univ fun σ a => (σ a : ℕ) = 1) ∧
      t.depth ≤ n + Nat.clog 2 n - 2 := by
  obtain ⟨u, hd, hu⟩ := Shortlist.exists_knockout (Nat.clog 2 n) (univ : Finset (Fin n))
    ⟨⟨1, hn⟩, mem_univ _⟩ (by simpa using Nat.le_pow_clog (by decide : 1 < 2) n)
  let finish (p : Fin n × List (Fin n)) : CompTree n (Fin n) :=
    match p.2 with
    | [] => leaf p.1
    | a :: as => scanMin a as
  have ht : (u.bind finish).Solves Set.univ fun σ a => (σ a : ℕ) = 1 := by
    refine solves_iff.mpr fun σ _ => ?_
    obtain ⟨a, as, he, ha⟩ := (hu σ).scan hn
    simpa only [eval_bind, finish, he] using ha
  -- Pruning discards branches on which the shortlist invariant is not needed.
  obtain ⟨t, ht', -, σ, -, -, hdepth⟩ := ht.exists_prune Set.univ_nonempty
  refine ⟨t, ht', ?_⟩
  obtain ⟨a, as, he, -⟩ := (hu σ).scan hn
  have hlen := (hu σ).length_le
  rw [he, List.length_cons] at hlen
  have hscan := ((scanMin a as).cost_le_depth ⇑σ).trans (depth_scanMin_le _ _)
  have := u.cost_le_depth ⇑σ
  rw [card_univ, Fintype.card_fin] at hd
  simp only [hdepth, cost_bind, finish, he]
  omega

end TauCeti.CompTree

namespace TauCeti

/-- Selecting the item of rank one among `n ≥ 2` items takes exactly `n + ⌈log₂ n⌉ - 2`
comparisons in the worst case. -/
public theorem isComparisonComplexity_second {n : ℕ} (hn : 2 ≤ n) :
    IsComparisonComplexity (Set.univ : Set (Equiv.Perm (Fin n)))
      (fun σ (a : Fin n) => (σ a : ℕ) = 1) (n + Nat.clog 2 n - 2) where
  exists_solves_depth_le := CompTree.exists_solves_second_depth_le hn
  exists_le_cost t ht := by
    obtain ⟨σ, hσ⟩ := ht.exists_second_le_cost
    exact ⟨σ, Set.mem_univ _, hσ⟩

end TauCeti
