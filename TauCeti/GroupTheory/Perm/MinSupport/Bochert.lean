/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.Perm.MinSupport.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.Perm.Commutator

/-!
# Bochert's bound for the minimum support of a doubly transitive group

Let `G` be a doubly transitive group of permutations of `n` points that does not contain the
alternating group, and let `m` be its minimum support (classically, its *minimal degree*): the
least number of points moved by a nonidentity element. By a method of Bochert, `m` is at least a
fixed proportion of `n`: this file proves `n ≤ 4 * m` for `n ≥ 38`, and `n ≤ 4 * m + 6` for
every `n`.

The proof is a count. Let `u ∈ G` move `m` points, let `a` be one of them, and `b = u a`. Conjugate
`u` by the elements `g` of the stabilizer of `a`, which is transitive on the other `n - 1` points:

* the conjugates `v = g⁻¹ u g` that fix `b` make up the proportion `(n - m) / (n - 1)`, and each
  given point other than `a` is moved by the proportion `(m - 1) / (n - 1)` of all conjugates;
* a conjugate `v` fixing `b` does not commute with `u`, since `v (u a) = b` while `u (v a) ≠ b`.
  So `⁅u, v⁆` moves at least `m` points, and it moves at most three times as many points as `u` and
  `v` both move. Hence `u` and `v` both move at least `m / 3` points.

The points that both move are `a`, never `b`, and some of the other `m - 2` points moved by `u`.
Comparing the two estimates for their number, summed over the conjugates fixing `b`, gives
`(n - m) * (m - 3) ≤ 3 * (m - 1) * (m - 2)`, that is, `n ≤ 4 * m + 6 / (m - 3)` for `m > 3`. The
values `m ≤ 3` are excluded by Jordan's theorems on primitive groups containing a transposition or
a three-cycle.

## Main results

* `Subgroup.card_sub_mul_sub_le_of_minSupport_eq_some`: the inequality
  `(n - m) * (m - 3) ≤ 3 * ((m - 1) * (m - 2))` for every doubly transitive group.
* `Subgroup.card_le_four_mul_add_six_of_minSupport_eq_some`: `n ≤ 4 * m + 6` for a doubly
  transitive group not containing the alternating group.
* `Subgroup.card_le_four_mul_of_minSupport_eq_some`: **Bochert's theorem**, `n ≤ 4 * m` for a doubly
  transitive group of degree `n ≥ 38` not containing the alternating group.
* `Subgroup.alternatingGroup_le_of_four_mul_card_supportFinset_lt`: a doubly transitive group of
  degree `n ≥ 38` with a nonidentity element moving fewer than `n / 4` points contains the
  alternating group.

## References

* A. Bochert, *Ueber die Classe der transitiven Substitutionengruppen*, Math. Ann. 40 (1892),
  176–193.
* B. Schomburg, *Bochert's results on the minimal degree of multiply transitive permutation
  groups*, arXiv:2209.12049v1 (2022), Theorem 3.1.
-/

public section

open Equiv Equiv.Perm Finset MulAction
open scoped commutatorElement

namespace Subgroup

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {m : ℕ}

omit [Fintype α] [DecidableEq α] in
/-- If `u` moves `a`, and `g` fixes `a` but carries `u a` to a point fixed by `u`, then `u` and its
conjugate `g⁻¹ * u * g` do not commute: the conjugate fixes `u a`, but moves `a`. -/
private theorem commutatorElement_conj_ne_one {u g : Perm α} {a : α} (ha : u a ≠ a) (hga : g a = a)
    (hgb : u (g (u a)) = g (u a)) : ⁅u, g⁻¹ * u * g⁆ ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun (commutatorElement_eq_one_iff_mul_comm.mp h) a
  -- The equation at `a` reads `u (g⁻¹ (u a)) = u a`, so `g⁻¹ (u a) = a`, that is, `u a = g a`.
  simp only [Perm.mul_apply, Perm.coe_inv, symm_apply_apply, hga, hgb, u.apply_eq_iff_eq,
    symm_apply_eq] at h1
  exact ha h1

/-- Let `u ∈ G` move `a`, and let `g ∈ G` fix `a` and carry `u a` to a point fixed by `u`. Then
the minimum support of `G` is at most three times the number of points moved by `u` and by
`g⁻¹ * u * g`; these are `a` and some of the points other than `a` and `u a`. -/
private theorem le_three_mul_card_filter_add_one (hm : G.minSupport = some m) {u g : Perm α}
    {a : α} (hu : u ∈ G) (hg : g ∈ G) (ha : u a ≠ a) (hga : g a = a)
    (hgb : u (g (u a)) = g (u a)) :
    m ≤ 3 * (#{x ∈ (u.supportFinset.erase a).erase (u a) | g x ∈ u.supportFinset} + 1) := by
  have hv : g⁻¹ * u * g ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hg) hu) hg
  have hc : ⁅u, g⁻¹ * u * g⁆ ∈ G := by
    rw [commutatorElement_def]
    exact G.mul_mem (G.mul_mem (G.mul_mem hu hv) (G.inv_mem hu)) (G.inv_mem hv)
  refine (le_card_supportFinset_of_minSupport_eq_some hm hc
    (commutatorElement_conj_ne_one ha hga hgb)).trans
    ((card_supportFinset_commutatorElement_le _ _).trans ?_)
  gcongr
  refine (card_le_card fun x hx => ?_).trans (card_insert_le a _)
  obtain ⟨hxu, hxv⟩ := mem_inter.mp hx
  have hgx : g x ∈ u.supportFinset := by simpa [symm_apply_eq] using hxv
  simp only [mem_insert, mem_filter, mem_erase]
  refine or_iff_not_imp_left.mpr fun hxa => ⟨⟨?_, hxa, hxu⟩, hgx⟩
  rintro rfl
  exact mem_supportFinset_iff.mp hgx hgb

/-- **Bochert's inequality.** If a doubly transitive permutation group of degree `n` has minimum
support `m`, then `(n - m) * (m - 3) ≤ 3 * ((m - 1) * (m - 2))`. The subtractions are truncated, and
the inequality says nothing for `m ≤ 3`. -/
theorem card_sub_mul_sub_le_of_minSupport_eq_some (h2 : IsMultiplyPretransitive G α 2)
    (hm : G.minSupport = some m) :
    (Fintype.card α - m) * (m - 3) ≤ 3 * ((m - 1) * (m - 2)) := by
  classical
  obtain ⟨u, hu, hu1, hum⟩ := exists_mem_card_supportFinset_eq_of_minSupport_eq_some hm
  obtain ⟨a, haS⟩ := ne_empty_iff_nonempty.mp (mt supportFinset_eq_empty_iff.mp hu1)
  have ha : u a ≠ a := mem_supportFinset_iff.mp haS
  set S := u.supportFinset with hS
  set S' := (S.erase a).erase (u a) with hS'
  let H := stabilizer G a
  -- The elements `g` whose conjugate `g⁻¹ * u * g` fixes `u a`.
  let F : Finset H := {g | g • u a ∈ Sᶜ}
  have hFcard : #F * (Fintype.card α - 1) = (Fintype.card α - m) * Fintype.card H := by
    simpa [F, H, card_compl, hum, haS] using
      card_filter_stabilizer_smul_mem_mul_natCard_sub_one (G := G) ha Sᶜ
  have hS'card : #S' = m - 2 := by
    rw [hS', card_erase_of_mem (by simp [hS, ha]), card_erase_of_mem haS, hum, Nat.sub_sub]
  -- Count the pairs `(g, x)` with `x ∈ S'` moved by `g⁻¹ * u * g`.
  have hpairs : (∑ g : H, #{x ∈ S' | g • x ∈ S}) * (Fintype.card α - 1) =
      (m - 2) * ((m - 1) * Fintype.card H) := by
    simp only [card_filter]
    rw [sum_comm, sum_mul, ← hS'card]
    refine sum_const_nat fun x hx => ?_
    have hxa : x ≠ a := ne_of_mem_erase (mem_of_mem_erase hx)
    simpa [H, card_erase_of_mem haS, hum] using
      card_filter_stabilizer_smul_mem_mul_natCard_sub_one (G := G) hxa S
  have hle : #F * m ≤ 3 * (∑ g : H, #{x ∈ S' | g • x ∈ S} + #F) := by
    calc #F * m = ∑ _g ∈ F, m := by simp
      _ ≤ ∑ g ∈ F, 3 * (#{x ∈ S' | g • x ∈ S} + 1) := sum_le_sum fun g hg =>
          le_three_mul_card_filter_add_one hm hu g.val.property ha
            (by simpa only [Subgroup.smul_def, Perm.smul_def] using
              mem_stabilizer_iff.mp g.property)
            (by simpa [F, hS, Subgroup.smul_def] using hg)
      _ = 3 * (∑ g ∈ F, #{x ∈ S' | g • x ∈ S} + #F) := by
          rw [← mul_sum, sum_add_distrib, card_eq_sum_ones]
      _ ≤ _ := by gcongr; exact subset_univ F
  -- Compare the two estimates after multiplying by `n - 1`, and cancel the order of `H`.
  have hcancel : (Fintype.card α - m) * m ≤
      3 * ((m - 1) * (m - 2) + (Fintype.card α - m)) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := H))
    calc (Fintype.card α - m) * m * Fintype.card H = #F * m * (Fintype.card α - 1) := by
          rw [mul_right_comm, ← hFcard, mul_right_comm]
      _ ≤ 3 * (∑ g : H, #{x ∈ S' | g • x ∈ S} + #F) * (Fintype.card α - 1) := by gcongr
      _ = _ := by rw [mul_assoc, add_mul, hpairs, hFcard]; ring
  rw [Nat.mul_sub]
  lia

/-- Bochert's inequality `(n - m) * (m - 3) ≤ 3 * ((m - 1) * (m - 2))` bounds `n` for `m ≥ 4`. After
cancelling `m - 3` it reads `n ≤ 4 * m + 6 / (m - 3)`, which is stated here without division. -/
private theorem sub_mul_sub_le_six {n m : ℕ} (hm : 4 ≤ m)
    (h : (n - m) * (m - 3) ≤ 3 * ((m - 1) * (m - 2))) : (n - 4 * m) * (m - 3) ≤ 6 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [show k + 4 - 3 = k + 1 by lia, show k + 4 - 1 = k + 3 by lia,
    show k + 4 - 2 = k + 2 by lia] at h ⊢
  obtain hn | hn := le_total n (4 * (k + 4))
  · simp [Nat.sub_eq_zero_of_le hn]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 4 * (k + 4) + d - (k + 4) = 3 * k + 12 + d by lia] at h
    rw [Nat.add_sub_cancel_left]
    nlinarith

/-- A doubly transitive permutation group of degree `n` that does not contain the alternating group
has minimum support `m` with `n ≤ 4 * m + 6`. -/
theorem card_le_four_mul_add_six_of_minSupport_eq_some (h2 : IsMultiplyPretransitive G α 2)
    (hA : ¬alternatingGroup α ≤ G) (hm : G.minSupport = some m) :
    Fintype.card α ≤ 4 * m + 6 := by
  have h4 := four_le_of_isPreprimitive_of_minSupport_eq_some
    (isPreprimitive_of_is_two_pretransitive h2) hA hm
  have h := sub_mul_sub_le_six h4 (card_sub_mul_sub_le_of_minSupport_eq_some h2 hm)
  have := (Nat.le_mul_of_pos_right _ (by lia : 0 < m - 3)).trans h
  lia

/-- **Bochert's theorem.** A doubly transitive permutation group of degree `n ≥ 38` that does not
contain the alternating group has minimum support at least `n / 4`. -/
theorem card_le_four_mul_of_minSupport_eq_some (h2 : IsMultiplyPretransitive G α 2)
    (hA : ¬alternatingGroup α ≤ G) (hn : 38 ≤ Fintype.card α) (hm : G.minSupport = some m) :
    Fintype.card α ≤ 4 * m := by
  -- The weaker bound already gives `8 ≤ m`.
  have h8 := card_le_four_mul_add_six_of_minSupport_eq_some h2 hA hm
  have h := sub_mul_sub_le_six (by lia) (card_sub_mul_sub_le_of_minSupport_eq_some h2 hm)
  -- For `m ≥ 10` the product is at least `7` unless `n ≤ 4 * m`; `m = 8` and `m = 9` are checked.
  by_contra! hc
  have hm9 : m - 3 ≤ 6 := (Nat.le_mul_of_pos_left _ (by lia)).trans h
  obtain rfl | rfl : m = 8 ∨ m = 9 := by lia
  all_goals lia

/-- A doubly transitive permutation group of degree `n ≥ 38` that contains a nonidentity element
moving fewer than `n / 4` points contains the alternating group. -/
theorem alternatingGroup_le_of_four_mul_card_supportFinset_lt (h2 : IsMultiplyPretransitive G α 2)
    (hn : 38 ≤ Fintype.card α) {σ : Perm α} (hσ : σ ∈ G) (h1 : σ ≠ 1)
    (hlt : 4 * #σ.supportFinset < Fintype.card α) : alternatingGroup α ≤ G := by
  by_contra hA
  obtain ⟨m, hm⟩ := exists_minSupport_eq_some (G := G) (by rintro rfl; exact h1 (mem_bot.mp hσ))
  have := card_le_four_mul_of_minSupport_eq_some h2 hA hn hm
  have := le_card_supportFinset_of_minSupport_eq_some hm hσ h1
  lia

end Subgroup
