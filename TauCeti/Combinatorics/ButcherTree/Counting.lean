/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic
public import TauCeti.RingTheory.PowerSeries.ColoredEuler
import TauCeti.Data.Finsupp.Multiset

/-!
# Counting rooted trees

`TauCeti.ButcherTree.treeCount n` counts unordered rooted trees with `n` vertices. These
numbers count the tree conditions to check at each order of a Runge–Kutta method.
Removing the root gives a multiset of smaller trees, of total order `n - 1`. Recording their
multiplicities identifies the possible forests with a `Finset.weightedFinsuppAntidiag`.
This proves finiteness by induction and gives one geometric factor per possible child tree.

* `trunc_treeCount_generatingFunction` is Cayley's product formula, grouped by child order.
* `mul_treeCount_eq_sum` gives the divisor-sum recurrence from the logarithmic derivative.
* `treeCount_values` gives both the individual and cumulative counts through order ten.

The extraction of the recurrence follows `TauCeti.mul_effectiveDivisorCount_eq_sum` for
the analogous Euler product of a function field.

## References

* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley,
  2016, Theorem 303B, p. 152, and Table 305(I), p. 156.
* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*,
  2nd ed., Springer, 1993, Tables II.2.1 and II.2.3 and Exercise II.2.2, pp. 147, 154.
-/

public section

namespace TauCeti.ButcherTree

open Finset PowerSeries

noncomputable section

/-- The number `θₙ` of unordered rooted trees with exactly `n` vertices. -/
def treeCount (n : ℕ) : ℕ := Nat.card {t : ButcherTree // t.order = n}

theorem treeCount_def (n : ℕ) : treeCount n = Nat.card {t : ButcherTree // t.order = n} := (rfl)

@[simp] theorem treeCount_zero : treeCount 0 = 0 := by
  have : IsEmpty {t : ButcherTree // t.order = 0} :=
    ⟨fun t ↦ Nat.ne_of_gt t.val.one_le_order t.property⟩
  rw [treeCount_def, Nat.card_of_isEmpty]

@[simp] theorem treeCount_one : treeCount 1 = 1 := by
  rw [treeCount_def, Nat.card_eq_one_iff_exists]
  exact ⟨⟨node 0, by simp⟩, fun t ↦ Subtype.ext (order_eq_one_iff.mp t.property)⟩

private def orderPNat (t : ButcherTree) : ℕ+ := ⟨t.order, t.one_le_order⟩

/-- A tree of order `n + 1` is specified by the multiplicities of its root children, with
weighted sum `n`. Any finite set containing all trees of order at most `n` suffices. -/
private def childMultiplicityEquiv {n : ℕ} {s : Finset ButcherTree}
    (hs : ∀ t : ButcherTree, t.order ≤ n → t ∈ s) :
    ↥(s.weightedFinsuppAntidiag orderPNat n) ≃ {t : ButcherTree // t.order = n + 1} := by
  let e : Multiset ButcherTree ≃ ButcherTree := ⟨node, children, children_node, node_children⟩
  refine (Multiset.toFinsupp.symm.toEquiv.trans e).subtypeEquiv fun l ↦ ?_
  suffices (l.support ⊆ s ∧ ∑ t ∈ s, (orderPNat t : ℕ) * l t = n) ↔
      (l.toMultiset.map order).sum = n by
    simpa [e, add_comm 1, mem_weightedFinsuppAntidiag] using this
  have hsum (hl : l.support ⊆ s) :
      (l.toMultiset.map order).sum = ∑ t ∈ s, (orderPNat t : ℕ) * l t := by
    rw [Finsupp.sum_map_toMultiset, Finsupp.sum_of_support_subset l hl _ (by simp)]
    simp [orderPNat, mul_comm]
  constructor
  · rintro ⟨hl, h⟩
    exact (hsum hl).trans h
  · intro h
    have hl : l.support ⊆ s := fun t ht ↦ hs t <| h ▸ Multiset.le_sum_of_mem
      (Multiset.mem_map_of_mem order ((Finsupp.mem_toMultiset l t).mpr ht))
    exact ⟨hl, (hsum hl).symm.trans h⟩

/-- Only finitely many rooted trees have order at most `n`. -/
theorem finite_setOf_order_le (n : ℕ) : {t : ButcherTree | t.order ≤ n}.Finite := by
  induction n with
  | zero =>
    refine Set.finite_empty.subset fun t ht ↦ ?_
    exact False.elim (Nat.not_lt_of_le ht t.one_le_order)
  | succ n ih =>
    have he : {t : ButcherTree | t.order = n + 1}.Finite := by
      apply Set.finite_coe_iff.mp
      exact Finite.of_equiv _ (childMultiplicityEquiv fun t ht ↦ ih.mem_toFinset.mpr ht)
    exact (ih.union he).subset fun t ht ↦ (Nat.lt_or_eq_of_le ht).imp_left Nat.le_of_lt_succ

/-- Each order gives a finite index type for the corresponding terms of a B-series. -/
instance finite_order_eq (n : ℕ) : Finite {t : ButcherTree // t.order = n} :=
  ((finite_setOf_order_le n).subset (t := {t : ButcherTree | t.order = n})
    fun _ ht ↦ le_of_eq ht).to_subtype

/-- Group the geometric factors of all possible children by their orders. -/
private theorem prod_expand_order_eq_finiteEulerInverse (R : Type*) [CommRing R] (N : ℕ) :
    (∏ t ∈ (finite_setOf_order_le N).toFinset,
      expand (orderPNat t) (orderPNat t).ne_zero (↑(invOneSubPow R 1) : R⟦X⟧)) =
      finiteEulerInverse R treeCount N := by
  let s := (finite_setOf_order_le N).toFinset
  have hs (t : ButcherTree) : t ∈ s ↔ t.order ≤ N := Set.Finite.mem_toFinset _
  have hm : ∀ t ∈ s, t.order - 1 ∈ range N := by
    intro t ht
    rw [mem_range]
    have := (hs t).mp ht
    have := t.one_le_order
    omega
  rw [← prod_fiberwise_of_maps_to hm, finiteEulerInverse_def]
  refine prod_congr rfl fun i hi ↦ ?_
  have hf (t : ButcherTree) : t ∈ s.filter (fun t ↦ t.order - 1 = i) ↔ t.order = i + 1 := by
    rw [mem_filter, hs]
    have := t.one_le_order
    have := mem_range.mp hi
    omega
  have hc : #(s.filter (fun t ↦ t.order - 1 = i)) = treeCount (i + 1) := by
    rw [← Nat.card_eq_finsetCard, treeCount_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight hf)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, ← hc, ← prod_const]
  refine prod_congr rfl fun t ht ↦ ?_
  have he : orderPNat t = (i + 1).toPNat' := by
    apply PNat.eq
    simpa [orderPNat] using (hf t).mp ht
  simp [he]

/-- The Euler product through child order `N` counts trees correctly through order `N + 1`. -/
theorem coeff_finiteEulerInverse_treeCount (R : Type*) [CommRing R] {n N : ℕ} (hn : n ≤ N) :
    coeff n (finiteEulerInverse R treeCount N) = (treeCount (n + 1) : R) := by
  have e := childMultiplicityEquiv (n := n) fun t ht ↦
    (finite_setOf_order_le N).mem_toFinset.mpr (ht.trans hn)
  rw [← prod_expand_order_eq_finiteEulerInverse, coeff_prod_expand, treeCount_def,
    ← Nat.card_congr e, Nat.card_eq_finsetCard]
  simp

/-- **Cayley's generating function** `∑ θₙ₊₁ Xⁿ = ∏_{n ≥ 1} (1 - Xⁿ)^(-θₙ)` modulo `Xᴺ`. -/
theorem trunc_treeCount_generatingFunction {K : Type*} [Field K] (N : ℕ) :
    trunc N (PowerSeries.mk fun n ↦ (treeCount (n + 1) : K)) =
      trunc N (∏ i ∈ range N, ((1 : K⟦X⟧) - X ^ (i + 1))⁻¹ ^ treeCount (i + 1)) := by
  have hp : (∏ i ∈ range N, ((1 : K⟦X⟧) - X ^ (i + 1))⁻¹ ^ treeCount (i + 1)) =
      finiteEulerInverse K treeCount N := by
    rw [finiteEulerInverse_def]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.inv_pow, PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    exact expand_invOneSubPow_zpow_natCast_mul_one_sub_X_pow_pow _ _ _
  rw [hp, trunc_eq_trunc_iff]
  intro n hn
  rw [coeff_mk, coeff_finiteEulerInverse_treeCount K hn.le]

open scoped PowerSeries.WithPiTopology

/-- The generating series over the integers is the coefficientwise limit of its Euler products. -/
theorem hasProd_treeCount :
    HasProd (fun r : ℕ+ ↦ expand r r.ne_zero (↑(invOneSubPow ℤ 1 ^ (treeCount r : ℤ)) : ℤ⟦X⟧))
      (PowerSeries.mk fun n ↦ (treeCount (n + 1) : ℤ)) := by
  apply (hasProd_expand_invOneSubPow_zpow_iff (e := fun r ↦ (treeCount r : ℤ))).mpr
  intro N
  rw [← finiteEulerInverse_def, X_pow_dvd_iff]
  intro n hn
  rw [map_sub, coeff_mk, coeff_finiteEulerInverse_treeCount ℤ (Nat.le_of_lt_succ hn), sub_self]

/-- The rooted-tree recurrence: `n θₙ₊₁ = ∑_{j=1}^n (∑_{d ∣ j} d θ_d) θ_{n+1-j}`. -/
theorem mul_treeCount_eq_sum (n : ℕ) :
    n * treeCount (n + 1) = ∑ i ∈ range n,
      (∑ d ∈ (i + 1).divisors, d * treeCount d) * treeCount (n - i) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (coeff (n + 1)) (X_mul_derivative_eq_mul_of_hasProd
      (e := fun r ↦ (treeCount r : ℤ)) hasProd_treeCount)
    rw [mul_comm (PowerSeries.mk _), coeff_succ_X_mul, coeff_derivative, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ coeff i _ * coeff j _,
      sum_range_succ'] at h
    simp only [coeff_mk, Nat.divisors_zero, sum_empty, zero_mul, add_zero,
      Nat.add_sub_add_right] at h
    zify
    rw [mul_comm, h]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- The numbers of rooted trees of each order and of at most each order, through order ten. -/
theorem treeCount_values :
    (∀ n, Finite {t : ButcherTree // t.order = n}) ∧
      (List.range 10).map (fun n ↦ treeCount (n + 1)) = [1, 1, 2, 4, 9, 20, 48, 115, 286, 719] ∧
      (List.range 10).map (fun p ↦ ∑ n ∈ range (p + 1), treeCount (n + 1)) =
        [1, 2, 4, 8, 17, 37, 85, 200, 486, 1205] := by
  -- Check a proposed table against the recurrence instead of enumerating representatives.
  let a := fun n : ℕ ↦ [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719][n]?.getD 0
  have ha : ∀ k : Fin 9, (k.val + 1) * a (k.val + 2) = ∑ i ∈ range (k.val + 1),
      (∑ d ∈ (i + 1).divisors, d * a d) * a (k.val + 1 - i) := by decide
  have he (n : ℕ) (hn : n ≤ 10) : treeCount n = a n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [a]
      | 1 => simp [a]
      | k + 2 =>
        apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
        rw [mul_treeCount_eq_sum, ha ⟨k, by omega⟩]
        refine sum_congr rfl fun i hi ↦ ?_
        have hi' : i < k + 1 := mem_range.mp hi
        rw [ih (k + 1 - i) (by omega) (by omega)]
        refine congrArg (· * a (k + 1 - i)) (sum_congr rfl fun d hd ↦ ?_)
        have := Nat.divisor_le hd
        rw [ih d (by omega) (by omega)]
  refine ⟨finite_order_eq, ?_, ?_⟩
  · trans (List.range 10).map fun n ↦ a (n + 1)
    · exact List.map_congr_left fun n hn ↦ he _ (List.mem_range.mp hn)
    · decide
  · trans (List.range 10).map fun p ↦ ∑ n ∈ range (p + 1), a (n + 1)
    · refine List.map_congr_left fun p hp ↦ sum_congr rfl fun n hn ↦ he _ ?_
      exact (mem_range.mp hn).trans_le (List.mem_range.mp hp)
    · decide

end

end TauCeti.ButcherTree
