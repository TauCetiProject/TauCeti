/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Finite
public import TauCeti.RingTheory.PowerSeries.ColoredEuler
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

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

Grouping by order follows `TauCeti.hasProd_expand_invOneSubPow_zpow_placeCount` for function
fields. The recurrence and its analogue `TauCeti.mul_effectiveDivisorCount_eq_sum`
both follow from `PowerSeries.natCast_mul_coeff_eq_sum_of_hasProd`.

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

open scoped PowerSeries.WithPiTopology

/-- The generating series over the integers is the coefficientwise limit of its Euler products. -/
theorem hasProd_expand_invOneSubPow_zpow_treeCount :
    HasProd (fun r : ℕ+ ↦ expand r r.ne_zero (↑(invOneSubPow ℤ 1 ^ (treeCount r : ℤ)) : ℤ⟦X⟧))
      (PowerSeries.mk fun n ↦ (treeCount (n + 1) : ℤ)) := by
  have hm (n : ℕ) : {t | (orderPNat t : ℕ) ≤ n}.Finite := by
    simpa only [coe_orderPNat] using finite_setOf_order_le n
  have hp : HasProd (fun t ↦ expand (orderPNat t) (orderPNat t).ne_zero
      (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧)) (PowerSeries.mk fun n ↦ (treeCount (n + 1) : ℤ)) := by
    convert hasProd_expand hm (f := fun _ ↦ (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧))
      (fun _ ↦ by rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneSubPow_one]) using 1
    ext n
    have e := childMultiplicityEquiv (n := n) fun t ht ↦
      (hm n).mem_toFinset.mpr (by simpa using ht)
    rw [coeff_mk, coeff_mk, coeff_prod_expand, treeCount_def, ← Nat.card_congr e,
      Nat.card_eq_finsetCard]
    simp
  have hf (r : ℕ+) : orderPNat ⁻¹' {r} = {t : ButcherTree | t.order = r} := by
    ext t
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← PNat.coe_inj, coe_orderPNat]
  have hfin (r : ℕ+) : (orderPNat ⁻¹' {r}).Finite := by
    rw [hf]
    exact Set.finite_coe_iff.mp (finite_order_eq r)
  refine (hp.pow_natCard_fiber (F := fun r : ℕ+ ↦ expand r r.ne_zero
    (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧)) hfin).congr_fun fun r ↦ ?_
  rw [hf, Set.coe_ofPred, treeCount_def, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]

/-- The Euler product through child order `N` counts trees correctly through order `N + 1`. -/
theorem coeff_finiteEulerInverse_treeCount (R : Type*) [CommRing R] {n N : ℕ} (hn : n ≤ N) :
    coeff n (finiteEulerInverse R treeCount N) = (treeCount (n + 1) : R) := by
  have h := (hasProd_expand_invOneSubPow_zpow_iff (e := fun r ↦ (treeCount r : ℤ))).mp
    hasProd_expand_invOneSubPow_zpow_treeCount N
  rw [← finiteEulerInverse_def, X_pow_dvd_iff] at h
  have hc := h n (Nat.lt_succ_of_le hn)
  rw [map_sub, coeff_mk, sub_eq_zero] at hc
  rw [← map_finiteEulerInverse (Int.castRingHom R), coeff_map, ← hc, map_natCast]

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

/-- The rooted-tree recurrence: `n θₙ₊₁ = ∑_{j=1}^n (∑_{d ∣ j} d θ_d) θ_{n+1-j}`. -/
theorem mul_treeCount_eq_sum (n : ℕ) :
    n * treeCount (n + 1) = ∑ i ∈ range n,
      (∑ d ∈ (i + 1).divisors, d * treeCount d) * treeCount (n - i) := by
  have h := natCast_mul_coeff_eq_sum_of_hasProd (e := fun r ↦ (treeCount r : ℤ))
    hasProd_expand_invOneSubPow_zpow_treeCount n
  simp only [coeff_mk] at h
  zify
  rw [h]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt (mem_range.mp hi))]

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
