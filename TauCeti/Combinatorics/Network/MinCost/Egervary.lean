/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.Group.ZMultiples
import TauCeti.Basic.PEquiv
import TauCeti.Combinatorics.Network.MinCost.Transportation

/-!
# Egerváry's theorem on weighted bipartite matchings

A matching between two finite sets `ι` and `κ` is a partial bijection `M : ι ≃. κ`, so elements
of either side may stay unmatched and the two sides may have different sizes. For weights
`w : ι → κ → K` of any sign, `TauCeti.matchingWeight w M` is the total weight of the matched
pairs. A weighted cover (`TauCeti.IsWeightCover`) consists of nonnegative numbers `u i` and `p j`
with `w i j ≤ u i + p j` for every pair.

* `TauCeti.IsWeightCover.matchingWeight_le`: every matching weighs at most the total of every
  weighted cover.
* `TauCeti.IsWeightCover.isGreatest_matchingWeight` and
  `TauCeti.IsWeightCover.isLeast_sum_add_sum`: a matching and a weighted cover with equal values
  are both optimal.
* `TauCeti.exists_isWeightCover_sum_eq_matchingWeight`: some matching weighs as much as the total
  of some weighted cover, which may be taken in any additive subgroup containing the weights.
* `TauCeti.egervary`: **Egerváry's theorem**, the greatest weight of a matching equals the least
  total of a weighted cover, and the least total is attained in any additive subgroup containing
  the weights, for instance by an integer cover when the weights are integers.

The proof applies `TauCeti.Transportation.isLeast_transportCost_isGreatest` to a transportation
problem on `Option ι` and `Option κ`. Each element of `ι` supplies one unit and each element of
`κ` demands one unit; the extra row `none` supplies `card κ` units and the extra column `none`
demands `card ι` units. Shipping from `some i` to `some j` costs `-w i j`, and every other route
is free. Shipping from `some i` to `none` leaves `i` unmatched, and shipping from `none` to
`some j` leaves `j` unmatched. An integral optimal plan therefore ships `0` or `1` along each
route between `ι` and `κ` and describes a matching. Optimal prices `u` on the rows and `p` on the
columns give the weighted cover `-u (some i) - p none` and `-p (some j) - u none`.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, March 23, 2017,
  Corollary 3.7b, p. 52 (Egerváry's theorem for real weights), and Theorem 3.8, p. 53 (integer
  weights and an integer cover).
* E. Egerváry, *Matrixok kombinatorius tulajdonságairól*, Matematikai és Fizikai Lapok 38 (1931),
  16–28, as attributed by Schrijver; not consulted.
-/

public section

namespace TauCeti

open Finset

variable {ι κ K : Type*}

/-! ### The weight of a matching -/

section Weight

variable [Fintype ι]

/-- The weight of the matching `M` for the weights `w`: the sum of `w i j` over the pairs
`(i, j)` with `M i = some j`. -/
def matchingWeight [AddCommMonoid K] (w : ι → κ → K) (M : ι ≃. κ) : K :=
  ∑ i, ∑ j ∈ (M i).toFinset, w i j

theorem matchingWeight_def [AddCommMonoid K] (w : ι → κ → K) (M : ι ≃. κ) :
    matchingWeight w M = ∑ i, ∑ j ∈ (M i).toFinset, w i j :=
  (rfl)

/-- The empty matching weighs nothing. -/
@[simp]
theorem matchingWeight_bot [AddCommMonoid K] (w : ι → κ → K) :
    matchingWeight w ⊥ = 0 := by
  simp [matchingWeight_def]

/-- A perfect matching given by a bijection `e` weighs `∑ i, w i (e i)`. -/
@[simp]
theorem matchingWeight_toPEquiv [AddCommMonoid K] (w : ι → κ → K) (e : ι ≃ κ) :
    matchingWeight w e.toPEquiv = ∑ i, w i (e i) := by
  simp [matchingWeight_def]

/-- The matching of `a` with `b` alone weighs `w a b`. -/
@[simp]
theorem matchingWeight_single [AddCommMonoid K] [DecidableEq ι] [DecidableEq κ]
    (w : ι → κ → K) (a : ι) (b : κ) :
    matchingWeight w (PEquiv.single a b) = w a b := by
  rw [matchingWeight_def, Fintype.sum_eq_single a fun i hi ↦ by
    simp [PEquiv.single_apply_of_ne (Ne.symm hi)]]
  simp

/-- The identity matching of `ι` with itself weighs `∑ i, w i i`. -/
@[simp]
theorem matchingWeight_refl [AddCommMonoid K] (w : ι → ι → K) :
    matchingWeight w (PEquiv.refl ι) = ∑ i, w i i := by
  simp [matchingWeight_def]

/-- The weight of a matching is the sum of the weights against its `0`–`1` matrix. -/
theorem matchingWeight_eq_sum_mul_toMatrix [NonAssocSemiring K] [Fintype κ] [DecidableEq κ]
    (w : ι → κ → K) (M : ι ≃. κ) :
    matchingWeight w M = ∑ i, ∑ j, w i j * M.toMatrix i j := by
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : M i <;> simp [h]

end Weight

/-! ### Weighted covers and weak duality -/

/-- `u` and `p` form a weighted cover of the weights `w` when they are nonnegative and
`w i j ≤ u i + p j` for every pair `(i, j)`. -/
structure IsWeightCover [Zero K] [Add K] [LE K] (w : ι → κ → K) (u : ι → K) (p : κ → K) :
    Prop where
  /-- The numbers on the first side are nonnegative. -/
  nonneg_left (i : ι) : 0 ≤ u i
  /-- The numbers on the second side are nonnegative. -/
  nonneg_right (j : κ) : 0 ≤ p j
  /-- Every pair is covered. -/
  le_add (i : ι) (j : κ) : w i j ≤ u i + p j

theorem isWeightCover_iff [Zero K] [Add K] [LE K] {w : ι → κ → K} {u : ι → K} {p : κ → K} :
    IsWeightCover w u p ↔ (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ p j) ∧ ∀ i j, w i j ≤ u i + p j :=
  ⟨fun h ↦ ⟨h.nonneg_left, h.nonneg_right, h.le_add⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- **Weak duality for Egerváry's theorem.** Every matching weighs at most the total of every
weighted cover. -/
theorem IsWeightCover.matchingWeight_le [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] [Fintype ι] [Fintype κ] {w : ι → κ → K} {u : ι → K} {p : κ → K}
    (h : IsWeightCover w u p) (M : ι ≃. κ) :
    matchingWeight w M ≤ ∑ i, u i + ∑ j, p j := by
  have hswap : ∑ i, ∑ j ∈ (M i).toFinset, p j = ∑ j, ∑ _i ∈ (M.symm j).toFinset, p j :=
    sum_comm' fun i j ↦ by simp [PEquiv.eq_some_iff]
  calc matchingWeight w M ≤ ∑ i, ∑ j ∈ (M i).toFinset, (u i + p j) :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h.le_add i j
    _ = ∑ i, ∑ _j ∈ (M i).toFinset, u i + ∑ j, ∑ _i ∈ (M.symm j).toFinset, p j := by
        simp only [sum_add_distrib, hswap]
    _ ≤ ∑ i, u i + ∑ j, p j := by
        gcongr with i _ j _
        · cases M i <;> simp [h.nonneg_left i]
        · cases M.symm j <;> simp [h.nonneg_right j]

/-- **Optimality certificate for matchings.** A matching weighing as much as the total of a
weighted cover has the greatest weight of a matching. -/
theorem IsWeightCover.isGreatest_matchingWeight [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] [Fintype ι] [Fintype κ] {w : ι → κ → K} {u : ι → K} {p : κ → K}
    (h : IsWeightCover w u p) {M : ι ≃. κ} (heq : ∑ i, u i + ∑ j, p j = matchingWeight w M) :
    IsGreatest (Set.range (matchingWeight w)) (matchingWeight w M) := by
  refine ⟨⟨M, rfl⟩, ?_⟩
  rintro _ ⟨M', rfl⟩
  exact heq ▸ h.matchingWeight_le M'

/-- **Optimality certificate for weighted covers.** A weighted cover whose total is the weight of
a matching has the least total of a weighted cover. -/
theorem IsWeightCover.isLeast_sum_add_sum [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] [Fintype ι] [Fintype κ] {w : ι → κ → K} {u : ι → K} {p : κ → K}
    (h : IsWeightCover w u p) {M : ι ≃. κ} (heq : ∑ i, u i + ∑ j, p j = matchingWeight w M) :
    IsLeast {x | ∃ (u : ι → K) (p : κ → K), IsWeightCover w u p ∧ ∑ i, u i + ∑ j, p j = x}
      (∑ i, u i + ∑ j, p j) := by
  refine ⟨⟨u, p, h, rfl⟩, ?_⟩
  rintro _ ⟨u', p', h', rfl⟩
  exact heq ▸ h'.matchingWeight_le M

/-! ### Strong duality -/

/-- One unit at each element of `ι`, and `card κ` units at the extra row. -/
private def supply (ι κ K : Type*) [Fintype κ] [NatCast K] [One K] : Option ι → K
  | none => Fintype.card κ
  | some _ => 1

/-- One unit at each element of `κ`, and `card ι` units at the extra column. -/
private def demand (ι κ K : Type*) [Fintype ι] [NatCast K] [One K] : Option κ → K
  | none => Fintype.card ι
  | some _ => 1

/-- Shipping between `some i` and `some j` costs `-w i j`; every route through an extra row or
column is free. -/
private def augCost [Neg K] [Zero K] (w : ι → κ → K) : Option ι → Option κ → K
  | some i, some j => -w i j
  | some _, none => 0
  | none, some _ => 0
  | none, none => 0

/-- The plan leaving everything unmatched. -/
private def basePlan (ι κ K : Type*) [Zero K] [One K] : Option ι → Option κ → K
  | some _, some _ => 0
  | some _, none => 1
  | none, some _ => 1
  | none, none => 0

private theorem isTransportPlan_basePlan [Fintype ι] [Fintype κ] [Semiring K] [PartialOrder K]
    [IsOrderedRing K] :
    Transportation.IsTransportPlan (supply ι κ K) (demand ι κ K) (basePlan ι κ K) := by
  refine Transportation.isTransportPlan_iff.2 ⟨?_, ?_, ?_⟩
  · rintro (_ | _) (_ | _) <;> simp [basePlan]
  · rintro (_ | _) <;> simp [Fintype.sum_option, basePlan, supply]
  · rintro (_ | _) <;> simp [Fintype.sum_option, basePlan, demand]

section Strong

variable [Fintype ι] [Fintype κ] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An integral plan of the augmented problem ships `0` or `1` along each route between `ι` and
`κ`, and the routes carrying `1` form a matching whose weight is minus the cost of the plan. -/
private theorem exists_matchingWeight_eq_neg_transportCost (w : ι → κ → K)
    {X : Option ι → Option κ → K}
    (hX : Transportation.IsTransportPlan (supply ι κ K) (demand ι κ K) X)
    (hXint : ∀ o o', X o o' ∈ AddSubgroup.zmultiples 1) :
    ∃ M : ι ≃. κ, matchingWeight w M = -Transportation.transportCost (augCost w) X := by
  classical
  obtain ⟨hX0, hrow, hcol⟩ := Transportation.isTransportPlan_iff.1 hX
  have h01 (i : ι) (j : κ) : X (some i) (some j) = 0 ∨ X (some i) (some j) = 1 := by
    refine (hX0 _ _).eq_or_lt.imp Eq.symm fun hpos ↦ ?_
    refine le_antisymm ?_ (le_of_mem_zmultiples zero_lt_one (hXint _ _) hpos)
    simpa [supply] using hX.le_supply (some i) (some j)
  have hrow1 (i : ι) : ∑ j, X (some i) (some j) ≤ 1 := by
    have := hrow (some i)
    rw [Fintype.sum_option] at this
    simp only [supply] at this
    linarith [hX0 (some i) none]
  have hcol1 (j : κ) : ∑ i, X (some i) (some j) ≤ 1 := by
    have := hcol (some j)
    rw [Fintype.sum_option] at this
    simp only [demand] at this
    linarith [hX0 none (some j)]
  let M : ι ≃. κ := PEquiv.ofRel (fun i j ↦ X (some i) (some j) = 1)
    (fun i _ _ ↦ eq_of_sum_le_one (fun j _ ↦ hX0 _ (some j)) (hrow1 i) (mem_univ _) (mem_univ _))
    (fun _ _ j ↦ eq_of_sum_le_one (fun i _ ↦ hX0 (some i) _) (hcol1 j) (mem_univ _) (mem_univ _))
  have hM (i : ι) (j : κ) : M.toMatrix i j = X (some i) (some j) := by
    rcases h01 i j with h | h <;> simp [M, h]
  refine ⟨M, ?_⟩
  rw [matchingWeight_eq_sum_mul_toMatrix]
  simp only [hM]
  simp [Transportation.transportCost_def, Fintype.sum_option, augCost]

/-- **Strong duality for Egerváry's theorem.** Some matching weighs as much as the total of some
weighted cover, and the cover can be taken in any additive subgroup `H` containing the weights. -/
theorem exists_isWeightCover_sum_eq_matchingWeight (w : ι → κ → K) (H : AddSubgroup K)
    (hw : ∀ i j, w i j ∈ H) :
    ∃ (M : ι ≃. κ) (u : ι → K) (p : κ → K), IsWeightCover w u p ∧ (∀ i, u i ∈ H) ∧
      (∀ j, p j ∈ H) ∧ ∑ i, u i + ∑ j, p j = matchingWeight w M := by
  have hsup (o : Option ι) : supply ι κ K o ∈ AddSubgroup.zmultiples 1 := by
    cases o
    · simpa [supply] using AddSubgroup.intCast_mem_zmultiples_one (R := K) (Fintype.card κ)
    · simp [supply]
  have hdem (o : Option κ) : demand ι κ K o ∈ AddSubgroup.zmultiples 1 := by
    cases o
    · simpa [demand] using AddSubgroup.intCast_mem_zmultiples_one (R := K) (Fintype.card ι)
    · simp [demand]
  have hcost (o : Option ι) (o' : Option κ) : augCost w o o' ∈ H := by
    cases o <;> cases o' <;> simp [augCost, hw]
  -- An integral optimal plan gives the matching, and optimal prices `u`, `p` give the cover.
  obtain ⟨m, -, -, ⟨X, hX, hXint, hXm⟩, u, p, hup, hu, hp, hupm⟩ :=
    Transportation.isLeast_transportCost_isGreatest _ _ _ _ H hsup hdem hcost
      ⟨_, isTransportPlan_basePlan⟩
  obtain ⟨M, hM⟩ := exists_matchingWeight_eq_neg_transportCost w hX hXint
  have hsn (i : ι) : u (some i) + p none ≤ 0 := by simpa only [augCost] using hup (some i) none
  have hns (j : κ) : u none + p (some j) ≤ 0 := by simpa only [augCost] using hup none (some j)
  have hss (i : ι) (j : κ) : u (some i) + p (some j) ≤ -w i j := by
    simpa only [augCost] using hup (some i) (some j)
  have hnn : u none + p none ≤ 0 := by simpa only [augCost] using hup none none
  refine ⟨M, fun i ↦ -u (some i) - p none, fun j ↦ -p (some j) - u none,
    ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_⟩, fun i ↦ H.sub_mem (H.neg_mem (hu _)) (hp _),
    fun j ↦ H.sub_mem (H.neg_mem (hp _)) (hu _), ?_⟩
  · linarith [hsn i]
  · linarith [hns j]
  · linarith [hss i j, hnn]
  · rw [hM, hXm, ← hupm]
    simp only [Fintype.sum_option, supply, demand, sum_sub_distrib, sum_neg_distrib, sum_const,
      card_univ, nsmul_eq_mul, one_mul]
    ring

/-- **Egerváry's theorem.** For weights `w` of any sign, some `m` is both the greatest weight of
a matching and the least total of a weighted cover. If the weights lie in an additive subgroup
`H`, some weighted cover with values in `H` has total `m`. -/
theorem egervary (w : ι → κ → K) (H : AddSubgroup K) (hw : ∀ i j, w i j ∈ H) :
    ∃ m : K, IsGreatest (Set.range (matchingWeight w)) m ∧
      IsLeast {x | ∃ (u : ι → K) (p : κ → K), IsWeightCover w u p ∧
        ∑ i, u i + ∑ j, p j = x} m ∧
      ∃ (u : ι → K) (p : κ → K), IsWeightCover w u p ∧ (∀ i, u i ∈ H) ∧ (∀ j, p j ∈ H) ∧
        ∑ i, u i + ∑ j, p j = m := by
  obtain ⟨M, u, p, hc, hu, hp, heq⟩ := exists_isWeightCover_sum_eq_matchingWeight w H hw
  exact ⟨matchingWeight w M, hc.isGreatest_matchingWeight heq,
    heq ▸ hc.isLeast_sum_add_sum heq, u, p, hc, hu, hp, heq⟩

end Strong

end TauCeti
