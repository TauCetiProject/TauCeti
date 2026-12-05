/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Fintype.Fin

/-!
# Order statistics of finite tuples

The `k`-th order statistic of a tuple `x : Fin n → α` in a linear order is the entry in
position `k` once the entries of `x` are sorted increasingly, keeping repeated values with their
multiplicity. Positions are counted from `0`, so position `0` holds the minimum and position
`Fin.last _` the maximum. The sort is `Tuple.sort`, and the order statistics of `x` are the
entries of the sorted tuple `x ∘ Tuple.sort x`.

The order statistics are characterized by counting: `orderStatistic k x ≤ t` exactly
when more than `k` entries of `x` are at most `t`. They commute with monotone maps and are
measurable whenever the binary minimum and maximum operations are measurable.

## Main definitions

* `TauCeti.orderStatistic` — the `k`-th order statistic of a finite tuple.
* `TauCeti.strictRank` — the number of entries strictly below a given coordinate.

## Main results

* `TauCeti.orderStatistic_comp_of_monotoneOn`, `TauCeti.orderStatistic_comp_of_monotone` — order
  statistics commute with maps that are monotone on the entries of the tuple;
* `TauCeti.orderStatistic_le_iff`, `TauCeti.orderStatistic_lt_iff` — the counting
  characterizations;
* `TauCeti.orderStatistic_zero`, `TauCeti.orderStatistic_last` — the extreme order statistics
  are the minimum and the maximum;
* `TauCeti.le_card_strictRank_lt`, `TauCeti.card_strictRank_lt_of_injective` — lower-rank
  counts, with equality for distinct entries;
* `TauCeti.measurable_orderStatistic`, `TauCeti.measurable_orderStatistics`,
  `TauCeti.measurableSet_strictRank_lt` — measurability of each order statistic, of the vector
  of order statistics, and of the strict-rank events.

The strict-rank counting argument is adapted from
`CKSD/Learning/Generalization/Conformal.lean` in the lean-CKSD project,
https://github.com/bjbraams/lean-CKSD.
-/

public section

noncomputable section

open MeasureTheory Set Finset

namespace TauCeti

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The `k`-th **order statistic** of a tuple `x : Fin n → α`: the entry in position `k` once the
entries of `x` are sorted increasingly, repeated values kept with their multiplicity. Positions
are counted from `0`, so `orderStatistic 0 x` is the least entry of `x` and
`orderStatistic (Fin.last _) x` the greatest. -/
def orderStatistic (k : Fin n) (x : Fin n → α) : α :=
  x (Tuple.sort x k)

theorem orderStatistic_def (k : Fin n) (x : Fin n → α) :
    orderStatistic k x = x (Tuple.sort x k) := (rfl)

/-- Applying a map that is monotone on every entry of a tuple commutes with taking an order
statistic. No behavior is required away from those entries. -/
theorem orderStatistic_comp_of_monotoneOn {β : Type*} [LinearOrder β] {s : Set α}
    {x : Fin n → α} (f : α → β) (hf : MonotoneOn f s) (hx : ∀ i, x i ∈ s) (k : Fin n) :
    orderStatistic k (f ∘ x) = f (orderStatistic k x) := by
  rw [orderStatistic_def, orderStatistic_def]
  have hmono : Monotone (f ∘ x ∘ Tuple.sort x) := by
    intro i j hij
    exact hf (hx _) (hx _) (Tuple.monotone_sort x hij)
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort (f ∘ x)) hmono) k

/-- Applying a monotone map to every entry commutes with taking an order statistic. -/
theorem orderStatistic_comp_of_monotone {β : Type*} [LinearOrder β] (f : α → β)
    (hf : Monotone f) (k : Fin n) (x : Fin n → α) :
    orderStatistic k (f ∘ x) = f (orderStatistic k x) :=
  orderStatistic_comp_of_monotoneOn f (hf.monotoneOn (s := Set.univ))
    (fun _ ↦ Set.mem_univ _) k

/-- The order statistics of a tuple do not depend on the order in which its entries are
listed. -/
@[simp]
theorem orderStatistic_comp_perm (k : Fin n) (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    orderStatistic k (x ∘ σ) = orderStatistic k x := by
  simpa only [orderStatistic_def, Function.comp_apply] using
    congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := σ)) k

/-- **The counting characterization of order statistics.** The `k`-th order statistic of `x` is
at most `t` exactly when more than `k` entries of `x` are at most `t`. -/
@[simp]
theorem orderStatistic_le_iff (k : Fin n) (x : Fin n → α) (t : α) :
    orderStatistic k x ≤ t ↔ (k : ℕ) < #{i | x i ≤ t} := by
  have hcard : #{i | x (Tuple.sort x i) ≤ t} = #{i | x i ≤ t} :=
    Finset.card_equiv (Tuple.sort x) (by simp)
  rw [← hcard]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).symm

/-- The strict form of `TauCeti.orderStatistic_le_iff`: the `k`-th order statistic of `x` is
below `t` exactly when more than `k` entries of `x` are below `t`. -/
@[simp]
theorem orderStatistic_lt_iff (k : Fin n) (x : Fin n → α) (t : α) :
    orderStatistic k x < t ↔ (k : ℕ) < #{i | x i < t} := by
  have hcard : #{i | x (Tuple.sort x i) < t} = #{i | x i < t} :=
    Finset.card_equiv (Tuple.sort x) (by simp)
  rw [← hcard]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort x)).symm

/-- The strict rank of a coordinate: the number of coordinates with a strictly smaller value. -/
def strictRank {m : ℕ} (v : Fin m → α) (i : Fin m) : ℕ :=
  #{j | v j < v i}

/-- The strict rank counts the coordinates whose values are strictly smaller. -/
theorem strictRank_def {m : ℕ} (v : Fin m → α) (i : Fin m) :
    strictRank v i = #{j | v j < v i} := (rfl)

/-- At least `k` coordinates have strict rank below `k`, whatever the ties. -/
theorem le_card_strictRank_lt {m : ℕ} (v : Fin m → α) {k : ℕ} (hk : k ≤ m) :
    k ≤ #{i | strictRank v i < k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Nat.zero_le _
  let r : Fin m := ⟨k - 1, by omega⟩
  have hcount : k - 1 < #{i | v i ≤ orderStatistic r v} :=
    (orderStatistic_le_iff r v (orderStatistic r v)).mp le_rfl
  have hsub : ({i | v i ≤ orderStatistic r v} : Finset (Fin m)) ⊆
      ({i | strictRank v i < k} : Finset (Fin m)) := by
    intro i hi
    have hi' : v i ≤ orderStatistic r v := by simpa only [mem_filter_univ] using hi
    have hr : ¬k - 1 < #{j | v j < v i} :=
      mt (orderStatistic_lt_iff r v (v i)).mpr (not_lt.mpr hi')
    have hrank : strictRank v i < k := by
      unfold strictRank
      omega
    simpa only [mem_filter_univ] using hrank
  have := Finset.card_le_card hsub
  omega

/-- For distinct coordinates exactly `k` coordinates have strict rank below `k`. -/
theorem card_strictRank_lt_of_injective {m : ℕ} (v : Fin m → α)
    (hv : Function.Injective v) {k : ℕ} (hk : k ≤ m) : #{i | strictRank v i < k} = k := by
  have hmono (i i' : Fin m) (h : v i < v i') : strictRank v i < strictRank v i' := by
    refine card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [mem_filter_univ] at hj ⊢
      exact hj.trans h
    · have hi : i ∈ ({j | v j < v i'} : Finset (Fin m)) := by simpa using h
      have := hsub hi
      simp at this
  have hlt (i : Fin m) : strictRank v i < m :=
    (Finset.card_lt_card ⟨Finset.subset_univ _,
      fun h ↦ by simpa using h (mem_univ i)⟩).trans_eq (by simp)
  let f : Fin m → Fin m := fun i ↦ ⟨strictRank v i, hlt i⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.mp fun i i' h ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (hv.ne hne) with hl | hl
    · exact (hmono _ _ hl).ne (congrArg Fin.val h)
    · exact (hmono _ _ hl).ne' (congrArg Fin.val h)
  have e : ({i | strictRank v i < k} : Finset (Fin m)) =
      ({r | (r : ℕ) < k} : Finset (Fin m)).map (Equiv.ofBijective f hf).symm.toEmbedding := by
    ext i
    simp [f]
  rw [e, card_map, Fin.card_filter_val_lt, min_eq_right hk]

/-- Swapping two coordinates transports the strict rank. -/
theorem strictRank_comp_swap {m : ℕ} (v : Fin m → α) (i l : Fin m) :
    strictRank (fun j ↦ v (Equiv.swap i l j)) l = strictRank v i := by
  unfold strictRank
  simp only [Equiv.swap_apply_right]
  exact card_bij (fun j _ ↦ Equiv.swap i l j) (by simp)
    (fun a _ b _ h ↦ (Equiv.swap i l).injective h)
    (fun b hb ↦ ⟨Equiv.swap i l b, by simpa using hb, by simp⟩)

/-- The least order statistic of a nonempty tuple is the minimum of its entries. -/
@[simp]
theorem orderStatistic_zero [NeZero n] (x : Fin n → α) :
    orderStatistic 0 x = Finset.univ.inf' Finset.univ_nonempty x := by
  refine eq_of_forall_ge_iff fun t => ?_
  simp [Finset.card_pos, Finset.filter_nonempty_iff]

/-- The greatest order statistic is the maximum of the entries. -/
@[simp]
theorem orderStatistic_last (x : Fin (n + 1) → α) :
    orderStatistic (Fin.last n) x = Finset.univ.sup' Finset.univ_nonempty x := by
  refine eq_of_forall_ge_iff fun t => ?_
  have hcard : n < #{i | x i ≤ t} ↔ ({i | x i ≤ t} : Finset _) = Finset.univ := by
    have := Finset.card_le_univ (Finset.univ.filter fun i => x i ≤ t)
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin] at *
    omega
  simp [hcard, Finset.filter_eq_self]

/-- The sublevel sets of an order statistic, by the counting characterization
`TauCeti.orderStatistic_le_iff`. -/
theorem preimage_orderStatistic_Iic (k : Fin n) (t : α) :
    orderStatistic k ⁻¹' Iic t = {x | (k : ℕ) < #{i | x i ≤ t}} := by
  ext x
  simp

/-- The events `{strict rank of coordinate i < k}` are measurable. -/
theorem measurableSet_strictRank_lt [MeasurableSpace α] [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [OpensMeasurableSpace α] {m : ℕ}
    (i : Fin m) (k : ℕ) :
    MeasurableSet {v : Fin m → α | strictRank v i < k} := by
  have hm : Measurable fun v : Fin m → α ↦ (strictRank v i : ℝ) := by
    have e : (fun v : Fin m → α ↦ (strictRank v i : ℝ)) =
        fun v ↦ ∑ j, if v j < v i then (1 : ℝ) else 0 := by
      funext v
      rw [strictRank, natCast_card_filter]
    rw [e]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) measurable_const
      measurable_const
  convert hm (measurableSet_Iio (a := (k : ℝ))) using 1
  ext v
  simp

variable [MeasurableSpace α] [MeasurableInf₂ α] [MeasurableSup₂ α]

/-- Each order statistic is a measurable function of the tuple. -/
@[fun_prop]
theorem measurable_orderStatistic (k : Fin n) :
    Measurable (orderStatistic k : (Fin n → α) → α) := by
  let p := (Finset.univ : Finset (Fin n)).powersetCard ((k : ℕ) + 1)
  have hp : p.Nonempty := Finset.powersetCard_nonempty.mpr (by simp)
  have hpa : p.attach.Nonempty := by simpa using hp
  have hs : ∀ s : p, s.val.Nonempty := fun s => Finset.card_pos.mp (by
    rw [(Finset.mem_powersetCard.mp s.property).2]
    omega)
  have hrepr : (orderStatistic k : (Fin n → α) → α) =
      p.attach.inf' hpa fun s =>
        s.val.sup' (hs s) fun i (x : Fin n → α) => x i := by
    funext x
    simp only [Finset.inf'_apply, Finset.sup'_apply]
    refine eq_of_forall_ge_iff fun t => ?_
    rw [orderStatistic_le_iff, Nat.lt_iff_add_one_le]
    simp only [Finset.inf'_le_iff, Finset.sup'_le_iff]
    constructor
    · intro h
      obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq h
      have hsp : s ∈ p := Finset.mem_powersetCard.mpr ⟨by simp, hcard⟩
      refine ⟨⟨s, hsp⟩, by simp, fun i hi => ?_⟩
      exact (Finset.mem_filter.mp (hsub hi)).2
    · rintro ⟨s, -, hsle⟩
      rw [← (Finset.mem_powersetCard.mp s.property).2]
      exact Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsle i hi⟩
  -- `Finset.inf'_induction` plays the role of the missing `Finset.measurable_inf'`.
  rw [hrepr]
  exact Finset.inf'_induction hpa _ (p := Measurable) (fun _ hf _ hg => hf.inf hg)
    fun s _ => Finset.measurable_sup' (hs s) fun i _ => measurable_pi_apply i

/-- The vector of order statistics, the increasing rearrangement of the tuple, is a measurable
function of the tuple. -/
theorem measurable_orderStatistics :
    Measurable fun (x : Fin n → α) (k : Fin n) ↦ orderStatistic k x :=
  Measurable.of_eval measurable_orderStatistic

end TauCeti
