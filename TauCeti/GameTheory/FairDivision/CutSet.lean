/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Cut-sets of the cake and their pieces

The cake is the interval `[0, 1)`. A cut-set for `n + 1` pieces is a point `x` of the simplex
`simplex (Fin (n + 1))`: `x k ≥ 0` is the length of piece `k`, and the lengths sum to `1`. The
`k`-th cut point `cutPoint x k`, for `k : ℕ`, is the total length of the pieces with index below
`k`, and piece `k` is the half-open interval `piece x k = [cutPoint x k, cutPoint x (k + 1))`; the
successor is taken in `ℕ`.

For a cut-set the cut points increase from `0` to `1`, the pieces are pairwise disjoint Borel
sets with union `[0, 1)`, so the values of the pieces under any measure add up to the value of the
cake, and a piece is empty exactly when its length is `0`. If a measure `μ` on `ℝ` is finite on
`[0, 1)` and has no atom there, the value `μ (piece x k)` depends continuously on the cut-set `x`.

## Main definitions

* `TauCeti.FairDivision.cutPoint`: the cut points of a vector of lengths.
* `TauCeti.FairDivision.piece`: the pieces of a vector of lengths.

## Main results

* `FairDivision.cutPoint_succ`, `FairDivision.cutPoint_of_le`, `FairDivision.monotone_cutPoint`:
  the cut points add the lengths one by one, end at the total length, and increase.
* `FairDivision.piece_eq_empty_iff`: a piece of a nonnegative vector is empty iff its length is `0`.
* `FairDivision.pairwise_disjoint_piece`, `FairDivision.iUnion_piece`: the pieces of a cut-set
  partition `[0, 1)`.
* `FairDivision.sum_measure_piece`: the values of the pieces add up to the value of the cake.
* `FairDivision.continuousOn_measure_piece`: piece values are continuous on the simplex for
  measures that are finite and have no atoms on the cake.

## References

* A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017, §11.1.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.FairDivision

variable {n : ℕ}

/-- The `k`-th cut point of a cut-set: the total length of the pieces with index below
`k`. -/
def cutPoint (x : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < k), x j

/-- The `k`-th piece of a cut-set: the half-open interval between the `k`-th and the
`(k + 1)`-th cut points. -/
def piece (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : Set ℝ :=
  Set.Ico (cutPoint x k) (cutPoint x ((k : ℕ) + 1))

/-- The defining formula of `cutPoint`. -/
theorem cutPoint_def (x : Fin (n + 1) → ℝ) (k : ℕ) :
    cutPoint x k = ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < k), x j := (rfl)

/-- The defining formula of `piece`. -/
theorem piece_def (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    piece x k = Set.Ico (cutPoint x k) (cutPoint x ((k : ℕ) + 1)) := (rfl)

/-- The first cut point is `0`. -/
@[simp]
theorem cutPoint_zero (x : Fin (n + 1) → ℝ) : cutPoint x 0 = 0 := by
  simp [cutPoint]

/-- The cut point after piece `k` adds the length of piece `k`. -/
theorem cutPoint_succ (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    cutPoint x ((k : ℕ) + 1) = cutPoint x k + x k := by
  have h : (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < k + 1) =
      insert k (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cutPoint, h, Finset.sum_insert (by simp), add_comm, cutPoint]

/-- From the index `n + 1` on, the cut points equal the total length. -/
theorem cutPoint_of_le (x : Fin (n + 1) → ℝ) {k : ℕ} (hk : n + 1 ≤ k) :
    cutPoint x k = ∑ j, x j := by
  rw [cutPoint, Finset.filter_true_of_mem fun j _ => ?_]
  omega

/-- Prepending a length `y` shifts the later cut points by `y`. -/
theorem cutPoint_cons_succ (y : ℝ) (x : Fin (n + 1) → ℝ) (k : ℕ) :
    cutPoint (Fin.cons y x : Fin (n + 2) → ℝ) (k + 1) = y + cutPoint x k := by
  simp only [cutPoint, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ite_true, Nat.add_lt_add_iff_right]

/-- The cut points of a vector of nonnegative lengths increase. -/
theorem monotone_cutPoint {x : Fin (n + 1) → ℝ} (hx : ∀ j, 0 ≤ x j) : Monotone (cutPoint x) :=
  fun _ _ hkl => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hkl) fun j _ _ => hx j

/-- The cut points of a vector of nonnegative lengths are nonnegative. -/
theorem cutPoint_nonneg {x : Fin (n + 1) → ℝ} (hx : ∀ j, 0 ≤ x j) (k : ℕ) : 0 ≤ cutPoint x k :=
  Finset.sum_nonneg fun j _ => hx j

/-- The cut points of a cut-set lie in `[0, 1]`. -/
theorem cutPoint_mem_Icc {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1))) (k : ℕ) :
    cutPoint x k ∈ Icc 0 1 := by
  rw [mem_simplex_iff] at hx
  refine ⟨cutPoint_nonneg hx.1 k, ?_⟩
  rw [← hx.2, ← cutPoint_of_le x le_rfl]
  rcases le_total k (n + 1) with h | h
  · exact monotone_cutPoint hx.1 h
  · rw [cutPoint_of_le x h, cutPoint_of_le x le_rfl]

/-- A piece of length `0` is empty. -/
theorem piece_eq_empty_of_eq_zero {x : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (h : x k = 0) :
    piece x k = ∅ := by
  rw [piece, cutPoint_succ, h, add_zero, Ico_self]

/-- A piece of a vector of nonnegative lengths is empty exactly when its length is `0`. -/
theorem piece_eq_empty_iff {x : Fin (n + 1) → ℝ} (hx : ∀ j, 0 ≤ x j) (k : Fin (n + 1)) :
    piece x k = ∅ ↔ x k = 0 := by
  rw [piece, cutPoint_succ, Ico_eq_empty_iff, not_lt, add_le_iff_nonpos_right]
  exact ⟨fun h => le_antisymm h (hx k), fun h => h.le⟩

/-- Every measure gives a piece of length `0` the value `0`. -/
theorem measure_piece_of_eq_zero (μ : Measure ℝ) {x : Fin (n + 1) → ℝ} {k : Fin (n + 1)}
    (h : x k = 0) : μ (piece x k) = 0 := by
  rw [piece_eq_empty_of_eq_zero h, measure_empty]

/-- The pieces are Borel sets. -/
theorem measurableSet_piece (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    MeasurableSet (piece x k) :=
  measurableSet_Ico

/-- The pieces of a vector of nonnegative lengths are pairwise disjoint. -/
theorem pairwise_disjoint_piece {x : Fin (n + 1) → ℝ} (hx : ∀ j, 0 ≤ x j) :
    Pairwise (Function.onFun Disjoint (piece x)) := by
  refine (pairwise_disjoint_on (piece x)).2 fun j k hjk => ?_
  rw [piece, piece, Ico_disjoint_Ico]
  exact (min_le_left _ _).trans ((monotone_cutPoint hx (Nat.succ_le_of_lt hjk)).trans
    (le_max_right _ _))

/-- The pieces of a cut-set cover the cake `[0, 1)`. -/
theorem iUnion_piece {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1))) :
    ⋃ k, piece x k = Ico 0 1 := by
  refine Subset.antisymm (iUnion_subset fun k t ht => ⟨?_, ?_⟩) fun t ht => ?_
  · exact (cutPoint_mem_Icc hx k).1.trans ht.1
  · exact ht.2.trans_le (cutPoint_mem_Icc hx _).2
  · have hex : ∃ m, t < cutPoint x (m + 1) :=
      ⟨n, by rw [cutPoint_of_le x le_rfl, (mem_simplex_iff.1 hx).2]; exact ht.2⟩
    classical
    have hm := Nat.find_spec hex
    have hmn : Nat.find hex ≤ n := Nat.find_min' hex (by
      rw [cutPoint_of_le x le_rfl, (mem_simplex_iff.1 hx).2]; exact ht.2)
    -- `t` lies in the first piece whose right end exceeds `t`
    have hle : cutPoint x (Nat.find hex) ≤ t := by
      rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
      · rw [h, cutPoint_zero]
        exact ht.1
      · rw [h]
        exact not_lt.1 (Nat.find_min hex (Nat.pred_lt (by rw [h]; exact Nat.succ_ne_zero _)))
    exact mem_iUnion.2 ⟨⟨Nat.find hex, Nat.lt_succ_of_le hmn⟩, hle, hm⟩

/-- The values of the pieces of a cut-set add up to the value of the cake. -/
theorem sum_measure_piece (μ : Measure ℝ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1))) : ∑ k, μ (piece x k) = μ (Ico 0 1) := by
  rw [← iUnion_piece hx, measure_iUnion (pairwise_disjoint_piece (mem_simplex_iff.1 hx).1)
    (measurableSet_piece x), tsum_fintype]

/-- A piece value is the difference of two values of `t ↦ μ [0, t)`. -/
theorem measure_piece_eq_sub (μ : Measure ℝ) {x : Fin (n + 1) → ℝ} (hx : ∀ j, 0 ≤ x j)
    (k : Fin (n + 1)) (hfin : μ (Ico 0 (cutPoint x k)) ≠ ∞) :
    μ (piece x k) = μ (Ico 0 (cutPoint x ((k : ℕ) + 1))) - μ (Ico 0 (cutPoint x k)) := by
  have h := measure_union (μ := μ) (s₁ := Ico 0 (cutPoint x k)) Ico_disjoint_Ico_same
    (measurableSet_Ico (a := cutPoint x k) (b := cutPoint x ((k : ℕ) + 1)))
  rw [Ico_union_Ico_eq_Ico (cutPoint_nonneg hx _) (monotone_cutPoint hx (Nat.le_succ _))] at h
  rw [h, ENNReal.add_sub_cancel_left hfin, piece]

/-- Each cut point depends continuously on the lengths. -/
@[fun_prop]
theorem continuous_cutPoint (k : ℕ) : Continuous fun x : Fin (n + 1) → ℝ => cutPoint x k :=
  continuous_finsetSum _ fun j _ => continuous_apply j

/-- **Continuity of piece values.** If `μ [0, 1)` is finite and `μ` has no atom in `[0, 1)`, the
value `μ (piece x k)` is continuous in the cut-set `x`. -/
theorem continuousOn_measure_piece (μ : Measure ℝ) (hfin : μ (Ico 0 1) ≠ ∞)
    (hatom : ∀ t ∈ Ico (0 : ℝ) 1, μ {t} = 0) (k : Fin (n + 1)) :
    ContinuousOn (fun x => μ (piece x k)) (simplex (Fin (n + 1))) := by
  intro x hx
  have hF := Measure.continuousOn_measure_Ico μ hfin hatom
  have hc : ∀ m : ℕ, ContinuousWithinAt (fun y => μ (Ico 0 (cutPoint y m)))
      (simplex (Fin (n + 1))) x := fun m =>
    hF.comp (continuous_cutPoint m).continuousOn (fun y hy => cutPoint_mem_Icc hy m) x hx
  have hlt : ∀ y ∈ simplex (Fin (n + 1)), μ (Ico 0 (cutPoint y k)) ≠ ∞ := fun y hy =>
    ne_top_of_le_ne_top hfin (measure_mono (Ico_subset_Ico_right (cutPoint_mem_Icc hy _).2))
  refine ContinuousWithinAt.congr (ENNReal.Tendsto.sub (hc ((k : ℕ) + 1)) (hc k)
    (.inr (hlt x hx))) (fun y hy => ?_) ?_
  · exact measure_piece_eq_sub μ (mem_simplex_iff.1 hy).1 k (hlt y hy)
  · exact measure_piece_eq_sub μ (mem_simplex_iff.1 hx).1 k (hlt x hx)

end TauCeti.FairDivision
