/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.MeasureTheory.Measure.Interval
import Mathlib.Order.Interval.Set.Union
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Cut-sets of the unit interval and their pieces

A cut-set for `m` pieces is a vector `x : Fin m → ℝ` of piece lengths. When it lies in the
probability simplex `TauCeti.simplex (Fin m)`, it cuts the cake `[0, 1)` into `m` consecutive
half-open intervals. The `k`-th cut point `cutPoint x k`, for `k : ℕ`, is the total length of the
pieces with index below `k`, and the `k`-th piece `piece x k` is the interval from
`cutPoint x k` to `cutPoint x (k + 1)`, the successor being taken in `ℕ`, never in `Fin m`. A
piece of length zero is empty.

This is the setting of the existence theorems of cake cutting with connected pieces, where each
player values the cake through a measure on `ℝ` and a division is a cut-set together with an
assignment of its pieces to the players: proportional division by the moving-knife procedure
(Karlin–Peres, *Game Theory, Alive*, §11.1) and envy-free division through Sperner's lemma
(Su, *Rental harmony: Sperner's lemma in fair division*, §3–4). The existence proofs pass to
limits of cut-sets, which needs the set of cut-sets to be compact, as it is by
`TauCeti.isCompact_simplex`, and the values of the pieces to depend continuously on the cut-set.

## Main results

* `TauCeti.FairDivision.cutPoint_succ`: consecutive cut points differ by the length of the piece
  between them, so `piece x k` is the interval from `cutPoint x k` of length `x k`
  (`TauCeti.FairDivision.piece_eq_Ico_add`).
* `TauCeti.FairDivision.cutPoint_eq_partialSum`: at the indices `k ≤ m` the cut points are the
  partial sums `Fin.partialSum x`; indexing by `ℕ` lets `cutPoint x (k + 1)` be written for
  `k : Fin m` with the successor taken in `ℕ`.
* `TauCeti.FairDivision.cutPoint_monotone`, `TauCeti.FairDivision.cutPoint_mem_Icc`: for
  nonnegative lengths the cut points increase with `k`, and for a cut-set they run from `0` to
  `1`.
* `TauCeti.FairDivision.pairwise_disjoint_piece`,
  `TauCeti.FairDivision.iUnion_piece_of_mem_simplex`: the pieces of a cut-set are pairwise
  disjoint and their union is `[0, 1)`.
* `TauCeti.FairDivision.piece_eq_empty_iff`, `TauCeti.FairDivision.measure_piece_of_nonpos`: a
  piece is empty exactly when its length is nonpositive, and then every measure gives it value
  `0`.
* `TauCeti.FairDivision.sum_measure_piece_of_mem_simplex`: for every measure, the values of the
  pieces of a cut-set add up to the value of `[0, 1)`.
* `TauCeti.FairDivision.measure_Ico_cutPoint_succ`: the value of `[0, cutPoint x (k + 1))` is the
  value of `[0, cutPoint x k)` plus the value of the `k`-th piece.
* `TauCeti.FairDivision.continuousOn_measure_piece`: for a measure that is finite on `[0, 1)`
  and gives no point of `[0, 1)` positive mass, the value of each piece is a continuous function
  of the cut-set.
-/

public section

open Set MeasureTheory
open scoped ENNReal Function

namespace TauCeti.FairDivision

variable {m : ℕ}

/-- The `k`-th cut point of the piece lengths `x`: the total length of the pieces with index
below `k`. -/
noncomputable def cutPoint (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k, x j

/-- The `k`-th piece of the piece lengths `x`: the half-open interval from the `k`-th to the
`(k + 1)`-th cut point. -/
noncomputable def piece (x : Fin m → ℝ) (k : Fin m) : Set ℝ :=
  Ico (cutPoint x k) (cutPoint x ((k : ℕ) + 1))

variable (x : Fin m → ℝ)

/-- The `k`-th cut point is the sum of the lengths of the pieces with index below `k`. -/
theorem cutPoint_def (k : ℕ) :
    cutPoint x k = ∑ j ∈ Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k, x j :=
  (rfl)

/-- The `k`-th piece is the half-open interval between the `k`-th and `(k + 1)`-th cut points. -/
theorem piece_def (k : Fin m) : piece x k = Ico (cutPoint x k) (cutPoint x ((k : ℕ) + 1)) :=
  (rfl)

/-- Prepending a piece shifts every subsequent cut point by its length. At a finite index `↑k + 1`
the simplifier prefers `cutPoint_succ`. -/
@[simp low]
theorem cutPoint_cons_succ (y : ℝ) (k : ℕ) :
    cutPoint (Fin.cons y x : Fin (m + 1) → ℝ) (k + 1) = y + cutPoint x k := by
  simp only [cutPoint_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ite_true, Nat.add_lt_add_iff_right]

/-- The first cut point is `0`. -/
@[simp]
theorem cutPoint_zero : cutPoint x 0 = 0 := by
  simp [cutPoint_def]

/-- From the `m`-th on, the cut points are the total length of all the pieces. -/
theorem cutPoint_eq_sum_of_le {k : ℕ} (hk : m ≤ k) : cutPoint x k = ∑ j, x j := by
  rw [cutPoint_def, Finset.filter_true_of_mem fun j _ ↦ j.isLt.trans_le hk]

/-- Consecutive cut points differ by the length of the piece between them. -/
@[simp]
theorem cutPoint_succ (k : Fin m) : cutPoint x ((k : ℕ) + 1) = cutPoint x k + x k := by
  have h : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k + 1) =
      insert k (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [cutPoint_def, cutPoint_def, h, Finset.sum_insert (by simp), add_comm]

/-- At the indices `k ≤ m`, the cut points are the partial sums `Fin.partialSum x`. -/
theorem cutPoint_eq_partialSum (k : Fin (m + 1)) : cutPoint x k = Fin.partialSum x k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih => rw [Fin.val_succ, cutPoint_succ, Fin.partialSum_succ, ← ih, Fin.val_castSucc]

/-- The `k`-th cut point depends continuously on the piece lengths. -/
@[fun_prop]
theorem continuous_cutPoint (k : ℕ) : Continuous fun x : Fin m → ℝ ↦ cutPoint x k := by
  simp only [cutPoint_def]
  fun_prop

/-- The `k`-th piece is the half-open interval of length `x k` starting at the `k`-th cut
point. -/
theorem piece_eq_Ico_add (k : Fin m) : piece x k = Ico (cutPoint x k) (cutPoint x k + x k) := by
  rw [piece_def, cutPoint_succ]

/-- A point lies in the `k`-th piece when it lies between the `k`-th and `(k + 1)`-th cut
points, the first included and the second excluded. -/
@[simp]
theorem mem_piece {k : Fin m} {t : ℝ} :
    t ∈ piece x k ↔ cutPoint x k ≤ t ∧ t < cutPoint x ((k : ℕ) + 1) := by
  rw [piece_def, mem_Ico]

/-- Pieces are Borel sets. -/
@[measurability]
theorem measurableSet_piece (k : Fin m) : MeasurableSet (piece x k) := by
  rw [piece_def]
  exact measurableSet_Ico

/-- A piece is empty exactly when its length is nonpositive. -/
@[simp]
theorem piece_eq_empty_iff {k : Fin m} : piece x k = ∅ ↔ x k ≤ 0 := by
  rw [piece_eq_Ico_add, Ico_eq_empty_iff, not_lt, add_le_iff_nonpos_right]

/-- A piece is nonempty exactly when its length is positive. -/
@[simp]
theorem nonempty_piece {k : Fin m} : (piece x k).Nonempty ↔ 0 < x k := by
  rw [piece_eq_Ico_add, nonempty_Ico, lt_add_iff_pos_right]

variable {x}

/-- A piece of nonpositive length is empty, so every measure gives it value `0`. -/
theorem measure_piece_of_nonpos (μ : Measure ℝ) {k : Fin m} (hk : x k ≤ 0) :
    μ (piece x k) = 0 := by
  rw [(piece_eq_empty_iff x).2 hk, measure_empty]

/-- For nonnegative piece lengths the cut points are nonnegative. -/
theorem cutPoint_nonneg (hx : ∀ j, 0 ≤ x j) (k : ℕ) : 0 ≤ cutPoint x k :=
  Finset.sum_nonneg fun j _ ↦ hx j

/-- For nonnegative piece lengths the cut points increase with `k`. -/
theorem cutPoint_monotone (hx : ∀ j, 0 ≤ x j) : Monotone (cutPoint x) := by
  intro k l hkl
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j ↦ ?_) fun j _ _ ↦ hx j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hj ↦ hj.trans_le hkl

/-- For nonnegative piece lengths no cut point exceeds the total length. -/
theorem cutPoint_le_sum (hx : ∀ j, 0 ≤ x j) (k : ℕ) : cutPoint x k ≤ ∑ j, x j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hx j

/-- The cut points of a cut-set lie in `[0, 1]`. -/
theorem cutPoint_mem_Icc (hx : x ∈ simplex (Fin m)) (k : ℕ) : cutPoint x k ∈ Icc 0 1 := by
  obtain ⟨hx0, hx1⟩ := mem_simplex_iff.1 hx
  exact ⟨cutPoint_nonneg hx0 k, hx1 ▸ cutPoint_le_sum hx0 k⟩

/-- From the `m`-th on, the cut points of a cut-set are `1`. -/
theorem cutPoint_eq_one (hx : x ∈ simplex (Fin m)) {k : ℕ} (hk : m ≤ k) : cutPoint x k = 1 :=
  (cutPoint_eq_sum_of_le x hk).trans (mem_simplex_iff.1 hx).2

/-- For nonnegative piece lengths the pieces are pairwise disjoint. -/
theorem pairwise_disjoint_piece (hx : ∀ j, 0 ≤ x j) : Pairwise (Disjoint on piece x) := by
  intro j k hjk
  have h := (cutPoint_monotone hx).pairwise_disjoint_on_Ico_succ (Fin.val_injective.ne hjk)
  simp only [Function.onFun, Order.succ_eq_add_one] at h
  simpa only [Function.onFun, piece_def] using h

/-- For nonnegative piece lengths the pieces cover the interval from `0` to the total length. -/
theorem iUnion_piece (hx : ∀ j, 0 ≤ x j) : ⋃ k, piece x k = Ico 0 (∑ j, x j) := by
  refine (iUnion_subset fun k ↦ ?_).antisymm ?_
  · rw [piece_def]
    exact Ico_subset_Ico (cutPoint_nonneg hx k) (cutPoint_le_sum hx _)
  · have h := Ico_subset_biUnion_Ico m (cutPoint x)
    rw [cutPoint_zero, cutPoint_eq_sum_of_le x le_rfl] at h
    refine h.trans (iUnion₂_subset fun i hi ↦ ?_)
    have hi : i < m := Finset.mem_range.1 hi
    exact (piece_def x ⟨i, hi⟩).symm.subset.trans (subset_iUnion (piece x) ⟨i, hi⟩)

/-- The pieces of a cut-set cover the cake `[0, 1)`. -/
theorem iUnion_piece_of_mem_simplex (hx : x ∈ simplex (Fin m)) : ⋃ k, piece x k = Ico 0 1 := by
  obtain ⟨hx0, hx1⟩ := mem_simplex_iff.1 hx
  rw [iUnion_piece hx0, hx1]

/-- For nonnegative piece lengths and every measure, the values of the pieces add up to the
value of the interval from `0` to the total length. -/
theorem sum_measure_piece (μ : Measure ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ k, μ (piece x k) = μ (Ico 0 (∑ j, x j)) := by
  rw [← iUnion_piece hx, measure_iUnion (pairwise_disjoint_piece hx) (measurableSet_piece x),
    tsum_fintype]

/-- For every measure, the values of the pieces of a cut-set add up to the value of the cake
`[0, 1)`. -/
theorem sum_measure_piece_of_mem_simplex (μ : Measure ℝ) (hx : x ∈ simplex (Fin m)) :
    ∑ k, μ (piece x k) = μ (Ico 0 1) := by
  obtain ⟨hx0, hx1⟩ := mem_simplex_iff.1 hx
  rw [sum_measure_piece μ hx0, hx1]

/-- For nonnegative piece lengths and every measure, the value of `[0, c')` is the value of
`[0, c)` plus the value of the piece from `c` to `c'`, where `c` and `c'` are consecutive cut
points. -/
theorem measure_Ico_cutPoint_succ (μ : Measure ℝ) (hx : ∀ j, 0 ≤ x j) (k : Fin m) :
    μ (Ico 0 (cutPoint x ((k : ℕ) + 1))) = μ (Ico 0 (cutPoint x k)) + μ (piece x k) := by
  rw [piece_def, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
    Ico_union_Ico_eq_Ico (cutPoint_nonneg hx k) (cutPoint_monotone hx (Nat.le_succ _))]

/-- When the preceding pieces have finite total value, subtracting consecutive cumulative
values gives the value of the piece. -/
theorem measure_piece_eq_sub (μ : Measure ℝ) (hx : ∀ j, 0 ≤ x j) (k : Fin m)
    (hfin : μ (Ico 0 (cutPoint x k)) ≠ ∞) :
    μ (piece x k) = μ (Ico 0 (cutPoint x ((k : ℕ) + 1))) - μ (Ico 0 (cutPoint x k)) := by
  rw [measure_Ico_cutPoint_succ μ hx, ENNReal.add_sub_cancel_left hfin]

/-- For a measure that is finite on the cake `[0, 1)` and gives no point of it positive mass, the
value of each piece is a continuous function of the cut-set. -/
theorem continuousOn_measure_piece {μ : Measure ℝ} (hfin : μ (Ico 0 1) ≠ ∞)
    (hatom : ∀ t ∈ Ico (0 : ℝ) 1, μ {t} = 0) (k : Fin m) :
    ContinuousOn (fun x ↦ μ (piece x k)) (simplex (Fin m)) := by
  have hc (j : ℕ) : ContinuousOn (fun x ↦ μ (Ico 0 (cutPoint x j))) (simplex (Fin m)) :=
    (continuousOn_measure_Ico hfin hatom).comp (continuous_cutPoint j).continuousOn
      fun x hx ↦ cutPoint_mem_Icc hx j
  have hlt {y : Fin m → ℝ} (hy : y ∈ simplex (Fin m)) (j : ℕ) : μ (Ico 0 (cutPoint y j)) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono (Ico_subset_Ico_right (cutPoint_mem_Icc hy j).2))
  -- On the simplex, the value of the piece is a difference of two continuous finite values.
  have heq {y : Fin m → ℝ} (hy : y ∈ simplex (Fin m)) :
      μ (piece y k) = μ (Ico 0 (cutPoint y ((k : ℕ) + 1))) - μ (Ico 0 (cutPoint y k)) :=
    measure_piece_eq_sub μ (mem_simplex_iff.1 hy).1 k (hlt hy k)
  intro x hx
  exact ContinuousWithinAt.congr (ENNReal.Tendsto.sub (hc _ x hx) (hc _ x hx) (Or.inr (hlt hx k)))
    (fun y hy ↦ heq hy) (heq hx)

end TauCeti.FairDivision
