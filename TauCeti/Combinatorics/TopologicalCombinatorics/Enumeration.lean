/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Basic

/-!
# Counting Kuhn cells

The `N`-th staircase subdivision of the `n`-simplex has `N ^ n` cells. In cumulative
coordinates, a cell is a weakly increasing vector in `[0, N)` together with a step order
that visits tied coordinates in decreasing coordinate order. Recording these coordinates
in reverse step order gives a word of length `n` on `N` letters. Stable sorting recovers
the cumulative coordinates and the step order, proving `card_kuhnCells`.

The membership criterion `mem_kuhnCells_iff_prefixSum` also tests whether a proposed
staircase extension of a face stays inside the simplex.

The subdivision is due to H. W. Kuhn, *Some combinatorial lemmas in topology* (1960).
The counting argument is adapted from the unmerged TauCetiProject/TauCeti#56844, using
Mathlib's `Tuple.sort` and its characterization by monotonicity and stability.
-/

public section

namespace TauCeti.TopologicalCombinatorics

open Finset
open scoped BigOperators

/-- Grid membership is equivalent to having total `N` and weakly increasing partial sums
between zero and `N`. -/
theorem mem_simplexGrid_iff_prefixSum {n N : ℕ} {x : Fin (n + 1) → ℤ} :
    x ∈ simplexGrid n N ↔ (∑ j, x j = (N : ℤ)) ∧
      (∀ i : Fin n, 0 ≤ prefixSum (i.val + 1) x ∧ prefixSum (i.val + 1) x ≤ (N : ℤ)) ∧
      Monotone (fun i : Fin n ↦ prefixSum (i.val + 1) x) := by
  rw [mem_simplexGrid]
  constructor
  · rintro ⟨hx, hsum⟩
    have hm := monotone_prefixSum (x := x) hx
    refine ⟨hsum, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ hm (Nat.succ_le_succ hij)⟩
    · simpa using hm (Nat.zero_le (i.val + 1))
    · rw [← hsum, ← prefixSum_of_le (le_refl (n + 1))]
      exact hm (by omega)
  · rintro ⟨hsum, hb, hm⟩
    refine ⟨fun i ↦ ?_, hsum⟩
    cases n with
    | zero =>
      have hN : 0 ≤ (N : ℤ) := by omega
      simpa [Fin.eq_zero i] using hN.trans_eq hsum.symm
    | succ n =>
      revert i
      refine Fin.lastCases ?_ (Fin.cases ?_ ?_)
      · have h := (hb (Fin.last n)).2
        rw [← hsum, Fin.val_last, ← prefixSum_of_le (le_refl (n + 2)),
          prefixSum_succ (Nat.lt_succ_self (n + 1)) x] at h
        simpa [Fin.last] using h
      · simpa using (hb 0).1
      · intro i
        have h := hm (Fin.castSucc_le_succ i)
        simp only [Fin.val_castSucc, Fin.val_succ] at h
        rw [prefixSum_succ (by omega : i.val + 1 < n + 2) x] at h
        have hi : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = i.succ.castSucc := Fin.ext rfl
        simpa only [hi, le_add_iff_nonneg_right] using h

/-- A pair of total `N` is a cell precisely when the base partial sums are weakly increasing,
lie in `[0, N)`, and equal partial sums are stepped through in decreasing coordinate order. -/
theorem mem_kuhnCells_iff_prefixSum {n N : ℕ} {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} (hv : ∑ i, v i = (N : ℤ)) :
    (v, σ) ∈ kuhnCells n N ↔
      (∀ i : Fin n, 0 ≤ prefixSum (i.val + 1) v ∧ prefixSum (i.val + 1) v < (N : ℤ)) ∧
      Monotone (fun i : Fin n ↦ prefixSum (i.val + 1) v) ∧
      ∀ ⦃i j : Fin n⦄, i < j → prefixSum (i.val + 1) v = prefixSum (j.val + 1) v →
        σ.symm j < σ.symm i := by
  have hvertex (t : Fin (n + 1)) (i : Fin n) :
      prefixSum (i.val + 1) (kuhnVertex v σ t) =
        prefixSum (i.val + 1) v + if (σ.symm i).castSucc < t then 1 else 0 := by
    have hfilter : univ.filter (fun j : Fin (n + 1) => j.val < i.val + 1) =
        Iic i.castSucc := by
      simpa only [Nat.lt_succ_iff, Fin.le_iff_val_le_val, Fin.val_castSucc] using
        (filter_ge_eq_Iic (a := i.castSucc))
    simpa only [prefixSum_def, hfilter] using sum_Iic_kuhnVertex_castSucc v σ t i
  simp only [mem_kuhnCells_iff_kuhnCellVertices_subset, subset_iff, mem_kuhnCellVertices,
    forall_exists_index, forall_apply_eq_imp_iff, mem_simplexGrid_iff_prefixSum,
    sum_kuhnVertex, hv, true_and]
  constructor
  · intro h
    have hbase := h 0
    rw [kuhnVertex_zero] at hbase
    refine ⟨fun i ↦ ⟨(hbase.1 i).1, ?_⟩, hbase.2, ?_⟩
    · have hi := ((h (Fin.last n)).1 i).2
      have ht : (σ.symm i).castSucc < Fin.last n := Fin.castSucc_lt_last _
      rw [hvertex, ite_eq_left ht] at hi
      omega
    · intro i j hij heq
      have hle := (h (σ.symm i).succ).2 hij.le
      simp only [hvertex, Fin.castSucc_lt_succ_iff, le_refl, ite_true, heq] at hle
      have hj : σ.symm j ≤ σ.symm i := by
        by_contra hnot
        rw [ite_eq_right hnot] at hle
        omega
      exact hj.lt_of_ne (σ.symm.injective.ne hij.ne')
  · rintro ⟨hb, hm, ht⟩ t
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hvertex]
      have := hb i
      split_ifs <;> omega
    · intro i j hij
      obtain rfl | hij := hij.eq_or_lt
      · rfl
      simp only [hvertex]
      obtain heq | hlt := (hm hij.le).eq_or_lt
      · dsimp only at heq
        have horder := ht hij heq
        simp only [Fin.lt_def, Fin.val_castSucc] at horder ⊢
        split_ifs <;> omega
      · dsimp only at hlt
        split_ifs <;> omega

/-- Record each base partial sum in reverse step order so that ties can be sorted stably. -/
private def kuhnCellWord {n : ℕ} (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    Fin n → ℤ :=
  fun j ↦ prefixSum ((c.2 j.rev).val + 1) c.1

/-- Read the sorted word as partial sums and undo the sorting permutation. -/
private def kuhnCellOfWord {n : ℕ} (N : ℕ) (f : Fin n → ℤ) :
    (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n) :=
  let z := f ∘ Tuple.sort f
  (fun i ↦ Fin.snoc (α := fun _ ↦ ℤ) z (N : ℤ) i - Fin.cons (α := fun _ ↦ ℤ) 0 z i,
    Fin.revPerm.trans (Tuple.sort f).symm)

private theorem prefixSum_kuhnCellOfWord {n : ℕ} (N : ℕ) (f : Fin n → ℤ)
    (i : Fin (n + 1)) :
    prefixSum (i.val + 1) (kuhnCellOfWord N f).1 =
      Fin.snoc (α := fun _ ↦ ℤ) (f ∘ Tuple.sort f) (N : ℤ) i := by
  induction i using Fin.induction with
  | zero => simp [kuhnCellOfWord]
  | succ i ih =>
    have hi : i.val + 1 < n + 1 := by omega
    have hs : (⟨i.val + 1, hi⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.snoc_castSucc] at *
    rw [prefixSum_succ hi, ih, hs]
    simp [kuhnCellOfWord]

private theorem prefixSum_kuhnCellOfWord_castSucc {n : ℕ} (N : ℕ) (f : Fin n → ℤ)
    (i : Fin n) :
    prefixSum (i.val + 1) (kuhnCellOfWord N f).1 = f (Tuple.sort f i) := by
  simpa only [Fin.val_castSucc, Fin.snoc_castSucc, Function.comp_apply] using
    prefixSum_kuhnCellOfWord N f i.castSucc

private theorem sum_kuhnCellOfWord {n : ℕ} (N : ℕ) (f : Fin n → ℤ) :
    ∑ i, (kuhnCellOfWord N f).1 i = (N : ℤ) := by
  simpa [prefixSum_of_le le_rfl] using prefixSum_kuhnCellOfWord N f (Fin.last n)

private theorem kuhnCellOfWord_mem {n N : ℕ} {f : Fin n → ℤ}
    (hf : f ∈ Fintype.piFinset (fun _ : Fin n ↦ Ico (0 : ℤ) (N : ℤ))) :
    kuhnCellOfWord N f ∈ kuhnCells n N := by
  rw [← Prod.mk.eta (p := kuhnCellOfWord N f), mem_kuhnCells_iff_prefixSum (sum_kuhnCellOfWord N f)]
  simp only [prefixSum_kuhnCellOfWord_castSucc]
  refine ⟨fun i ↦ mem_Ico.mp (Fintype.mem_piFinset.mp hf (Tuple.sort f i)),
    Tuple.monotone_sort f, fun i j hij heq ↦ ?_⟩
  have hs := Tuple.isStable_sort f hij.le heq
  have hlt := hs.lt_of_ne ((Tuple.sort f).injective.ne hij.ne)
  simpa [kuhnCellOfWord] using Fin.rev_lt_rev.mpr hlt

private theorem kuhnCellWord_mem {n N : ℕ} {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)}
    (hc : c ∈ kuhnCells n N) :
    kuhnCellWord c ∈ Fintype.piFinset (fun _ : Fin n ↦ Ico (0 : ℤ) (N : ℤ)) := by
  obtain ⟨v, σ⟩ := c
  have hbounds := ((mem_kuhnCells_iff_prefixSum (mem_kuhnCells.mp hc).2).mp hc).1
  exact Fintype.mem_piFinset.mpr fun j ↦ mem_Ico.mpr (hbounds (σ j.rev))

private theorem kuhnCellWord_kuhnCellOfWord {n : ℕ} (N : ℕ) (f : Fin n → ℤ) :
    kuhnCellWord (kuhnCellOfWord N f) = f := by
  funext j
  simp only [kuhnCellWord, prefixSum_kuhnCellOfWord_castSucc]
  simp [kuhnCellOfWord]

private theorem kuhnCellOfWord_kuhnCellWord {n N : ℕ}
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} (hc : c ∈ kuhnCells n N) :
    kuhnCellOfWord N (kuhnCellWord c) = c := by
  obtain ⟨v, σ⟩ := c
  have hsum := (mem_kuhnCells.mp hc).2
  obtain ⟨_, hm, ht⟩ := (mem_kuhnCells_iff_prefixSum hsum).mp hc
  let π := σ.symm.trans Fin.revPerm
  have hword : kuhnCellWord (v, σ) ∘ π = fun i ↦ prefixSum (i.val + 1) v := by
    funext i
    simp [kuhnCellWord, π]
  have hπ : π = Tuple.sort (kuhnCellWord (v, σ)) := by
    refine Tuple.eq_sort_iff.mpr ⟨hword ▸ hm, fun i j hij heq ↦ ?_⟩
    obtain rfl | hij := hij.eq_or_lt
    · rfl
    have hbase : prefixSum (i.val + 1) v = prefixSum (j.val + 1) v := by
      rw [← congrFun hword i, ← congrFun hword j, Function.comp_apply, Function.comp_apply]
      exact heq
    exact Fin.rev_le_rev.mpr (ht hij hbase).le
  refine Prod.ext (eq_of_forall_prefixSum_eq fun k ↦ ?_) ?_
  · cases k with
    | zero => simp
    | succ k =>
      by_cases hk : k < n
      · let i : Fin n := ⟨k, hk⟩
        rw [prefixSum_kuhnCellOfWord_castSucc N (kuhnCellWord (v, σ)) i, ← hπ]
        exact congrFun hword i
      · rw [prefixSum_of_le (by omega : n + 1 ≤ k + 1),
          prefixSum_of_le (by omega : n + 1 ≤ k + 1), sum_kuhnCellOfWord, hsum]
  · ext i
    simp [kuhnCellOfWord, ← hπ, π]

/-- The `N`-th subdivision of the `n`-simplex has `N ^ n` Kuhn cells. -/
theorem card_kuhnCells (n N : ℕ) : (kuhnCells n N).card = N ^ n := by
  calc
    _ = (Fintype.piFinset (fun _ : Fin n ↦ Ico (0 : ℤ) (N : ℤ))).card :=
      card_bij' (fun c _ ↦ kuhnCellWord c) (fun f _ ↦ kuhnCellOfWord N f)
        (fun _ ↦ kuhnCellWord_mem) (fun _ ↦ kuhnCellOfWord_mem)
        (fun _ ↦ kuhnCellOfWord_kuhnCellWord) (fun f _ ↦ kuhnCellWord_kuhnCellOfWord N f)
    _ = N ^ n := by simp

end TauCeti.TopologicalCombinatorics
