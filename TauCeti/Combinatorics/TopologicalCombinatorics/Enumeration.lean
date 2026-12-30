/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Data.Fin.Tuple.Spacing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Counting Kuhn cells and grid points

The `N`-th staircase subdivision of the `n`-simplex has `N ^ n` cells. In cumulative
coordinates, a cell is a weakly increasing vector in `[0, N)` together with a step order
that visits tied coordinates in decreasing coordinate order. Recording these coordinates
in reverse step order gives a word of length `n` on `N` letters. Stable sorting recovers
the cumulative coordinates and the step order, proving `card_kuhnCells`.

The membership criterion `mem_kuhnCells_iff_prefixSum` also tests whether a proposed
staircase extension of a face stays inside the simplex.

The grid itself has `(N + n).choose n` points (`card_simplexGrid`): they are the ways to write `N`
as an ordered sum of `n + 1` natural numbers.

The subdivision is due to H. W. Kuhn, *Some combinatorial lemmas in topology* (1960).
The counting argument is adapted from the unmerged TauCetiProject/TauCeti#56844, using
Mathlib's `Tuple.sort` and its characterization by monotonicity and stability.
-/

public section

namespace TauCeti.TopologicalCombinatorics

open Finset
open scoped BigOperators

/-- Record each base partial sum in reverse step order so that ties can be sorted stably. -/
private def kuhnCellWord {n : ℕ} (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    Fin n → ℤ :=
  fun j ↦ prefixSum ((c.2 j.rev).val + 1) c.1

/-- Read the sorted word as partial sums and undo the sorting permutation. -/
private def kuhnCellOfWord {n : ℕ} (N : ℕ) (f : Fin n → ℤ) :
    (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n) :=
  let z := f ∘ Tuple.sort f
  (tupleSpacings 0 (N : ℤ) z,
    Fin.revPerm.trans (Tuple.sort f).symm)

private theorem prefixSum_kuhnCellOfWord_castSucc {n : ℕ} (N : ℕ) (f : Fin n → ℤ)
    (i : Fin n) :
    prefixSum (i.val + 1) (kuhnCellOfWord N f).1 = f (Tuple.sort f i) := by
  simp [kuhnCellOfWord]

private theorem kuhnCellOfWord_mem {n N : ℕ} {f : Fin n → ℤ}
    (hf : f ∈ Fintype.piFinset (fun _ : Fin n ↦ Ico (0 : ℤ) (N : ℤ))) :
    kuhnCellOfWord N f ∈ kuhnCells n N := by
  rw [← Prod.mk.eta (p := kuhnCellOfWord N f), mem_kuhnCells_iff_prefixSum]
  simp only [prefixSum_kuhnCellOfWord_castSucc]
  refine ⟨by simp [kuhnCellOfWord],
    fun i ↦ mem_Ico.mp (Fintype.mem_piFinset.mp hf (Tuple.sort f i)),
    Tuple.monotone_sort f, fun i j hij heq ↦ ?_⟩
  have hs := Tuple.isStable_sort f hij.le heq
  have hlt := hs.lt_of_ne ((Tuple.sort f).injective.ne hij.ne)
  simpa [kuhnCellOfWord] using Fin.rev_lt_rev.mpr hlt

private theorem kuhnCellWord_mem {n N : ℕ} {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)}
    (hc : c ∈ kuhnCells n N) :
    kuhnCellWord c ∈ Fintype.piFinset (fun _ : Fin n ↦ Ico (0 : ℤ) (N : ℤ)) := by
  obtain ⟨v, σ⟩ := c
  have hbounds := (mem_kuhnCells_iff_prefixSum.mp hc).2.1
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
  obtain ⟨_, _, hm, ht⟩ := mem_kuhnCells_iff_prefixSum.mp hc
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
  refine Prod.ext (eq_of_sum_eq_of_forall_prefixSum_eq (by simp [kuhnCellOfWord, hsum])
    fun i ↦ ?_) ?_
  · rw [prefixSum_kuhnCellOfWord_castSucc, ← hπ]
    exact congrFun hword i
  · ext i
    simp [kuhnCellOfWord, ← hπ, π]

/-- The `N`-th subdivision of the `n`-simplex has `N ^ n` Kuhn cells. -/
@[simp] theorem card_kuhnCells (n N : ℕ) : (kuhnCells n N).card = N ^ n := by
  calc
    _ = (Fintype.piFinset (fun _ : Fin n ↦ Ico (0 : ℤ) (N : ℤ))).card :=
      card_bij' (fun c _ ↦ kuhnCellWord c) (fun f _ ↦ kuhnCellOfWord N f)
        (fun _ ↦ kuhnCellWord_mem) (fun _ ↦ kuhnCellOfWord_mem)
        (fun _ ↦ kuhnCellOfWord_kuhnCellWord) (fun f _ ↦ kuhnCellWord_kuhnCellOfWord N f)
    _ = N ^ n := by simp

/-- The grid of the `N`-th subdivision of the `n`-simplex has `(N + n).choose n` points. -/
@[simp] theorem card_simplexGrid (n N : ℕ) : (simplexGrid n N).card = (N + n).choose n := by
  -- the grid points are the functions `Fin (n + 1) → ℕ` with sum `N`, cast to `ℤ`
  have h : simplexGrid n N = (piAntidiag univ N).image fun f i => ((f i : ℕ) : ℤ) := by
    ext x
    simp only [mem_simplexGrid, mem_image, mem_piAntidiag, mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨hx, hsum⟩
      lift x to Fin (n + 1) → ℕ using hx
      exact ⟨x, by simpa [← Nat.cast_sum] using hsum, rfl⟩
    · rintro ⟨f, rfl, rfl⟩
      simp
  rw [h, card_image_of_injective _ fun f g hfg => funext fun i => by simpa using congrFun hfg i,
    card_piAntidiag_nat_eq_choose, card_fin, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_comm n,
    Nat.choose_symm_add]

end TauCeti.TopologicalCombinatorics
