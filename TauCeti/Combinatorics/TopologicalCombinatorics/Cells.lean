/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Combinatorics.TopologicalCombinatorics.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Cells of the Kuhn subdivision

A Kuhn cell is a base point and a permutation of the steps whose entire staircase lies
in the simplex grid. The vertex set determines the cell, and any two of its vertices
differ by at most one in each coordinate. These properties let one work with facets
as sets of grid points. In partial-sum coordinates each step increases one coordinate by one.
The coordinates must stay weakly increasing, so steps for equal base partial sums occur
in decreasing coordinate order. This gives a bijection between the cells and words of
length `n` on `N` letters by recording the base partial sum of each step in reverse
step order and recovering the permutation by stable sorting.

See H. W. Kuhn, *Some combinatorial lemmas in topology* (1960) for the staircase subdivision.
-/

public section

namespace TauCeti.TopologicalCombinatorics

open Finset
open scoped BigOperators

/-- The base-point and step-order pairs whose staircase vertices all lie in the grid. -/
def kuhnCells (n N : ℕ) : Finset ((Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :=
  (simplexGrid n N ×ˢ univ).filter fun c ↦
    ∀ t, kuhnVertex c.1 c.2 t ∈ simplexGrid n N

/-- The entire staircase lies in the grid precisely for the pairs enumerated by `kuhnCells`. -/
@[simp] theorem mem_kuhnCells {n N : ℕ}
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ kuhnCells n N ↔ ∀ t, kuhnVertex c.1 c.2 t ∈ simplexGrid n N := by
  simp only [kuhnCells, mem_filter, mem_product, mem_univ, and_true]
  exact and_iff_right_of_imp fun h ↦ by simpa using h 0

/-- For a base vector of total `N`, cell membership reduces to coordinate nonnegativity
at every position. -/
theorem mem_kuhnCells_iff_nonneg {n N : ℕ} {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} (hv : ∑ i, v i = (N : ℤ)) :
    (v, σ) ∈ kuhnCells n N ↔ ∀ t i, 0 ≤ kuhnVertex v σ t i := by
  simp only [mem_kuhnCells, mem_simplexGrid, sum_kuhnVertex, hv, and_true]

/-- The partial sum through coordinate `i` increases by one when the step at `i`
has been taken. -/
theorem prefixSum_kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin (n + 1)) (i : Fin n) :
    prefixSum (i.val + 1) (kuhnVertex v σ t) =
      prefixSum (i.val + 1) v + if (σ.symm i).castSucc < t then 1 else 0 := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    have hstep : prefixSum (i.val + 1)
        (Pi.single (σ t).castSucc 1 - Pi.single (σ t).succ 1 : Fin (n + 1) → ℤ) =
        if σ.symm i = t then 1 else 0 := by
      have heq : (σ t).val = i.val ↔ σ.symm i = t := by
        rw [← Fin.ext_iff, Equiv.symm_apply_eq, eq_comm]
      simp only [prefixSum_sub, prefixSum_single, Fin.val_castSucc, Fin.val_succ, ← heq]
      split_ifs <;> omega
    rw [kuhnVertex_succ, prefixSum_add, ih, hstep]
    simp only [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    rcases lt_trichotomy (σ.symm i) t with h | rfl | h
    · simp [h, h.le, h.ne]
    · simp
    · simp [h.not_ge, h.not_gt, h.ne']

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
  simp only [mem_kuhnCells, mem_simplexGrid_iff_prefixSum, sum_kuhnVertex, hv, true_and]
  constructor
  · intro h
    have hbase := h 0
    rw [kuhnVertex_zero] at hbase
    refine ⟨fun i ↦ ⟨(hbase.1 i).1, ?_⟩, hbase.2, ?_⟩
    · have hi := ((h (Fin.last n)).1 i).2
      have ht : (σ.symm i).castSucc < Fin.last n := Fin.castSucc_lt_last _
      rw [prefixSum_kuhnVertex, ite_eq_left ht] at hi
      omega
    · intro i j hij heq
      have hle := (h (σ.symm i).succ).2 hij.le
      simp only [prefixSum_kuhnVertex, Fin.castSucc_lt_succ_iff, le_refl, ite_true, heq] at hle
      have hj : σ.symm j ≤ σ.symm i := by
        by_contra hnot
        rw [ite_eq_right hnot] at hle
        omega
      exact hj.lt_of_ne (σ.symm.injective.ne hij.ne')
  · rintro ⟨hb, hm, ht⟩ t
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [prefixSum_kuhnVertex]
      have := hb i
      split_ifs <;> omega
    · intro i j hij
      obtain rfl | hij := hij.eq_or_lt
      · rfl
      simp only [prefixSum_kuhnVertex]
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
  have hv : v ∈ simplexGrid n N := by simpa using mem_kuhnCells.mp hc 0
  have hbounds := ((mem_kuhnCells_iff_prefixSum (mem_simplexGrid.mp hv).2).mp hc).1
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
  have hv : v ∈ simplexGrid n N := by simpa using mem_kuhnCells.mp hc 0
  have hsum := (mem_simplexGrid.mp hv).2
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

/-- Any two vertices in one Kuhn staircase differ by at most one in every coordinate. -/
theorem abs_sub_kuhnVertex_le_one {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (s t i : Fin (n + 1)) :
    |kuhnVertex v σ s i - kuhnVertex v σ t i| ≤ 1 := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this _ _ (le_of_not_ge h)
  have hprefix (k : ℕ) :
      0 ≤ prefixSum k (kuhnVertex v σ t) - prefixSum k (kuhnVertex v σ s) ∧
      prefixSum k (kuhnVertex v σ t) - prefixSum k (kuhnVertex v σ s) ≤ 1 := by
    cases k with
    | zero => simp
    | succ k =>
      by_cases hk : k < n
      · let j : Fin n := ⟨k, hk⟩
        rw [prefixSum_kuhnVertex v σ t j, prefixSum_kuhnVertex v σ s j]
        split_ifs with ht hs hs
        · omega
        · omega
        · exact ((hs.trans_le h).not_ge (le_of_not_gt ht)).elim
        · omega
      · simp [prefixSum_of_le (by omega : n + 1 ≤ k + 1)]
  have hs := prefixSum_succ i.isLt (kuhnVertex v σ s)
  have ht := prefixSum_succ i.isLt (kuhnVertex v σ t)
  have h₁ := hprefix i.val
  have h₂ := hprefix (i.val + 1)
  simp only [hs, ht, Fin.eta] at h₂
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- The finite set of vertices of a Kuhn staircase. -/
def kuhnCellVertices {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin (n + 1) → ℤ) :=
  univ.image (kuhnVertex v σ)

/-- Each vertex of a staircase is obtained at one of its positions. -/
@[simp] theorem mem_kuhnCellVertices {n : ℕ} {v x : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} :
    x ∈ kuhnCellVertices v σ ↔ ∃ t, kuhnVertex v σ t = x := by
  simp [kuhnCellVertices]

/-- A Kuhn staircase has `n + 1` distinct vertices. -/
@[simp] theorem card_kuhnCellVertices {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) :
    (kuhnCellVertices v σ).card = n + 1 := by
  simp [kuhnCellVertices, card_image_of_injective _ (kuhnVertex_injective v σ)]

/-- Two staircases with the same vertex set have the same vertex at each position. -/
private theorem kuhnVertex_eq_of_kuhnCellVertices_eq {n : ℕ}
    {v w : Fin (n + 1) → ℤ} {σ τ : Equiv.Perm (Fin n)}
    (h : kuhnCellVertices v σ = kuhnCellVertices w τ) (t : Fin (n + 1)) :
    kuhnVertex v σ t = kuhnVertex w τ t := by
  -- The weighted coordinate sum attains its maximum at the base and drops by one per step.
  have hbase {a b : Fin (n + 1) → ℤ} {ρ π : Equiv.Perm (Fin n)}
      (hab : kuhnCellVertices a ρ ⊆ kuhnCellVertices b π) :
      (∑ i, (i.val : ℤ) * a i) ≤ ∑ i, (i.val : ℤ) * b i := by
    obtain ⟨u, hu⟩ := mem_kuhnCellVertices.mp
      (hab (mem_kuhnCellVertices.mpr ⟨0, kuhnVertex_zero a ρ⟩))
    rw [← hu, weighted_sum_kuhnVertex]
    omega
  have hw := le_antisymm (hbase h.le) (hbase h.ge)
  obtain ⟨u, hu⟩ := mem_kuhnCellVertices.mp
    (h.le (mem_kuhnCellVertices.mpr ⟨t, rfl⟩))
  have ht := congrArg (fun x : Fin (n + 1) → ℤ ↦ ∑ i, (i.val : ℤ) * x i) hu
  simp only [weighted_sum_kuhnVertex] at ht
  have hut : u = t := Fin.ext (by omega)
  simpa only [hut] using hu.symm

/-- The vertex set of a Kuhn staircase determines its base and step order. -/
theorem kuhnCellVertices_injective {n : ℕ} :
    Function.Injective (fun c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n) ↦
      kuhnCellVertices c.1 c.2) := by
  rintro ⟨v, σ⟩ ⟨w, τ⟩ h
  have hvertex := kuhnVertex_eq_of_kuhnCellVertices_eq h
  have hbase : v = w := by simpa using hvertex 0
  subst w
  refine Prod.ext rfl (Equiv.symm_bijective.injective ?_)
  ext i
  have hstep (t : Fin (n + 1)) : (σ.symm i).castSucc < t ↔ (τ.symm i).castSucc < t := by
    have heq := congrArg (prefixSum (i.val + 1)) (hvertex t)
    simp only [prefixSum_kuhnVertex] at heq
    constructor
    · intro hσ
      by_contra hτ
      simp only [hσ, hτ, ite_true, ite_false] at heq
      omega
    · intro hτ
      by_contra hσ
      simp only [hσ, hτ, ite_true, ite_false] at heq
      omega
  exact le_antisymm
    (Fin.castSucc_lt_succ_iff.mp ((hstep (τ.symm i).succ).mpr Fin.castSucc_lt_succ))
    (Fin.castSucc_lt_succ_iff.mp ((hstep (σ.symm i).succ).mp Fin.castSucc_lt_succ))

end TauCeti.TopologicalCombinatorics
