/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simplex grids and staircase vertices

`simplexGrid` enumerates the integer barycentric coordinates of the scaled simplex, using
`Fintype.piFinset` for the coordinate box. `kuhnVertex` adds successive differences of the
unit vectors `Pi.single i 1` in the order specified by a permutation. `sum_kuhnVertex` shows
that this operation preserves the coordinate sum. `kuhnVertex_injective` distinguishes the
vertices by the sum of their coordinates weighted by the coordinate indices.

`kuhnVertex_apply` computes a coordinate of a staircase vertex by counting the steps taken
so far that raise and that lower it.

For `N > 0`, `simplexGrid` is the vertex set of the Kuhn triangulation of the scaled
simplex. The staircase chains that stay in `simplexGrid` span its maximal simplices, the cells
`kuhnCells n N`. This triangulation provides the cells for Sperner labellings; see H. W. Kuhn,
*Some combinatorial lemmas in topology* (1960).
-/

public section

open scoped BigOperators Finset

namespace TauCeti.TopologicalCombinatorics

/-- The nonnegative integer coordinate vectors of length `n + 1` with total `N`. -/
def simplexGrid (n N : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (0 : ℤ) N).filter
    fun x => ∑ i, x i = (N : ℤ)

/-- Membership in `simplexGrid n N` is equivalent to nonnegativity and total `N`. -/
@[simp] theorem mem_simplexGrid {n N : ℕ} {x : Fin (n + 1) → ℤ} :
    x ∈ simplexGrid n N ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (N : ℤ) := by
  rw [simplexGrid, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]
  constructor
  · intro ⟨hx, hsum⟩
    exact ⟨fun i => (hx i).1, hsum⟩
  · intro ⟨hx, hsum⟩
    refine ⟨fun i => ⟨hx i, ?_⟩, hsum⟩
    have hi : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    exact hi.trans_eq hsum

/-- Starting at `v`, take the first `t` steps in the order `σ`. At position `j : Fin n`,
the step indexed by `σ j` adds one at `(σ j).castSucc` and subtracts one at `(σ j).succ`.
The result need not be nonnegative. -/
def kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  v + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.castSucc < t),
    (Pi.single (σ j).castSucc 1 - Pi.single (σ j).succ 1)

/-- The staircase vertex at position `0` is the base vector `v`. -/
@[simp] theorem kuhnVertex_zero {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) :
    kuhnVertex v σ 0 = v := by
  simp [kuhnVertex]

/-- The vertex at position `t.succ` is obtained by taking the next step indexed by `σ t`. -/
@[simp] theorem kuhnVertex_succ {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin n) :
    kuhnVertex v σ t.succ = kuhnVertex v σ t.castSucc +
      (Pi.single (σ t).castSucc 1 - Pi.single (σ t).succ 1) := by
  have hfilter :
      Finset.univ.filter (fun j : Fin n => j.castSucc < t.succ) =
        insert t (Finset.univ.filter fun j : Fin n => j.castSucc < t.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, le_iff_eq_or_lt]
  have ht : t ∉ Finset.univ.filter (fun j : Fin n => j.castSucc < t.castSucc) := by
    simp
  simp only [kuhnVertex, hfilter, Finset.sum_insert ht, ← add_assoc]
  rw [add_right_comm]

/-- Every staircase vertex has the same coordinate sum as its base vector `v`. -/
@[simp] theorem sum_kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin (n + 1)) : ∑ i, kuhnVertex v σ t i = ∑ i, v i := by
  have hstep (j : Fin n) :
      ∑ i, (Pi.single (σ j).castSucc 1 - Pi.single (σ j).succ 1 : Fin (n + 1) → ℤ) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_self]
  rw [kuhnVertex]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [hstep, Finset.sum_const_zero, add_zero]

/-- The coordinate-index-weighted sum of a staircase vertex recovers its position. -/
theorem weighted_sum_kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
   (t : Fin (n + 1)) :
   ∑ i, (i.val : ℤ) * kuhnVertex v σ t i = (∑ i, (i.val : ℤ) * v i) - t.val := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
      have hsingle (j : Fin (n + 1)) :
          ∑ i, (i.val : ℤ) * (Pi.single j 1 : Fin (n + 1) → ℤ) i = j.val := by
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      simp only [kuhnVertex_succ, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hsingle, ih, Fin.val_castSucc,
        Fin.val_succ, Nat.cast_add, Nat.cast_one]
      omega

/-- For a fixed base vector `v` and permutation `σ`, the vertices `kuhnVertex v σ t`
are distinct as `t` varies. -/
theorem kuhnVertex_injective {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (kuhnVertex v σ) := by
  intro s t h
  have heq : (∑ i, (i.val : ℤ) * kuhnVertex v σ s i) =
      ∑ i, (i.val : ℤ) * kuhnVertex v σ t i := by rw [h]
  rw [weighted_sum_kuhnVertex, weighted_sum_kuhnVertex] at heq
  apply Fin.ext
  omega

/-- Two staircase vertices of the same chain are equal exactly when their indices agree. -/
@[simp] theorem kuhnVertex_inj {n : ℕ} {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {s t : Fin (n + 1)} : kuhnVertex v σ s = kuhnVertex v σ t ↔ s = t :=
  (kuhnVertex_injective v σ).eq_iff

/-- The `i`-th coordinate of a staircase vertex: the base coordinate, plus one for each step so far
that raises coordinate `i`, minus one for each step so far that lowers it. -/
theorem kuhnVertex_apply {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t i : Fin (n + 1)) :
    kuhnVertex v σ t i = v i + #{k | k.castSucc < t ∧ i = (σ k).castSucc} -
      #{k | k.castSucc < t ∧ i = (σ k).succ} := by
  simp [kuhnVertex, Finset.sum_apply, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.filter_filter, add_sub_assoc]

/-- The cells of the `N`-th staircase subdivision of the standard `n`-simplex: the pairs `(v, σ)`
of a base point and a permutation all of whose staircase vertices `kuhnVertex v σ t` lie in
`simplexGrid n N`. -/
def kuhnCells (n N : ℕ) : Finset ((Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :=
  (simplexGrid n N ×ˢ Finset.univ).filter fun c => ∀ t, kuhnVertex c.1 c.2 t ∈ simplexGrid n N

/-- A pair `(v, σ)` is a cell when all its staircase vertices lie in the grid. -/
@[simp] theorem mem_kuhnCells {n N : ℕ} {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ kuhnCells n N ↔ ∀ t, kuhnVertex c.1 c.2 t ∈ simplexGrid n N := by
  simp only [kuhnCells, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    and_iff_right_iff_imp]
  intro h
  simpa using h 0

/-- A pair `(v, σ)` whose base point has coordinate sum `N` is a cell exactly when all its
staircase vertices have nonnegative coordinates. -/
theorem mk_mem_kuhnCells_iff {n N : ℕ} {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)} :
    (v, σ) ∈ kuhnCells n N ↔ ∑ i, v i = (N : ℤ) ∧ ∀ t i, 0 ≤ kuhnVertex v σ t i := by
  simp only [mem_kuhnCells, mem_simplexGrid, sum_kuhnVertex]
  exact ⟨fun h => ⟨(h 0).2, fun t => (h t).1⟩, fun h t => ⟨h.2 t, h.1⟩⟩

end TopologicalCombinatorics

end TauCeti
