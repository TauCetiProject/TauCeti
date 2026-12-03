/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simplex grids and staircase vertices

`simplexGrid` enumerates the integer barycentric coordinates of the scaled simplex, using
`Fintype.piFinset` for the coordinate box. `kuhnVertex` adds successive differences of the
unit vectors `Pi.single i 1` in the order specified by a permutation. `sum_kuhnVertex` shows
that this operation preserves the coordinate sum.

For `N > 0`, `simplexGrid` is the vertex set of the Kuhn triangulation of the scaled
simplex. The staircase chains that stay in `simplexGrid` span its maximal simplices.
This triangulation provides the cells for Sperner labellings; see H. W. Kuhn,
*Some combinatorial lemmas in topology* (1960).
-/

public section

open scoped BigOperators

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

end TauCeti.TopologicalCombinatorics
