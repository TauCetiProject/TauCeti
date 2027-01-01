/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Combinatorics.GraverBasis
public import TauCeti.Data.Matrix.Marginals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.GraverBasis.Unimodular
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.TotallyUnimodular
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The circuits and the Graver basis of two-way tables

A table with rows indexed by `ι` and columns indexed by `κ` is a vector indexed by the cells
`ι × κ`. The matrix `Matrix.tableMarginMatrix ι κ` sends a table to its row sums and its column
sums, so its fibres are the sets of nonnegative integer tables with given margins, and its moves are
the integer tables all of whose rows and columns sum to zero. It is the incidence matrix of the
complete bipartite graph on `ι` and `κ`, whose edges are the cells, hence it is totally unimodular.

A closed walk `i 0, j 0, i 1, j 1, …, i (k - 1), j (k - 1), i 0` in this graph gives the move
`TauCeti.tableCycle i j` that adds `1` at the cells `(i t, j t)` and subtracts `1` at the cells
`(i (t + 1), j t)`. If no row and no column is repeated and `2 ≤ k`, the walk is a cycle of the
graph. This file proves that the moves of these cycles are exactly the circuits of the margin
matrix, and exactly the elements of its Graver basis.

For a nonzero move `x`, go from a row to a column in which `x` is positive there, and from that
column to a row in which `x` is negative there. In a finite table this path closes up, and it gives
a cycle whose move is conformal to `x`. So every Graver element is the move of a cycle. Conversely,
a move supported on the cells of a cycle has opposite values at consecutive cells, so it is a
multiple of the move of the cycle.

## Main definitions

* `Matrix.tableMarginMatrix ι κ`: the matrix of row sums and column sums of `ι × κ` tables.
* `TauCeti.tableCycle i j`: the alternating move along the closed walk through the rows `i t` and
  the columns `j t`.

## Main statements

* `Matrix.tableMarginMatrix_eq_submatrix_incMatrix`: the margin matrix is the incidence matrix of
  the complete bipartite graph, with its columns restricted to the edges.
* `Matrix.isTotallyUnimodular_tableMarginMatrix`: the margin matrix is totally unimodular.
* `Matrix.exists_tableCycle_isConformal`: the move of some cycle is conformal to a given nonzero
  table with zero margins.
* `Matrix.mem_circuits_tableMarginMatrix_iff`, `Matrix.mem_graverBasis_tableMarginMatrix_iff`: the
  circuits, and the Graver elements, are the alternating moves along the cycles.
* `Matrix.mem_graverBasis_tableMarginMatrix_fin_two_iff`: for tables with two rows, they are the
  moves that change four cells in two columns.

## References

* A. Conca, *A universal tale of determinants and Gröbner bases*, arXiv:2403.07098, p. 6, which
  states that the circuits come from the cycles of the complete bipartite graph, without proof.
-/

public section

open Function TauCeti

namespace TauCeti

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {k : ℕ} {i : Fin k → ι} {j : Fin k → κ}

/-- The alternating move along the closed walk `i 0, j 0, i 1, j 1, …, i (k - 1), j (k - 1), i 0`
through rows `i t` and columns `j t` of a table: it adds `1` at every cell `(i t, j t)` and
subtracts `1` at every cell `(i (t + 1), j t)`, where `t + 1` is taken modulo `k`. -/
def tableCycle (i : Fin k → ι) (j : Fin k → κ) : ι × κ → ℤ :=
  ∑ t, (Pi.single (i t, j t) 1 - Pi.single (i (finRotate k t), j t) 1)

/-- The move `tableCycle i j` as a sum of signed unit vectors. -/
theorem tableCycle_def (i : Fin k → ι) (j : Fin k → κ) :
    tableCycle i j = ∑ t, (Pi.single (i t, j t) 1 - Pi.single (i (finRotate k t), j t) 1) :=
  (rfl)

/-- The entries of `tableCycle i j`. -/
theorem tableCycle_apply (i : Fin k → ι) (j : Fin k → κ) (p : ι × κ) :
    tableCycle i j p =
      ∑ t, ((if p = (i t, j t) then 1 else 0) - if p = (i (finRotate k t), j t) then 1 else 0) := by
  simp only [tableCycle_def, Finset.sum_apply, Pi.sub_apply, Pi.single_apply]

/-- A closed walk through one row and one column uses its only cell twice, so its move is zero; the
move of the empty walk is zero too. -/
theorem tableCycle_eq_zero_of_le_one (hk : k ≤ 1) (i : Fin k → ι) (j : Fin k → κ) :
    tableCycle i j = 0 := by
  have := Fin.subsingleton_iff_le_one.2 hk
  exact Finset.sum_eq_zero fun t _ => by rw [Subsingleton.elim (finRotate k t) t, sub_self]

/-- The move of the closed walk through the rows `a`, `a'` and the columns `b`, `b'`. -/
theorem tableCycle_cons_cons (a a' : ι) (b b' : κ) :
    tableCycle ![a, a'] ![b, b'] =
      Pi.single (a, b) 1 + Pi.single (a', b') 1 - (Pi.single (a', b) 1 + Pi.single (a, b') 1) := by
  simp [tableCycle_def, Fin.sum_univ_two]

/-- The move of a closed walk does not depend on its starting row. -/
@[simp]
theorem tableCycle_comp_finRotate (i : Fin k → ι) (j : Fin k → κ) :
    tableCycle (i ∘ finRotate k) (j ∘ finRotate k) = tableCycle i j := by
  simp only [tableCycle_def, comp_apply]
  exact Equiv.sum_comp (finRotate k) fun t =>
    (Pi.single (i t, j t) 1 - Pi.single (i (finRotate k t), j t) 1 : ι × κ → ℤ)

/-- The move of a cycle is `1` at the cells `(i t, j t)`. -/
theorem tableCycle_apply_self (hk : 2 ≤ k) (hi : Injective i) (hj : Injective j) (t : Fin k) :
    tableCycle i j (i t, j t) = 1 := by
  have h (s : Fin k) : ¬(t = finRotate k s ∧ t = s) := by
    rintro ⟨h, rfl⟩
    have := t.neZero
    exact add_one_ne_self hk t (by rw [← finRotate_apply, ← h])
  simp [-finRotate_apply, tableCycle_apply, hi.eq_iff, hj.eq_iff, h]

/-- The move of a cycle is `-1` at the cells `(i (t + 1), j t)`. -/
theorem tableCycle_apply_finRotate (hk : 2 ≤ k) (hi : Injective i) (hj : Injective j)
    (t : Fin k) : tableCycle i j (i (finRotate k t), j t) = -1 := by
  have h (s : Fin k) : ¬(finRotate k t = s ∧ t = s) := by
    rintro ⟨h, rfl⟩
    have := t.neZero
    exact add_one_ne_self hk t (by rw [← finRotate_apply, h])
  simp [-finRotate_apply, tableCycle_apply, hi.eq_iff, hj.eq_iff, h]

/-- The move of a closed walk vanishes outside the cells of the walk. -/
theorem tableCycle_apply_eq_zero {p : ι × κ} (h₁ : ∀ t, p ≠ (i t, j t))
    (h₂ : ∀ t, p ≠ (i (finRotate k t), j t)) : tableCycle i j p = 0 := by
  simp [-finRotate_apply, tableCycle_apply, h₁, h₂]

/-- The support of the move of a cycle is its set of cells. -/
theorem tableCycle_apply_ne_zero_iff (hk : 2 ≤ k) (hi : Injective i) (hj : Injective j)
    {p : ι × κ} :
    tableCycle i j p ≠ 0 ↔ ∃ t, p = (i t, j t) ∨ p = (i (finRotate k t), j t) := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! h'
    exact h (tableCycle_apply_eq_zero (fun t => (h' t).1) fun t => (h' t).2)
  · rintro ⟨t, rfl | rfl⟩
    · simp [tableCycle_apply_self hk hi hj]
    · rw [tableCycle_apply_finRotate hk hi hj]
      simp

/-- If `f : S → T` and `g : T → S` satisfy `g (f s) ≠ s` for all `s` in the finite nonempty type
`S`, then some points `s 0, …, s (k - 1)`, `2 ≤ k`, are permuted cyclically by `g ∘ f`, and neither
they nor their images under `f` repeat. -/
private theorem exists_injective_finRotate_eq {S T : Type*} [Finite S] [Nonempty S] (f : S → T)
    (g : T → S) (hfg : ∀ s, g (f s) ≠ s) : ∃ (k : ℕ) (s : Fin k → S), 2 ≤ k ∧ Injective s ∧
      Injective (f ∘ s) ∧ ∀ t, s (finRotate k t) = g (f (s t)) := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ periodicPts (g ∘ f) :=
    ⟨_, iterate_mem_periodicPts_of_card_le le_rfl (Classical.arbitrary S)⟩
  have hinj : Injective fun t : Fin (minimalPeriod (g ∘ f) y) => (g ∘ f)^[t] y := fun s t h =>
    Fin.ext (iterate_injOn_Iio_minimalPeriod s.isLt t.isLt h)
  have hrot (t : Fin (minimalPeriod (g ∘ f) y)) :
      (g ∘ f)^[finRotate _ t] y = g (f ((g ∘ f)^[t] y)) := by
    rw [← pow_one (finRotate _), Fin.coe_finRotate_pow, iterate_mod_minimalPeriod_eq,
      iterate_succ_apply', comp_apply]
  refine ⟨_, _, ?_, hinj, fun s t h => (finRotate _).injective (hinj ?_), hrot⟩
  · have h0 := minimalPeriod_pos_of_mem_periodicPts hy
    have h1 : minimalPeriod (g ∘ f) y ≠ 1 := fun h =>
      hfg y (minimalPeriod_eq_one_iff_isFixedPt.1 h)
    omega
  · simpa only [hrot, comp_apply] using congrArg g h

end TauCeti

namespace Matrix

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

variable (ι κ) in
/-- The matrix of the margins of `ι × κ` tables: its rows are indexed by the rows and the columns of
the table, its columns by the cells, and it sends a table to its row sums and its column sums. -/
def tableMarginMatrix : Matrix (ι ⊕ κ) (ι × κ) ℤ :=
  fromRows (of fun a p => if p.1 = a then 1 else 0) (of fun b p => if p.2 = b then 1 else 0)

/-- The row of the margin matrix for the row `a` of the table. -/
@[simp]
theorem tableMarginMatrix_inl (a : ι) (p : ι × κ) :
    tableMarginMatrix ι κ (.inl a) p = if p.1 = a then 1 else 0 :=
  (rfl)

/-- The row of the margin matrix for the column `b` of the table. -/
@[simp]
theorem tableMarginMatrix_inr (b : κ) (p : ι × κ) :
    tableMarginMatrix ι κ (.inr b) p = if p.2 = b then 1 else 0 :=
  (rfl)

/-- The margin matrix is the incidence matrix of the complete bipartite graph on `ι` and `κ`, with
its columns restricted to the edges: the cell `(a, b)` is the edge between `a` and `b`. -/
theorem tableMarginMatrix_eq_submatrix_incMatrix
    [DecidableRel (completeBipartiteGraph ι κ).Adj] :
    tableMarginMatrix ι κ =
      ((completeBipartiteGraph ι κ).incMatrix ℤ).submatrix id fun p => s(.inl p.1, .inr p.2) := by
  ext (a | b) p <;> simp [SimpleGraph.incMatrix_apply', SimpleGraph.mk'_mem_incidenceSet_iff,
    eq_comm]

/-- The margin matrix of two-way tables is totally unimodular. -/
theorem isTotallyUnimodular_tableMarginMatrix : (tableMarginMatrix ι κ).IsTotallyUnimodular := by
  classical
  rw [tableMarginMatrix_eq_submatrix_incMatrix]
  exact (SimpleGraph.IsBipartite.completeBipartiteGraph ι κ).isTotallyUnimodular_incMatrix.submatrix
    _ _

section Fintype

variable [Fintype ι] [Fintype κ] {x c : ι × κ → ℤ}

/-- The margin matrix sends a table to its row sums. -/
@[simp]
theorem tableMarginMatrix_mulVec_inl (x : ι × κ → ℤ) (a : ι) :
    (tableMarginMatrix ι κ *ᵥ x) (.inl a) = ∑ b, x (a, b) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type_right]

/-- The margin matrix sends a table to its column sums. -/
@[simp]
theorem tableMarginMatrix_mulVec_inr (x : ι × κ → ℤ) (b : κ) :
    (tableMarginMatrix ι κ *ᵥ x) (.inr b) = ∑ a, x (a, b) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type]

/-- The margin matrix sends a table to `(r, s)` exactly when the table has row sums `r` and column
sums `s`. -/
theorem tableMarginMatrix_mulVec_eq_sumElim_iff {r : ι → ℤ} {s : κ → ℤ} :
    tableMarginMatrix ι κ *ᵥ x = Sum.elim r s ↔ (of (curry x)).HasMarginals r s := by
  simp [funext_iff, curry]

/-- A table is a move of the margin matrix exactly when its rows and columns sum to zero. -/
theorem tableMarginMatrix_mulVec_eq_zero_iff :
    tableMarginMatrix ι κ *ᵥ x = 0 ↔ (∀ a, ∑ b, x (a, b) = 0) ∧ ∀ b, ∑ a, x (a, b) = 0 := by
  simp [funext_iff]

/-- The alternating move along a closed walk has zero margins. -/
@[simp]
theorem tableMarginMatrix_mulVec_tableCycle {k : ℕ} (i : Fin k → ι) (j : Fin k → κ) :
    tableMarginMatrix ι κ *ᵥ tableCycle i j = 0 := by
  simp only [tableCycle_def, mulVec_sum, mulVec_sub, mulVec_single_one]
  ext (a | b)
  · simpa [sub_eq_zero] using
      (Equiv.sum_comp (finRotate k) fun t => if i t = a then (1 : ℤ) else 0).symm
  · simp

/-- **Cycles in a table with zero margins.** A nonzero integer table `x` whose rows and columns sum
to zero has a cycle along which its entries are alternately positive and negative; that is, the
alternating move along this cycle is conformal to `x`. -/
theorem exists_tableCycle_isConformal (hx : tableMarginMatrix ι κ *ᵥ x = 0) (h0 : x ≠ 0) :
    ∃ (k : ℕ) (i : Fin k → ι) (j : Fin k → κ), 2 ≤ k ∧ Injective i ∧ Injective j ∧
      IsConformal (tableCycle i j) x := by
  obtain ⟨hrow, hcol⟩ := tableMarginMatrix_mulVec_eq_zero_iff.1 hx
  have hpos {a : ι} {b : κ} (h : x (a, b) ≠ 0) : ∃ b', 0 < x (a, b') := by
    simpa using Finset.exists_pos_of_sum_zero_of_exists_nonzero _ (hrow a) ⟨b, by simp, h⟩
  have hneg {a : ι} {b : κ} (h : x (a, b) ≠ 0) : ∃ a', x (a', b) < 0 := by
    obtain ⟨a', -, h'⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun a => -x (a, b))
      (by rw [Finset.sum_neg_distrib, hcol b, neg_zero]) ⟨a, Finset.mem_univ a, neg_ne_zero.2 h⟩
    exact ⟨a', neg_pos.1 h'⟩
  -- `S` is the set of rows with a positive entry, `f` chooses a column of a positive entry, and
  -- `g` chooses a row of a negative entry.
  let S := {a // ∃ b, 0 < x (a, b)}
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  have : Nonempty S := ⟨⟨p.1, hpos hp⟩⟩
  choose f hf using fun s : S => s.property
  have hg (b : κ) : ∃ s : S, (∃ a, 0 < x (a, b)) → x (s, b) < 0 := by
    by_cases h : ∃ a, 0 < x (a, b)
    · obtain ⟨a', ha'⟩ := hneg h.choose_spec.ne'
      exact ⟨⟨a', hpos ha'.ne⟩, fun _ => ha'⟩
    · exact ⟨Classical.arbitrary S, fun h' => (h h').elim⟩
  choose g hg using hg
  have hgf (s : S) : x (g (f s), f s) < 0 := hg _ ⟨s, hf s⟩
  obtain ⟨k, s, hk, hs, hj, hrot⟩ := exists_injective_finRotate_eq f g fun s h =>
    (hf s).not_gt (by simpa only [h] using hgf s)
  have hi : Injective (Subtype.val ∘ s) := Subtype.val_injective.comp hs
  refine ⟨k, _, _, hk, hi, hj, isConformal_iff.2 fun q => ?_⟩
  by_cases hq : tableCycle (Subtype.val ∘ s) (f ∘ s) q = 0
  · simp [hq]
  obtain ⟨t, rfl | rfl⟩ := (tableCycle_apply_ne_zero_iff hk hi hj).1 hq
  · have := hf (s t)
    rw [tableCycle_apply_self hk hi hj]
    exact ⟨by simpa using this.le, by simpa using Int.one_le_abs this.ne'⟩
  · have := hrot t ▸ hgf (s t)
    rw [tableCycle_apply_finRotate hk hi hj]
    exact ⟨by simpa using this.le, by simpa using Int.one_le_abs this.ne⟩

/-- A table with zero margins that is supported on the cells of a cycle is a multiple of the
alternating move along this cycle. -/
theorem exists_eq_smul_tableCycle {k : ℕ} {i : Fin k → ι} {j : Fin k → κ} (hi : Injective i)
    (hj : Injective j) (hx : tableMarginMatrix ι κ *ᵥ x = 0)
    (hsupp : support x ⊆ support (tableCycle i j)) : ∃ d : ℤ, x = d • tableCycle i j := by
  obtain hk | hk : k ≤ 1 ∨ 2 ≤ k := by omega
  · rw [tableCycle_eq_zero_of_le_one hk, support_zero, Set.subset_empty_iff,
      support_eq_empty_iff] at hsupp
    exact ⟨0, by rw [hsupp, zero_smul]⟩
  obtain ⟨hrow, hcol⟩ := tableMarginMatrix_mulVec_eq_zero_iff.1 hx
  have h0 {a : ι} {b : κ} (h₁ : ∀ t, a = i t → b ≠ j t)
      (h₂ : ∀ t, a = i (finRotate k t) → b ≠ j t) : x (a, b) = 0 :=
    notMem_support.1 fun hp => mem_support.1 (hsupp hp) (tableCycle_apply_eq_zero
      (by simpa [Prod.ext_iff] using h₁) (by simpa [Prod.ext_iff] using h₂))
  have hne (t : Fin k) : finRotate k t ≠ t := by
    have := t.neZero
    rw [finRotate_apply]
    exact add_one_ne_self hk t
  -- The two cells of the cycle in the column `j t`, and in the row `i (t + 1)`.
  have hc (t : Fin k) : x (i t, j t) + x (i (finRotate k t), j t) = 0 := by
    rw [← hcol (j t), Fintype.sum_eq_add _ _ (hi.ne (hne t).symm)]
    rintro a ⟨ha₁, ha₂⟩
    exact h0 (fun s ha hb => ha₁ (by rw [ha, hj hb])) fun s ha hb => ha₂ (by rw [ha, hj hb])
  have hr (t : Fin k) :
      x (i (finRotate k t), j (finRotate k t)) + x (i (finRotate k t), j t) = 0 := by
    rw [← hrow (i (finRotate k t)), Fintype.sum_eq_add _ _ (hj.ne (hne t))]
    rintro b ⟨hb₁, hb₂⟩
    exact h0 (fun s ha hb => hb₁ (by rw [hb, hi ha])) fun s ha hb =>
      hb₂ (by rw [hb, (finRotate k).injective (hi ha)])
  have hconst :=
    Fin.apply_eq_apply_of_forall_apply_finRotate_eq (x := fun t => x (i t, j t)) fun t => by
      linarith [hc t, hr t]
  refine ⟨x (i ⟨0, by omega⟩, j ⟨0, by omega⟩), funext fun p => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hp : tableCycle i j p = 0
  · rw [hp, mul_zero]
    exact notMem_support.1 fun h => hsupp h hp
  obtain ⟨t, rfl | rfl⟩ := (tableCycle_apply_ne_zero_iff hk hi hj).1 hp
  · rw [tableCycle_apply_self hk hi hj, mul_one]
    exact hconst _ _
  · rw [tableCycle_apply_finRotate hk hi hj]
    linarith [hc t, hconst t ⟨0, by omega⟩]

/-- The alternating move along a cycle is a circuit of the margin matrix. -/
theorem tableCycle_mem_circuits {k : ℕ} {i : Fin k → ι} {j : Fin k → κ} (hk : 2 ≤ k)
    (hi : Injective i) (hj : Injective j) :
    tableCycle i j ∈ (tableMarginMatrix ι κ).circuits := by
  have h1 := tableCycle_apply_self hk hi hj ⟨0, by omega⟩
  refine mem_circuits.2 ⟨fun h => by simp [h] at h1, by simp, fun h h0 hA hsupp => ?_,
    fun d hd => isUnit_of_dvd_one (h1 ▸ hd _)⟩
  obtain ⟨d, rfl⟩ := exists_eq_smul_tableCycle hi hj hA hsupp
  exact support_const_smul_of_ne_zero d _ (left_ne_zero_of_smul h0)

/-- **The Graver basis of two-way tables** consists of the alternating moves along the cycles of the
complete bipartite graph on the rows and the columns. -/
theorem mem_graverBasis_tableMarginMatrix_iff :
    c ∈ (tableMarginMatrix ι κ).graverBasis ↔
      ∃ (k : ℕ) (i : Fin k → ι) (j : Fin k → κ), 2 ≤ k ∧ Injective i ∧ Injective j ∧
        c = tableCycle i j := by
  refine ⟨fun hc => ?_, ?_⟩
  · obtain ⟨k, i, j, hk, hi, hj, hconf⟩ := exists_tableCycle_isConformal
      (mulVec_eq_zero_of_mem_graverBasis hc) (ne_zero_of_mem_graverBasis hc)
    exact ⟨k, i, j, hk, hi, hj, (eq_of_isConformal_of_mem_graverBasis hc
      (ne_zero_of_mem_circuits (tableCycle_mem_circuits hk hi hj)) (by simp) hconf).symm⟩
  · rintro ⟨k, i, j, hk, hi, hj, rfl⟩
    exact circuits_subset_graverBasis _ (tableCycle_mem_circuits hk hi hj)

/-- **The circuits of two-way tables** are the alternating moves along the cycles of the complete
bipartite graph on the rows and the columns. -/
theorem mem_circuits_tableMarginMatrix_iff :
    c ∈ (tableMarginMatrix ι κ).circuits ↔
      ∃ (k : ℕ) (i : Fin k → ι) (j : Fin k → κ), 2 ≤ k ∧ Injective i ∧ Injective j ∧
        c = tableCycle i j := by
  rw [← isTotallyUnimodular_tableMarginMatrix.graverBasis_eq_circuits,
    mem_graverBasis_tableMarginMatrix_iff]

/-- **The Graver basis of tables with two rows** consists of the basic moves, which add `1` at the
cells `(0, b)` and `(1, b')` and subtract `1` at the cells `(1, b)` and `(0, b')`, for columns
`b ≠ b'`. -/
theorem mem_graverBasis_tableMarginMatrix_fin_two_iff {c : Fin 2 × κ → ℤ} :
    c ∈ (tableMarginMatrix (Fin 2) κ).graverBasis ↔
      ∃ b b', b ≠ b' ∧ c = tableCycle ![0, 1] ![b, b'] := by
  rw [mem_graverBasis_tableMarginMatrix_iff]
  refine ⟨?_, fun ⟨b, b', hb, hc⟩ =>
    ⟨2, _, _, le_rfl, by decide, by simpa [Injective, Fin.forall_fin_two, eq_comm] using hb, hc⟩⟩
  rintro ⟨k, i, j, hk, hi, hj, rfl⟩
  obtain rfl : k = 2 := (by simpa using Fintype.card_le_of_injective i hi : k ≤ 2).antisymm hk
  have hj01 : j 0 ≠ j 1 := hj.ne (by decide)
  have hi01 : i 0 ≠ i 1 := hi.ne (by decide)
  -- Up to a rotation of the cycle, its first row is the row `0`.
  obtain hi0 | hi0 : i 0 = 0 ∨ i 0 = 1 := by omega
  · refine ⟨j 0, j 1, hj01, congrArg₂ _ ?_ ?_⟩ <;> ext t : 1 <;> fin_cases t <;> simp <;> omega
  · refine ⟨j 1, j 0, hj01.symm, (tableCycle_comp_finRotate i j).symm.trans
      (congrArg₂ _ ?_ ?_)⟩ <;> ext t : 1 <;> fin_cases t <;> simp <;> omega

end Fintype

end Matrix
