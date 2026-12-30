/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Enumeration
public import TauCeti.Combinatorics.TopologicalCombinatorics.Owners
public import TauCeti.Combinatorics.TopologicalCombinatorics.Sperner
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Examples: Sperner's lemma on the staircase subdivision

These examples illustrate the staircase (Kuhn) subdivision `kuhnCells n N` of the scaled simplex
`simplexGrid n N`, its owners, and Sperner's lemma `odd_card_fullyLabelledCells`.

* The labelling `leastPositiveLabel` gives a grid point the least index of a positive coordinate. It
  is a Sperner labelling for `N > 0`, and its only fully labelled cell is the corner cell at
  `(0, …, 0, N)`, whose step order is the reversal of `Fin n`
  (`fullyLabelledCells_leastPositiveLabel`). So the odd number in Sperner's lemma can be `1`, in
  every dimension and at every scale. In that cell the vertex owned by `p` carries the label
  `n - p` (`leastPositiveLabel_kuhnVertexByOwner_single_last_revPerm`): agents who all use this
  labelling choose different labels at the vertices they own, as in Sperner's lemma with owners.
* The corner cell is the only cell with that base point (`single_last_mem_kuhnCells_iff`).
* For `n = 1` the cells are the `N` unit segments, with the base points `(a, N - a)` for
  `0 ≤ a < N` (`kuhnCells_one`).
* There are `Nⁿ` cells (`card_kuhnCells`): `4` for `n = N = 2`, `9` for `n = 2`, `N = 3`, and `8`
  for `n = 3`, `N = 2`.
* For `n = 2` and `N = 2`: the grid has six points (`simplexGrid_two_two`); the cell with base
  `(0, 0, 2)` and step order the transposition of `0` and `1` has the vertices `(0, 0, 2)`,
  `(0, 1, 1)`, `(1, 0, 1)`, with owners `0, 1, 2`. Labelling `(0, 1, 1)` and `(0, 2, 0)` by `1` and
  every other point by `0` violates the Sperner condition only at `(0, 0, 2)`, and no cell is fully
  labelled: the hypothesis of Sperner's lemma cannot be dropped at a single point.

## References

* F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math. Monthly 106 (1999),
  930–942, §2.
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4 (1960), 518–524.
-/

public section

open Finset TauCeti.TopologicalCombinatorics

namespace TauCeti.Examples.TopologicalCombinatorics

variable {n N : ℕ}

/-! ### The labelling by the least positive coordinate -/

/-- The labelling of an integer vector by the least index of a positive coordinate. When none of
the first `n` coordinates is positive the label is the last index `n`, so on the grid
`simplexGrid n N` with `N > 0` this is always the least index of a positive coordinate. -/
def leastPositiveLabel (x : Fin (n + 1) → ℤ) : Fin (n + 1) :=
  Fin.find (fun i ↦ 0 < x i ∨ i = Fin.last n) ⟨Fin.last n, Or.inr rfl⟩

/-- The label of `x` is at most `j < n` exactly when some coordinate of `x` up to `j` is
positive. -/
theorem leastPositiveLabel_le_castSucc_iff {x : Fin (n + 1) → ℤ} {j : Fin n} :
    leastPositiveLabel x ≤ j.castSucc ↔ ∃ i ≤ j.castSucc, 0 < x i := by
  rw [leastPositiveLabel, Fin.find_le_iff]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ or_iff_left ?_
  rintro rfl
  exact (Fin.castSucc_lt_last j).not_ge hi

/-- For a vector with nonnegative coordinates, the label is at most `j < n` exactly when the
partial sum `x₀ + ⋯ + xⱼ` is positive. -/
theorem leastPositiveLabel_le_castSucc_iff_prefixSum {x : Fin (n + 1) → ℤ} (hx : ∀ i, 0 ≤ x i)
    {j : Fin n} : leastPositiveLabel x ≤ j.castSucc ↔ 0 < prefixSum (j.val + 1) x := by
  have h := prefixSum_val_add_one_eq_sum_Iic x j.castSucc
  rw [Fin.val_castSucc] at h
  rw [leastPositiveLabel_le_castSucc_iff, h, sum_pos_iff_of_nonneg fun i _ ↦ hx i]
  simp

/-- **The labelling by the least positive coordinate is a Sperner labelling** of the `N`-th
subdivision, for `N > 0`. (For `N = 0` there is no Sperner labelling at all.) -/
theorem isSpernerLabelling_leastPositiveLabel (hN : 0 < N) :
    IsSpernerLabelling n N leastPositiveLabel := by
  refine isSpernerLabelling_iff.2 fun x hx ↦ ?_
  obtain ⟨hx0, hsum⟩ := mem_simplexGrid.1 hx
  have hex : ∃ i, 0 < x i ∨ i = Fin.last n := ⟨Fin.last n, Or.inr rfl⟩
  rcases Fin.find_spec (p := fun i ↦ 0 < x i ∨ i = Fin.last n) hex with h | h
  · exact h.ne'
  · -- no coordinate before the last is positive, so the last one carries the total `N`
    rw [leastPositiveLabel, h]
    intro hl
    have hzero (i : Fin (n + 1)) : x i = 0 := by
      induction i using Fin.lastCases with
      | last => exact hl
      | cast j =>
        refine le_antisymm (not_lt.1 fun hj ↦
          Fin.find_min (p := fun i ↦ 0 < x i ∨ i = Fin.last n) hex ?_ (Or.inl hj)) (hx0 _)
        rw [h]
        exact Fin.castSucc_lt_last j
    simp only [hzero, sum_const_zero] at hsum
    omega

/-! ### The corner cell at `(0, …, 0, N)` -/

/-- For `N > 0`, the only cell with base point `(0, …, 0, N)` is the one whose steps are taken in
decreasing order, from the last step `e_(n-1) - e_n` down to `e_0 - e_1`. -/
theorem single_last_mem_kuhnCells_iff (hN : 0 < N) {σ : Equiv.Perm (Fin n)} :
    (Pi.single (Fin.last n) (N : ℤ), σ) ∈ kuhnCells n N ↔ σ = Fin.revPerm := by
  have hpre (j : Fin n) : prefixSum (j.val + 1) (Pi.single (Fin.last n) (N : ℤ)) = 0 := by
    rw [prefixSum_single, Fin.val_last, ite_eq_right_iff]
    omega
  simp only [mem_kuhnCells_iff_prefixSum, hpre, Finset.sum_pi_single', mem_univ, ite_true, le_refl,
    Nat.cast_pos, hN, and_self, true_and, monotone_const, implies_true, true_implies]
  constructor
  · intro h
    -- `σ⁻¹ ∘ rev` is strictly monotone, hence the identity
    have hmono : StrictMono (σ.symm ∘ Fin.rev) := fun i j hij ↦ h (Fin.rev_lt_rev.2 hij)
    refine Equiv.ext fun k ↦ ?_
    have := congrFun hmono.eq_id (Fin.rev (σ k))
    simp only [Function.comp_apply, Fin.rev_rev, id_eq, Equiv.symm_apply_apply] at this
    exact (Fin.rev_rev (σ k)).symm.trans (congrArg Fin.rev this).symm
  · rintro rfl i j hij
    simpa [Fin.revPerm_symm] using hij

/-- The partial sums of the vertex `t` of the corner cell: `x₀ + ⋯ + xⱼ` is `1` once the step
`e_j - e_(j+1)` has been taken, and `0` before. -/
theorem prefixSum_kuhnVertex_single_last_revPerm (t : Fin (n + 1)) (j : Fin n) :
    prefixSum (j.val + 1) (kuhnVertex (Pi.single (Fin.last n) (N : ℤ)) Fin.revPerm t) =
      if j.rev.castSucc < t then 1 else 0 := by
  rw [prefixSum_kuhnVertex, prefixSum_single, Fin.val_last, ite_eq_right_iff.2 (by omega), zero_add,
    Fin.revPerm_symm, Fin.revPerm_apply]

/-- The vertex `t` of the corner cell is `e_(n-t) + (N - 1) e_n`: the base point `(0, …, 0, N)` for
`t = 0`, and otherwise the base point with one unit moved from the last coordinate to the
coordinate `n - t`. -/
theorem kuhnVertex_single_last_revPerm (t : Fin (n + 1)) :
    kuhnVertex (Pi.single (Fin.last n) (N : ℤ)) Fin.revPerm t =
      Pi.single t.rev 1 + Pi.single (Fin.last n) ((N : ℤ) - 1) := by
  refine eq_of_sum_eq_of_forall_prefixSum_eq ?_ fun j ↦ ?_
  · simp only [sum_kuhnVertex, Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
    omega
  · rw [prefixSum_kuhnVertex_single_last_revPerm, prefixSum_add, prefixSum_single, prefixSum_single,
      Fin.val_last, ite_eq_right_iff.2 (by omega : n < j.val + 1 → (N : ℤ) - 1 = 0), add_zero]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_rev]
    split_ifs <;> omega

/-- The vertex `t` of the corner cell carries the label `n - t`. -/
theorem leastPositiveLabel_kuhnVertex_single_last_revPerm (t : Fin (n + 1)) :
    leastPositiveLabel (kuhnVertex (Pi.single (Fin.last n) (N : ℤ)) Fin.revPerm t) = t.rev := by
  refine eq_of_forall_ge_iff fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp [Fin.le_last]
  | cast j =>
    -- the coordinates before the last one are those of `e_(n-t)`
    have hne {i : Fin (n + 1)} (hi : i ≤ j.castSucc) : i ≠ Fin.last n :=
      (hi.trans_lt (Fin.castSucc_lt_last j)).ne
    rw [leastPositiveLabel_le_castSucc_iff, kuhnVertex_single_last_revPerm]
    constructor
    · rintro ⟨i, hi, hpos⟩
      obtain rfl : i = t.rev := by
        by_contra h
        simp [h, hne hi] at hpos
      exact hi
    · exact fun h ↦ ⟨t.rev, h, by simp [hne h]⟩

/-- A cell fully labelled by `leastPositiveLabel` has the base point `(0, …, 0, N)`: some vertex
carries the label `n`, so all its partial sums `x₀ + ⋯ + xⱼ`, `j < n`, vanish, and those of the
base point are no larger. -/
theorem fst_eq_single_last_of_mem_fullyLabelledCells_leastPositiveLabel
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)}
    (hc : c ∈ fullyLabelledCells n N leastPositiveLabel) :
    c.1 = Pi.single (Fin.last n) (N : ℤ) := by
  obtain ⟨v, σ⟩ := c
  dsimp only
  obtain ⟨hcell, hinj⟩ := mem_fullyLabelledCells.1 hc
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.1 hinj) (Fin.last n)
  have hnonneg := (mem_kuhnCells.1 hcell).1 t
  have hbase := (mem_kuhnCells_iff_prefixSum.1 hcell).2.1
  refine eq_of_sum_eq_of_forall_prefixSum_eq ?_ fun j ↦ ?_
  · rw [(mem_kuhnCells.1 hcell).2]
    simp
  · have hj := (leastPositiveLabel_le_castSucc_iff_prefixSum hnonneg (j := j)).not.1
      (by simp only [ht]; exact not_le.2 (Fin.castSucc_lt_last j))
    rw [prefixSum_kuhnVertex] at hj
    rw [prefixSum_single, Fin.val_last, ite_eq_right_iff.2 (by omega)]
    have := (hbase j).1
    split_ifs at hj <;> omega

/-- **The labelling by the least positive coordinate has exactly one fully labelled cell**, for
`N > 0`: the corner cell with base point `(0, …, 0, N)` and step order the reversal of `Fin n`. -/
theorem fullyLabelledCells_leastPositiveLabel (hN : 0 < N) :
    fullyLabelledCells n N leastPositiveLabel =
      {(Pi.single (Fin.last n) (N : ℤ), Fin.revPerm)} := by
  ext ⟨v, σ⟩
  rw [mem_singleton, Prod.mk.injEq]
  constructor
  · intro hc
    have hv := fst_eq_single_last_of_mem_fullyLabelledCells_leastPositiveLabel hc
    subst hv
    exact ⟨rfl, (single_last_mem_kuhnCells_iff hN).1 (mem_fullyLabelledCells.1 hc).1⟩
  · rintro ⟨rfl, rfl⟩
    refine mem_fullyLabelledCells.2 ⟨(single_last_mem_kuhnCells_iff hN).2 rfl, ?_⟩
    simpa only [leastPositiveLabel_kuhnVertex_single_last_revPerm] using Fin.rev_injective

/-- The number of fully labelled cells in Sperner's lemma can be `1`, at every dimension and every
positive scale. -/
theorem card_fullyLabelledCells_leastPositiveLabel (hN : 0 < N) :
    #(fullyLabelledCells n N leastPositiveLabel) = 1 := by
  rw [fullyLabelledCells_leastPositiveLabel hN, card_singleton]

/-- The base point `(0, …, 0, N)` of the corner cell has owner `0`. -/
@[simp] theorem kuhnOwner_single_last : kuhnOwner (Pi.single (Fin.last n) (N : ℤ)) = 0 := by
  apply (ZMod.finEquiv (n + 1)).injective
  rw [finEquiv_kuhnOwner, sum_eq_single (Fin.last n) (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

/-- **Owners in the fully labelled corner cell**: if every agent labels by the least positive
coordinate, then at the vertex of the corner cell owned by `p` the label is `n - p`, so the agents
choose `n + 1` different labels. -/
theorem leastPositiveLabel_kuhnVertexByOwner_single_last_revPerm (p : Fin (n + 1)) :
    leastPositiveLabel (kuhnVertexByOwner (Pi.single (Fin.last n) (N : ℤ)) Fin.revPerm p) =
      p.rev := by
  rw [kuhnVertexByOwner_eq, kuhnOwner_single_last, sub_zero,
    leastPositiveLabel_kuhnVertex_single_last_revPerm]

/-! ### Dimension one -/

/-- For `n = 1` the cells of the `N`-th subdivision are the `N` unit segments with base points
`(a, N - a)`, `0 ≤ a < N`. -/
theorem kuhnCells_one (N : ℕ) :
    kuhnCells 1 N = (range N).image fun a : ℕ ↦ (![(a : ℤ), N - a], 1) := by
  ext ⟨v, σ⟩
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  rw [mem_kuhnCells_iff_prefixSum, Fin.sum_univ_two]
  simp only [Fin.forall_fin_one, Fin.val_zero, zero_add, prefixSum_one, mem_image, mem_range,
    Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨hsum, ⟨h0, hN⟩, -⟩
    refine ⟨(v 0).toNat, by omega, ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨a, ha, rfl⟩
    exact ⟨by simp, ⟨by simp, by simpa using ha⟩, Subsingleton.monotone _,
      fun h ↦ absurd h (lt_irrefl 0)⟩

/-! ### The subdivision for `n = 2` and `N = 2` -/

/-- The grid of the second subdivision of the triangle has six points. -/
theorem simplexGrid_two_two :
    simplexGrid 2 2 = {![2, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 2, 0], ![0, 1, 1], ![0, 0, 2]} := by
  ext x
  simp only [mem_simplexGrid, Fin.sum_univ_succ, Fin.sum_univ_zero, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hs⟩
    have hx : x = ![x 0, x 1, x 2] := by
      ext i
      fin_cases i <;> rfl
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [hx]
    simp only [Matrix.vecCons_inj, and_true]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hs
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by simp⟩

example : #(simplexGrid 2 2) = 6 := by
  rw [simplexGrid_two_two]
  decide

example : #(kuhnCells 2 2) = 4 := by
  rw [card_kuhnCells]
  rfl

example : #(kuhnCells 2 3) = 9 := by
  rw [card_kuhnCells]
  rfl

example : #(kuhnCells 3 2) = 8 := by
  rw [card_kuhnCells]
  rfl

/-- The base point `(0, 0, 2)` is the corner `(0, …, 0, N)` for `n = N = 2`. -/
private theorem vec_zero_zero_two :
    (![0, 0, 2] : Fin 3 → ℤ) = Pi.single (Fin.last 2) ((2 : ℕ) : ℤ) := by
  decide

/-- For `n = 2` the reversal of `Fin 2` is the transposition of `0` and `1`. -/
private theorem swap_zero_one_eq_revPerm : Equiv.swap (0 : Fin 2) 1 = Fin.revPerm := by
  decide

-- The cell with base `(0, 0, 2)` and step order the transposition of `0` and `1` has the vertices
-- `(0, 0, 2)`, `(0, 1, 1)`, `(1, 0, 1)`.
example : (fun t ↦ kuhnVertex ![0, 0, 2] (Equiv.swap 0 1) t) =
    ![![0, 0, 2], ![0, 1, 1], ![1, 0, 1]] := by
  funext t
  rw [vec_zero_zero_two, swap_zero_one_eq_revPerm, kuhnVertex_single_last_revPerm]
  fin_cases t <;> decide

-- Their owners `2 x₀ + x₁` modulo `3` are `0, 1, 2`.
example (t : Fin 3) : kuhnOwner (kuhnVertex ![0, 0, 2] (Equiv.swap 0 1) t) = t := by
  rw [vec_zero_zero_two, swap_zero_one_eq_revPerm, kuhnOwner_kuhnVertex, kuhnOwner_single_last,
    zero_add]

-- Their labels by the least positive coordinate are `2, 1, 0`: it is the fully labelled cell.
example : (fun t ↦ leastPositiveLabel (kuhnVertex ![0, 0, 2] (Equiv.swap 0 1) t)) = ![2, 1, 0] := by
  funext t
  rw [vec_zero_zero_two, swap_zero_one_eq_revPerm,
    leastPositiveLabel_kuhnVertex_single_last_revPerm]
  fin_cases t <;> rfl

example : fullyLabelledCells 2 2 leastPositiveLabel = {(![0, 0, 2], Equiv.swap 0 1)} := by
  rw [vec_zero_zero_two, swap_zero_one_eq_revPerm, fullyLabelledCells_leastPositiveLabel two_pos]

/-- A labelling of the second subdivision of the triangle that violates the Sperner condition only
at the corner `(0, 0, 2)`: the points `(0, 1, 1)` and `(0, 2, 0)` get the label `1`, and every
other point the label `0`. -/
def cornerDefectLabel (x : Fin 3 → ℤ) : Fin 3 :=
  if x = ![0, 1, 1] ∨ x = ![0, 2, 0] then 1 else 0

/-- The labelling `cornerDefectLabel` satisfies the Sperner condition at every grid point except
`(0, 0, 2)`. -/
theorem apply_cornerDefectLabel_ne_zero_iff {x : Fin 3 → ℤ} (hx : x ∈ simplexGrid 2 2) :
    x (cornerDefectLabel x) ≠ 0 ↔ x ≠ ![0, 0, 2] := by
  rw [simplexGrid_two_two] at hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The Sperner condition cannot be dropped at a single point**: no cell is fully labelled by
`cornerDefectLabel`, which never uses the label `2`. -/
theorem fullyLabelledCells_cornerDefectLabel : fullyLabelledCells 2 2 cornerDefectLabel = ∅ := by
  refine eq_empty_of_forall_notMem fun c hc ↦ ?_
  obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.1 (mem_fullyLabelledCells.1 hc).2 2
  revert ht
  simp only [cornerDefectLabel]
  split_ifs <;> decide

end TauCeti.Examples.TopologicalCombinatorics
