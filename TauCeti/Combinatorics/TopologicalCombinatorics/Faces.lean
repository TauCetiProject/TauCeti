/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.TopologicalCombinatorics.Enumeration
import TauCeti.Logic.Equiv.Basic

/-!
# Faces of the staircase subdivision

The face of a cell of `kuhnCells n N` opposite one of its vertices is also a face of a
neighbouring cell, `kuhnFlip`, obtained by swapping the two steps (`kuhnStep`) around the missing
vertex, or, when it is the first or the last vertex, by rotating the steps and moving the base
point by one step. Flipping is an involution without fixed points (`kuhnFlip_kuhnFlip`,
`kuhnFlip_ne`), the two cells share the face (`image_erase_kuhnFlip`), and when the neighbouring
cell leaves the grid the face lies on a facet `xᵢ = 0` of the simplex
(`exists_eq_zero_of_kuhnFlip_notMem`).

The cells meet along their faces in pairs:
`card_filter_erase_kuhnVertex_subset_kuhnCellVertices` says that the face of a cell opposite one of
its vertices lies in exactly two cells of the subdivision, or in exactly one when all its vertices
lie on a common facet `xᵢ = 0` of the simplex.

## Implementation notes

To count the cells containing a face, note that the index-weighted coordinate sum
`∑ i, i * x i` drops by one from each vertex of a cell to the next. So in any cell containing the
face, the vertices of the face sit at the same positions, or, when the face omits the first or the
last vertex, all one position earlier or later. In the first case the cell is the original one, or
it differs by swapping the two steps around the missing vertex; in the second it is the rotated
cell. If a cell and its neighbour share a face on a facet `xᵢ = 0`, their two vertices off the face
have opposite `i`-th coordinates, so the neighbouring cell leaves the grid exactly when the face
lies on a facet.

## Main results

* `TauCeti.TopologicalCombinatorics.kuhnFlip`: the neighbouring cell across a face.
* `TauCeti.TopologicalCombinatorics.card_filter_erase_kuhnVertex_subset_kuhnCellVertices`: a face
  of a cell lies in two cells, or in one when it lies on a facet of the simplex.

## References

* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4 (1960), 518–524.
* F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math. Monthly 106 (1999),
  930–942, §2.
-/

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ}

/-! ### The neighbouring cell across a face -/

/-- The step `e_j - e_(j+1)` of a staircase. -/
def kuhnStep (j : Fin n) : Fin (n + 1) → ℤ := Pi.single j.castSucc 1 - Pi.single j.succ 1

/-- The coordinates of a step: `1` at `j`, `-1` at `j + 1`, and `0` elsewhere. -/
theorem kuhnStep_apply (j : Fin n) (i : Fin (n + 1)) :
    kuhnStep j i = (if i = j.castSucc then 1 else 0) - (if i = j.succ then 1 else 0) := by
  simp [kuhnStep, Pi.single_apply]

/-- Each vertex of a staircase is the previous one plus the step `σ t`. -/
theorem kuhnVertex_succ' (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) (t : Fin n) :
    kuhnVertex v σ t.succ = kuhnVertex v σ t.castSucc + kuhnStep (σ t) := by
  rw [kuhnVertex_succ, kuhnStep]

/-- The staircase vertices are the only sequence starting at `v` and taking the steps `σ`. -/
private lemma eq_kuhnVertex {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {f : Fin (n + 1) → Fin (n + 1) → ℤ} (h0 : f 0 = v)
    (hs : ∀ k, f k.succ = f k.castSucc + kuhnStep (σ k)) : f = kuhnVertex v σ := by
  funext t
  induction t using Fin.induction with
  | zero => simp [h0]
  | succ k ih => rw [hs, ih, kuhnVertex_succ']

/-- Along the cell, coordinate `i` can only decrease at a step `σ k` with `(σ k).succ = i`. -/
theorem kuhnVertex_apply_le {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {s t i : Fin (n + 1)} (hst : s ≤ t)
    (h : ∀ k : Fin n, s ≤ k.castSucc → k.castSucc < t → i ≠ (σ k).succ) :
    kuhnVertex v σ s i ≤ kuhnVertex v σ t i := by
  rw [kuhnVertex_apply, kuhnVertex_apply]
  have h1 : #{k | k.castSucc < s ∧ i = (σ k).castSucc} ≤
      #{k | k.castSucc < t ∧ i = (σ k).castSucc} :=
    card_le_card fun k => by simp only [mem_filter, mem_univ, true_and]; grind
  have h2 : #{k | k.castSucc < t ∧ i = (σ k).succ} ≤ #{k | k.castSucc < s ∧ i = (σ k).succ} :=
    card_le_card fun k => by
      simp only [mem_filter, mem_univ, true_and]
      intro ⟨hk, hi⟩
      exact ⟨not_le.1 fun hsk => h k hsk hk hi, hi⟩
  omega

/-- Along the cell, coordinate `i` can only increase at a step `σ k` with `(σ k).castSucc = i`. -/
private lemma kuhnVertex_apply_le' {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {s t i : Fin (n + 1)} (hst : s ≤ t)
    (h : ∀ k : Fin n, s ≤ k.castSucc → k.castSucc < t → i ≠ (σ k).castSucc) :
    kuhnVertex v σ t i ≤ kuhnVertex v σ s i := by
  rw [kuhnVertex_apply, kuhnVertex_apply]
  have h1 : #{k | k.castSucc < t ∧ i = (σ k).castSucc} ≤
      #{k | k.castSucc < s ∧ i = (σ k).castSucc} :=
    card_le_card fun k => by
      simp only [mem_filter, mem_univ, true_and]
      intro ⟨hk, hi⟩
      exact ⟨not_le.1 fun hsk => h k hsk hk hi, hi⟩
  have h2 : #{k | k.castSucc < s ∧ i = (σ k).succ} ≤ #{k | k.castSucc < t ∧ i = (σ k).succ} :=
    card_le_card fun k => by simp only [mem_filter, mem_univ, true_and]; grind
  omega

/-- The cell on the other side of the face of the cell `c` opposite its vertex `t`, together with
the position of its vertex opposite that face. -/
def kuhnFlip (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t : Fin (n + 2)) :
    ((Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) × Fin (n + 2) :=
  if h0 : t = 0 then ((c.1 + kuhnStep (c.2 0), c.2 * finRotate (n + 1)), Fin.last _)
  else if hl : t = Fin.last _ then
    ((c.1 - kuhnStep (c.2 (Fin.last _)), c.2 * (finRotate (n + 1))⁻¹), 0)
  else ((c.1, c.2 * Equiv.swap (t.pred h0) (t.castPred hl)), t)

/-- Flipping across the face opposite the last vertex starts one step earlier and takes the last
step first. -/
theorem kuhnFlip_last (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) :
    kuhnFlip c (Fin.last _) =
      ((c.1 - kuhnStep (c.2 (Fin.last _)), c.2 * (finRotate (n + 1))⁻¹), 0) := by
  simp [kuhnFlip, Fin.last_pos.ne']

/-- Starting one step later and taking the first step last shifts the vertices by one. -/
private lemma kuhnVertex_rotate_castSucc (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    (s : Fin (n + 1)) :
    kuhnVertex (v + kuhnStep (σ 0)) (σ * finRotate (n + 1)) s.castSucc = kuhnVertex v σ s.succ := by
  induction s using Fin.induction with
  | zero => simp only [kuhnVertex_succ', Fin.castSucc_zero, kuhnVertex_zero]
  | succ k ih =>
    rw [← Fin.succ_castSucc, kuhnVertex_succ', ih, Equiv.Perm.mul_apply,
      show finRotate (n + 1) k.castSucc = k.succ by simp,
      kuhnVertex_succ' v σ k.succ, Fin.succ_castSucc]

private lemma kuhnVertex_rotate_last (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1))) :
    kuhnVertex (v + kuhnStep (σ 0)) (σ * finRotate (n + 1)) (Fin.last _) =
      kuhnVertex v σ (Fin.last _) + kuhnStep (σ 0) := by
  rw [← Fin.succ_last, kuhnVertex_succ', kuhnVertex_rotate_castSucc, Equiv.Perm.mul_apply,
    finRotate_last]

/-- Starting one step earlier and taking the last step first shifts the vertices by one. -/
private lemma kuhnVertex_rotate_inv_succ (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    (s : Fin (n + 1)) :
    kuhnVertex (v - kuhnStep (σ (Fin.last _))) (σ * (finRotate (n + 1))⁻¹) s.succ =
      kuhnVertex v σ s.castSucc := by
  have := kuhnVertex_rotate_castSucc (v - kuhnStep (σ (Fin.last _))) (σ * (finRotate (n + 1))⁻¹) s
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 finRotate_last.symm, sub_add_cancel,
    inv_mul_cancel_right] at this
  exact this.symm

/-- Swapping the two steps around the vertex `t` changes the vertex `t` only. -/
private lemma kuhnVertex_mul_swap (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    {t : Fin (n + 2)} (h0 : t ≠ 0) (hl : t ≠ Fin.last _) (s : Fin (n + 2)) :
    kuhnVertex v (σ * Equiv.swap (t.pred h0) (t.castPred hl)) s =
      if s = t then kuhnVertex v σ (t.pred h0).castSucc + kuhnStep (σ (t.castPred hl))
      else kuhnVertex v σ s := by
  set p := t.pred h0
  set q := t.castPred hl
  have hp : p.succ = t := Fin.succ_pred t h0
  have hq : q.castSucc = t := Fin.castSucc_castPred t hl
  have hpt : p.castSucc ≠ t := (Fin.castSucc_pred_lt h0).ne
  have hqt : q.succ ≠ t := (Fin.lt_succ_castPred hl).ne'
  refine (congrFun (eq_kuhnVertex (f := fun s => if s = t then
    kuhnVertex v σ p.castSucc + kuhnStep (σ q) else kuhnVertex v σ s) ?_ ?_) s).symm
  · simp [Ne.symm h0]
  · intro k
    simp only [Equiv.Perm.mul_apply]
    rcases eq_or_ne k p with rfl | hkp
    · simp [hp, hpt]
    rcases eq_or_ne k q with rfl | hkq
    · simp only [hqt, hq, ↓reduceIte, Equiv.swap_apply_right]
      rw [kuhnVertex_succ', hq, ← hp, kuhnVertex_succ']
      exact add_right_comm _ _ _
    · have h1 : k.succ ≠ t := fun h => hkp (Fin.succ_injective _ (h.trans hp.symm))
      have h2 : k.castSucc ≠ t := fun h => hkq (Fin.castSucc_injective _ (h.trans hq.symm))
      simp only [h1, h2, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hkp hkq, kuhnVertex_succ']

/-- Flipping twice returns the original pair. -/
theorem kuhnFlip_kuhnFlip (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    kuhnFlip (kuhnFlip c t).1 (kuhnFlip c t).2 = (c, t) := by
  obtain ⟨v, σ⟩ := c
  have hl0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  rcases eq_or_ne t 0 with rfl | h0
  · simp only [kuhnFlip, hl0, ↓reduceDIte, Equiv.Perm.mul_apply, finRotate_last,
      add_sub_cancel_right, mul_inv_cancel_right]
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · simp only [kuhnFlip, hl0, ↓reduceDIte, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq.2 finRotate_last.symm, sub_add_cancel, inv_mul_cancel_right]
  · simp [kuhnFlip, h0, hl, mul_assoc]

/-- Flipping has no fixed points. -/
theorem kuhnFlip_ne (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t : Fin (n + 2)) :
    kuhnFlip c t ≠ (c, t) := by
  obtain ⟨v, σ⟩ := c
  have hl0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  rcases eq_or_ne t 0 with rfl | h0
  · simp [kuhnFlip, hl0]
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · simp [kuhnFlip, hl0.symm]
  · simp only [kuhnFlip, h0, hl, dite_false, ne_eq, Prod.mk.injEq, true_and, and_true]
    intro h
    have hpq : t.pred h0 ≠ t.castPred hl := fun h' => by
      have := congrArg Fin.val h'
      simp only [Fin.val_pred, Fin.coe_castPred] at this
      have : (t : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 h0
      omega
    have := congrArg (· (t.pred h0)) h
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, EmbeddingLike.apply_eq_iff_eq] at this
    exact hpq this.symm

/-- Every vertex of the flipped cell other than the new one is a vertex of the face. -/
private lemma exists_kuhnVertex_kuhnFlip_eq (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 2)) {s : Fin (n + 2)} (hs : s ≠ (kuhnFlip c t).2) :
    ∃ r, r ≠ t ∧ kuhnVertex (kuhnFlip c t).1.1 (kuhnFlip c t).1.2 s = kuhnVertex c.1 c.2 r := by
  obtain ⟨v, σ⟩ := c
  rcases eq_or_ne t 0 with rfl | h0
  · simp only [kuhnFlip, dite_true] at hs ⊢
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hs
    exact ⟨s.succ, Fin.succ_ne_zero s, kuhnVertex_rotate_castSucc v σ s⟩
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · simp only [kuhnFlip, h0, dite_true, dite_false] at hs ⊢
    obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.2 hs
    exact ⟨s.castSucc, Fin.castSucc_ne_last s, kuhnVertex_rotate_inv_succ v σ s⟩
  · simp only [kuhnFlip, h0, hl, dite_false] at hs ⊢
    exact ⟨s, hs, by rw [kuhnVertex_mul_swap v σ h0 hl, ite_eq_right hs]⟩

/-- The flipped cell shares the face opposite the vertex `t`. -/
theorem image_erase_kuhnFlip (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    (univ.erase (kuhnFlip c t).2).image (kuhnVertex (kuhnFlip c t).1.1 (kuhnFlip c t).1.2) =
      (univ.erase t).image (kuhnVertex c.1 c.2) := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · simp only [mem_image, mem_erase, mem_univ, and_true] at hx ⊢
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨r, hr, h⟩ := exists_kuhnVertex_kuhnFlip_eq c t hs
    exact ⟨r, hr, h.symm⟩
  · rw [card_image_of_injective _ (kuhnVertex_injective _ _),
      card_image_of_injective _ (kuhnVertex_injective _ _), card_erase_of_mem (mem_univ _),
      card_erase_of_mem (mem_univ _)]

/-- A step `j` makes a nonnegative coordinate negative only at the coordinate `j + 1`, and only
when it vanishes. -/
private lemma eq_succ_of_add_step_neg {x : Fin (n + 1) → ℤ} {j : Fin n} {i : Fin (n + 1)}
    (hx : 0 ≤ x i) (h : x i + kuhnStep j i < 0) : i = j.succ ∧ x i = 0 := by
  rw [kuhnStep_apply] at h
  by_cases h2 : i = j.succ
  · have h1 : i ≠ j.castSucc := h2 ▸ (Fin.castSucc_lt_succ (i := j)).ne'
    rw [ite_eq_right h1, ite_eq_left h2] at h
    exact ⟨h2, by omega⟩
  · rw [ite_eq_right h2] at h
    split_ifs at h <;> omega

/-- Undoing a step `j` makes a nonnegative coordinate negative only at the coordinate `j`, and
only when it vanishes. -/
private lemma eq_castSucc_of_sub_step_neg {x : Fin (n + 1) → ℤ} {j : Fin n} {i : Fin (n + 1)}
    (hx : 0 ≤ x i) (h : x i - kuhnStep j i < 0) : i = j.castSucc ∧ x i = 0 := by
  rw [kuhnStep_apply] at h
  by_cases h1 : i = j.castSucc
  · have h2 : i ≠ j.succ := h1 ▸ (Fin.castSucc_lt_succ (i := j)).ne
    rw [ite_eq_right h2, ite_eq_left h1] at h
    exact ⟨h1, by omega⟩
  · rw [ite_eq_right h1] at h
    split_ifs at h <;> omega

/-- If coordinate `i = b.succ` of `x` vanishes and stays nonnegative after the steps `a` and `b`,
then the step `a` raises it back: `i = a.castSucc`, and it vanishes again after both steps. -/
private lemma eq_castSucc_of_add_step_add_step_nonneg {x : Fin (n + 1) → ℤ} {a b : Fin n}
    (hab : a ≠ b) {i : Fin (n + 1)} (hi : i = b.succ) (hx : x i = 0)
    (h : 0 ≤ (x + kuhnStep a + kuhnStep b) i) :
    i = a.castSucc ∧ (x + kuhnStep a + kuhnStep b) i = 0 := by
  subst hi
  have hne : b.succ ≠ a.succ := fun h => hab (Fin.succ_injective _ h).symm
  have hcs : b.succ ≠ b.castSucc := (Fin.castSucc_lt_succ (i := b)).ne'
  simp only [Pi.add_apply, kuhnStep_apply, hx, hne, hcs, ↓reduceIte] at h ⊢
  by_cases h' : b.succ = a.castSucc
  · simp [h']
  · simp [h'] at h

section Facet

variable {v : Fin (n + 2) → ℤ} {σ : Equiv.Perm (Fin (n + 1))} {i : Fin (n + 2)}

/-- If rotating away the first vertex leaves the grid, the remaining face lies on a facet. -/
private lemma eq_zero_of_kuhnFlip_zero (hc : (v, σ) ∈ kuhnCells (n + 1) N)
    (h : kuhnVertex (v + kuhnStep (σ 0)) (σ * finRotate (n + 1)) (Fin.last _) i < 0) :
    ∀ s ≠ 0, kuhnVertex v σ s i = 0 := by
  rw [mem_kuhnCells_iff_forall_mem] at hc
  rw [kuhnVertex_rotate_last, Pi.add_apply] at h
  obtain ⟨hi, hx⟩ := eq_succ_of_add_step_neg ((mem_simplexGrid.1 (hc _)).1 i) h
  intro s hs
  refine le_antisymm ((kuhnVertex_apply_le (Fin.le_last s) fun k hsk _ hik => hs ?_).trans
    hx.le) ((mem_simplexGrid.1 (hc s)).1 i)
  rw [hi, Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq] at hik
  subst hik
  exact Fin.le_zero_iff.1 (hsk.trans_eq Fin.castSucc_zero)

/-- If rotating away the last vertex leaves the grid, the remaining face lies on a facet. -/
private lemma eq_zero_of_kuhnFlip_last (hc : (v, σ) ∈ kuhnCells (n + 1) N)
    (h : (v - kuhnStep (σ (Fin.last _))) i < 0) :
    ∀ s ≠ Fin.last _, kuhnVertex v σ s i = 0 := by
  rw [mem_kuhnCells_iff_forall_mem] at hc
  have hv := (mem_simplexGrid.1 (hc 0)).1 i
  rw [kuhnVertex_zero] at hv
  obtain ⟨hi, hx⟩ := eq_castSucc_of_sub_step_neg hv h
  intro s hs
  refine le_antisymm ((kuhnVertex_apply_le' (Fin.zero_le s) fun k _ hks hik => hs ?_).trans
    (by rw [kuhnVertex_zero]; exact hx.le)) ((mem_simplexGrid.1 (hc s)).1 i)
  rw [hi, Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq] at hik
  subst hik
  rw [Fin.lt_def] at hks
  exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last] at hks ⊢; omega)

/-- If swapping the steps around an inner vertex leaves the grid, the remaining face lies on a
facet. -/
private lemma eq_zero_of_kuhnFlip_swap (hc : (v, σ) ∈ kuhnCells (n + 1) N) {t : Fin (n + 2)}
    (h0 : t ≠ 0) (hl : t ≠ Fin.last _)
    (h : (kuhnVertex v σ (t.pred h0).castSucc + kuhnStep (σ (t.castPred hl))) i < 0) :
    ∀ s ≠ t, kuhnVertex v σ s i = 0 := by
  set p := t.pred h0
  set q := t.castPred hl
  have hp : (p : ℕ) + 1 = t := by
    simp only [p, Fin.val_pred]
    have := Fin.pos_iff_ne_zero.2 h0
    omega
  have hq : (q : ℕ) = t := Fin.coe_castPred t hl
  rw [mem_kuhnCells_iff_forall_mem] at hc
  have hnn (s) := (mem_simplexGrid.1 (hc s)).1 i
  rw [Pi.add_apply] at h
  obtain ⟨hi, hx⟩ := eq_succ_of_add_step_neg (hnn _) h
  -- the vertex after the two steps `σ p`, `σ q` is nonnegative, so step `σ p` raises coordinate `i`
  have hsq : kuhnVertex v σ q.succ =
      kuhnVertex v σ p.castSucc + kuhnStep (σ p) + kuhnStep (σ q) := by
    rw [kuhnVertex_succ', show q.castSucc = p.succ from Fin.ext (by simp; omega), kuhnVertex_succ']
  obtain ⟨hi', hy0⟩ := eq_castSucc_of_add_step_add_step_nonneg
    (σ.injective.ne fun h => by have := congrArg Fin.val h; omega) hi hx (hsq ▸ hnn q.succ)
  rw [← hsq] at hy0
  intro s hs
  refine le_antisymm ?_ (hnn s)
  rcases lt_or_gt_of_ne hs with hst | hst
  · -- before the face's gap, coordinate `i` only rises at step `σ p`
    refine (kuhnVertex_apply_le (t := p.castSucc) (Fin.le_def.2 ?_) fun k _ hkp hik => ?_).trans
      hx.le
    · rw [Fin.lt_def] at hst; simp only [Fin.val_castSucc]; omega
    · rw [hi, Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq] at hik
      subst hik
      rw [Fin.lt_def] at hkp
      simp only [Fin.val_castSucc] at hkp
      omega
  · -- after it, coordinate `i` only falls at step `σ q`
    refine (kuhnVertex_apply_le' (s := q.succ) (Fin.le_def.2 ?_) fun k hkq _ hik => ?_).trans
      hy0.le
    · rw [Fin.lt_def] at hst; simp only [Fin.val_succ]; omega
    · rw [hi', Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq] at hik
      subst hik
      rw [Fin.le_def] at hkq
      simp only [Fin.val_castSucc, Fin.val_succ] at hkq
      omega

end Facet

/-- If the flipped cell leaves the grid, then the face opposite `t` lies on a facet `xᵢ = 0` of
the simplex. -/
theorem exists_eq_zero_of_kuhnFlip_notMem {c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))}
    {t : Fin (n + 2)} (hc : c ∈ kuhnCells (n + 1) N) (hf : (kuhnFlip c t).1 ∉ kuhnCells (n + 1) N) :
    ∃ i, ∀ s ≠ t, kuhnVertex c.1 c.2 s i = 0 := by
  -- the new vertex of the flipped cell leaves the grid; it has coordinate sum `N`
  have hneg : ∃ i, kuhnVertex (kuhnFlip c t).1.1 (kuhnFlip c t).1.2 (kuhnFlip c t).2 i < 0 := by
    have hgrid (s) (hs : s ≠ (kuhnFlip c t).2) :
        kuhnVertex (kuhnFlip c t).1.1 (kuhnFlip c t).1.2 s ∈ simplexGrid (n + 1) N := by
      obtain ⟨r, -, h⟩ := exists_kuhnVertex_kuhnFlip_eq c t hs
      exact h ▸ mem_kuhnCells_iff_forall_mem.1 hc r
    obtain ⟨s, hs⟩ := not_forall.1 (mt mem_kuhnCells_iff_forall_mem.2 hf)
    obtain rfl : s = (kuhnFlip c t).2 := by_contra fun h => hs (hgrid s h)
    obtain ⟨s', hs'⟩ : ∃ s', s' ≠ (kuhnFlip c t).2 :=
      ⟨if (kuhnFlip c t).2 = 0 then Fin.last _ else 0, by split_ifs with h <;> simp [h, Ne.symm]⟩
    have hsum := (mem_simplexGrid.1 (hgrid s' hs')).2
    rw [sum_kuhnVertex,
      ← sum_kuhnVertex (kuhnFlip c t).1.1 (kuhnFlip c t).1.2 (kuhnFlip c t).2] at hsum
    by_contra hcon
    exact hs (mem_simplexGrid.2 ⟨fun i => not_lt.1 fun h => hcon ⟨i, h⟩, hsum⟩)
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨v, σ⟩ := c
  refine ⟨i, ?_⟩
  rcases eq_or_ne t 0 with rfl | h0
  · simp only [kuhnFlip, ↓reduceDIte] at hi
    exact eq_zero_of_kuhnFlip_zero hc hi
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · simp only [kuhnFlip, h0, ↓reduceDIte, kuhnVertex_zero] at hi
    exact eq_zero_of_kuhnFlip_last hc hi
  · simp only [kuhnFlip, h0, hl, ↓reduceDIte, kuhnVertex_mul_swap v σ h0 hl] at hi
    exact eq_zero_of_kuhnFlip_swap hc h0 hl hi

/-! ### Cells containing a face -/

/-- Distinct steps are distinct vectors. -/
private lemma kuhnStep_injective : Function.Injective (kuhnStep (n := n)) := by
  intro a b h
  by_contra hab
  have h' := congrFun h a.castSucc
  have h1 : a.castSucc ≠ a.succ := (Fin.castSucc_lt_succ (i := a)).ne
  have h2 : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective _ h)
  simp only [kuhnStep_apply, h1, h2, ↓reduceIte] at h'
  split_ifs at h' <;> omega

/-- Two cells whose vertices agree at two consecutive positions take the same step between
them. -/
private lemma apply_eq_of_kuhnVertex_eq {v w : Fin (n + 1) → ℤ} {σ τ : Equiv.Perm (Fin n)}
    {k : Fin n} (h₁ : kuhnVertex w τ k.castSucc = kuhnVertex v σ k.castSucc)
    (h₂ : kuhnVertex w τ k.succ = kuhnVertex v σ k.succ) : τ k = σ k := by
  rw [kuhnVertex_succ', kuhnVertex_succ', h₁] at h₂
  exact kuhnStep_injective (add_left_cancel h₂)

/-- Two cells whose vertices agree at every position but the first are equal. -/
private lemma eq_of_forall_ne_zero {c d : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))}
    (h : ∀ s ≠ 0, kuhnVertex d.1 d.2 s = kuhnVertex c.1 c.2 s) : d = c := by
  obtain ⟨v, σ⟩ := c
  obtain ⟨w, τ⟩ := d
  have hτ : τ = σ := Equiv.ext_of_forall_ne (a := 0) fun k hk =>
    apply_eq_of_kuhnVertex_eq (h _ (Fin.castSucc_ne_zero_iff.2 hk)) (h _ (Fin.succ_ne_zero k))
  subst hτ
  have h1 := h _ (Fin.succ_ne_zero 0)
  rw [kuhnVertex_succ', kuhnVertex_succ', Fin.castSucc_zero, kuhnVertex_zero,
    kuhnVertex_zero] at h1
  rw [show w = v from add_right_cancel h1]

/-- Two cells whose vertices agree at every position but the last are equal. -/
private lemma eq_of_forall_ne_last {c d : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))}
    (h : ∀ s ≠ Fin.last _, kuhnVertex d.1 d.2 s = kuhnVertex c.1 c.2 s) : d = c := by
  obtain ⟨v, σ⟩ := c
  obtain ⟨w, τ⟩ := d
  have hτ : τ = σ := Equiv.ext_of_forall_ne (a := Fin.last n) fun k hk =>
    apply_eq_of_kuhnVertex_eq (h _ (Fin.castSucc_ne_last k))
      (h _ fun h' => hk (Fin.succ_injective _ (h'.trans (Fin.succ_last n).symm)))
  subst hτ
  have h0 := h 0 Fin.last_pos.ne
  rw [kuhnVertex_zero, kuhnVertex_zero] at h0
  rw [show w = v from h0]

/-- Two cells whose vertices agree at every position but `t` are equal, or differ by the flip at
`t`. -/
private lemma eq_or_eq_kuhnFlip_of_forall_ne {c d : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))}
    {t : Fin (n + 2)} (h : ∀ s ≠ t, kuhnVertex d.1 d.2 s = kuhnVertex c.1 c.2 s) :
    d = c ∨ d = (kuhnFlip c t).1 := by
  rcases eq_or_ne t 0 with rfl | h0
  · exact .inl (eq_of_forall_ne_zero h)
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · exact .inl (eq_of_forall_ne_last h)
  obtain ⟨v, σ⟩ := c
  obtain ⟨w, τ⟩ := d
  set p := t.pred h0
  set q := t.castPred hl
  have hp : p.succ = t := Fin.succ_pred t h0
  have hq : q.castSucc = t := Fin.castSucc_castPred t hl
  -- the steps away from `p` and `q` agree, and so do the base points
  have hstep (k : Fin (n + 1)) (hkp : k ≠ p) (hkq : k ≠ q) : τ k = σ k :=
    apply_eq_of_kuhnVertex_eq (h _ fun h' => hkq (Fin.castSucc_injective _ (h'.trans hq.symm)))
      (h _ fun h' => hkp (Fin.succ_injective _ (h'.trans hp.symm)))
  have hw : w = v := by simpa using h 0 (Ne.symm h0)
  subst hw
  have hflip : (kuhnFlip (w, σ) t).1 = (w, σ * Equiv.swap p q) := by simp [kuhnFlip, h0, hl, p, q]
  rw [hflip]
  by_cases hτp : τ p = σ p
  · refine .inl (Prod.ext rfl (Equiv.ext_of_forall_ne (a := q) fun k hk => ?_))
    rcases eq_or_ne k p with rfl | hkp
    · exact hτp
    · exact hstep k hkp hk
  -- otherwise `τ` takes the step `σ q` at `p`, since every other step is taken elsewhere
  have hτp' : τ p = σ q := by
    set b := σ.symm (τ p)
    have hb : σ b = τ p := σ.apply_symm_apply _
    by_contra hne
    have hbp : b ≠ p := fun h' => hτp (by rw [← hb, h'])
    have hbq : b ≠ q := fun h' => hne (by rw [← hb, h'])
    exact hbp (τ.injective ((hstep b hbp hbq).trans hb))
  refine .inr (Prod.ext rfl (Equiv.ext_of_forall_ne (a := q) fun k hk => ?_))
  rcases eq_or_ne k p with rfl | hkp
  · simp [hτp']
  · simp [Equiv.swap_apply_of_ne_of_ne hkp hk, hstep k hkp hk]

/-- If the face of the cell `(v, σ)` opposite its vertex `t` lies in the cell `(w, τ)`, then the
vertices of the face keep their positions in `(w, τ)`, or `t` is an end of the chain and they are
all shifted by one position. -/
private lemma forall_kuhnVertex_eq_of_forall_ne_mem {v w : Fin (n + 2) → ℤ}
    {σ τ : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 2)}
    (h : ∀ s ≠ t, kuhnVertex v σ s ∈ kuhnCellVertices (w, τ)) :
    (∀ s ≠ t, kuhnVertex w τ s = kuhnVertex v σ s) ∨
      (t = Fin.last _ ∧ ∀ s : Fin (n + 1), kuhnVertex w τ s.succ = kuhnVertex v σ s.castSucc) ∨
      (t = 0 ∧ ∀ s : Fin (n + 1), kuhnVertex w τ s.castSucc = kuhnVertex v σ s.succ) := by
  -- the index-weighted sum drops by one along each chain, so positions shift by a constant
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (∑ i, (i.val : ℤ) * w i) - ∑ i, (i.val : ℤ) * v i := ⟨_, rfl⟩
  have key (s : Fin (n + 2)) (hs : s ≠ t) :
      ∃ s' : Fin (n + 2), (s' : ℤ) = s + D ∧ kuhnVertex w τ s' = kuhnVertex v σ s := by
    obtain ⟨s', hs'⟩ := mem_kuhnCellVertices.1 (h s hs)
    -- the weight is computed over `Fin (n + 1 + 1)`; restate it over `Fin (n + 2)` for `omega`
    have hW : (∑ i : Fin (n + 2), (i.val : ℤ) * w i) - s' =
        (∑ i : Fin (n + 2), (i.val : ℤ) * v i) - s :=
      weighted_sum_sub_val_eq_of_kuhnVertex_eq hs'
    exact ⟨s', by omega, hs'⟩
  rcases lt_trichotomy D 0 with hD | hD | hD
  · -- a negative shift moves the first vertex out of the chain, so it is the missing one
    have ht : t = 0 := by
      by_contra ht
      obtain ⟨s', hs', -⟩ := key 0 (Ne.symm ht)
      simp only [Fin.val_zero, Nat.cast_zero, zero_add] at hs'
      omega
    subst ht
    obtain ⟨s₁, hs₁, -⟩ := key (Fin.succ 0) (Fin.succ_ne_zero 0)
    simp only [Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at hs₁
    refine .inr (.inr ⟨rfl, fun s => ?_⟩)
    obtain ⟨s', hs', heq⟩ := key s.succ (Fin.succ_ne_zero s)
    rwa [show s' = s.castSucc from Fin.ext (by simp only [Fin.val_succ] at hs'; simp; omega)]
      at heq
  · refine .inl fun s hs => ?_
    obtain ⟨s', hs', heq⟩ := key s hs
    rwa [show s' = s from Fin.ext (by omega)] at heq
  · -- a positive shift moves the last vertex out of the chain, so it is the missing one
    have ht : t = Fin.last _ := by
      by_contra ht
      obtain ⟨s', hs', -⟩ := key (Fin.last _) (Ne.symm ht)
      have := s'.isLt
      simp only [Fin.val_last] at hs'
      omega
    subst ht
    obtain ⟨s₁, hs₁, -⟩ := key (Fin.last n).castSucc (Fin.castSucc_ne_last _)
    have := s₁.isLt
    simp only [Fin.val_castSucc, Fin.val_last] at hs₁
    refine .inr (.inl ⟨rfl, fun s => ?_⟩)
    obtain ⟨s', hs', heq⟩ := key s.castSucc (Fin.castSucc_ne_last s)
    rwa [show s' = s.succ from Fin.ext (by simp only [Fin.val_castSucc] at hs'; simp; omega)]
      at heq

/-- Every cell containing the face of the cell `c` opposite its vertex `t` is `c` or the flipped
cell. -/
private lemma eq_or_eq_kuhnFlip_of_forall_ne_mem
    {c d : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))} {t : Fin (n + 2)}
    (h : ∀ s ≠ t, kuhnVertex c.1 c.2 s ∈ kuhnCellVertices d) :
    d = c ∨ d = (kuhnFlip c t).1 := by
  obtain ⟨v, σ⟩ := c
  obtain ⟨w, τ⟩ := d
  have hl0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  rcases forall_kuhnVertex_eq_of_forall_ne_mem h with h' | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · exact eq_or_eq_kuhnFlip_of_forall_ne h'
  · refine .inr (eq_of_forall_ne_zero fun s hs => ?_)
    obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.2 hs
    simp only [kuhnFlip, hl0, ↓reduceDIte, kuhnVertex_rotate_inv_succ]
    exact h' s
  · refine .inr (eq_of_forall_ne_last fun s hs => ?_)
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hs
    simp only [kuhnFlip, ↓reduceDIte, kuhnVertex_rotate_castSucc]
    exact h' s

/-- The new vertex of the flipped cell and the vertex `t` it replaces add up to the sum of two
vertices of the common face. -/
private lemma exists_kuhnVertex_kuhnFlip_add_eq (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    ∃ a ≠ t, ∃ b ≠ t, kuhnVertex (kuhnFlip c t).1.1 (kuhnFlip c t).1.2 (kuhnFlip c t).2 +
      kuhnVertex c.1 c.2 t = kuhnVertex c.1 c.2 a + kuhnVertex c.1 c.2 b := by
  obtain ⟨v, σ⟩ := c
  have hl0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  rcases eq_or_ne t 0 with rfl | h0
  · refine ⟨Fin.last _, hl0, Fin.succ 0, Fin.succ_ne_zero 0, ?_⟩
    simp only [kuhnFlip, ↓reduceDIte, kuhnVertex_rotate_last, kuhnVertex_zero, kuhnVertex_succ',
      Fin.castSucc_zero]
    abel
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · refine ⟨0, hl0.symm, (Fin.last n).castSucc, Fin.castSucc_ne_last _, ?_⟩
    simp only [kuhnFlip, hl0, ↓reduceDIte, kuhnVertex_zero]
    rw [← Fin.succ_last, kuhnVertex_succ']
    abel
  · set p := t.pred h0
    set q := t.castPred hl
    have hp : p.succ = t := Fin.succ_pred t h0
    have hq : q.castSucc = t := Fin.castSucc_castPred t hl
    refine ⟨p.castSucc, (Fin.castSucc_pred_lt h0).ne, q.succ, (Fin.lt_succ_castPred hl).ne', ?_⟩
    have e1 : kuhnVertex v σ t = kuhnVertex v σ p.castSucc + kuhnStep (σ p) := by
      rw [← kuhnVertex_succ', hp]
    have e2 : kuhnVertex v σ q.succ = kuhnVertex v σ t + kuhnStep (σ q) := by
      rw [kuhnVertex_succ', hq]
    have e3 : kuhnVertex v (σ * Equiv.swap p q) t = kuhnVertex v σ p.castSucc + kuhnStep (σ q) := by
      simp [p, q, kuhnVertex_mul_swap v σ h0 hl]
    simp only [kuhnFlip, h0, hl, ↓reduceDIte]
    rw [e3, e2, e1]
    abel

/-- Not every vertex of a cell lies on a given facet `xᵢ = 0`: some step changes the
coordinate `i`. -/
private lemma exists_kuhnVertex_apply_ne_zero (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 2)) : ∃ s, kuhnVertex v σ s i ≠ 0 := by
  -- a step `j` with `kuhnStep j i ≠ 0`
  obtain ⟨j, hj⟩ : ∃ j, kuhnStep j i ≠ 0 := by
    refine Fin.lastCases ⟨Fin.last n, ?_⟩ (fun j => ⟨j, ?_⟩) i
    · simp [kuhnStep_apply, (Fin.castSucc_ne_last (Fin.last n)).symm]
    · simp [kuhnStep_apply, (Fin.castSucc_lt_succ (i := j)).ne]
  by_contra hall
  simp only [not_exists, not_not] at hall
  have := congrFun (kuhnVertex_succ' v σ (σ.symm j)) i
  simp only [Pi.add_apply, hall, Equiv.apply_symm_apply, zero_add] at this
  exact hj this.symm

/-- If the face of a cell opposite its vertex `t` lies on a facet `xᵢ = 0`, the flipped cell
leaves the grid. -/
private lemma kuhnFlip_notMem_of_forall_ne_eq_zero
    {c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))} {t : Fin (n + 2)}
    (hc : c ∈ kuhnCells (n + 1) N) {i : Fin (n + 2)}
    (h : ∀ s ≠ t, kuhnVertex c.1 c.2 s i = 0) : (kuhnFlip c t).1 ∉ kuhnCells (n + 1) N := by
  intro hf
  obtain ⟨a, ha, b, hb, hsum⟩ := exists_kuhnVertex_kuhnFlip_add_eq c t
  have hsum_i := congrFun hsum i
  simp only [Pi.add_apply, h a ha, h b hb, add_zero] at hsum_i
  -- the vertex `t` is the only one off the facet
  have hx : kuhnVertex c.1 c.2 t i ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_kuhnVertex_apply_ne_zero c.1 c.2 i
    obtain rfl : s = t := by_contra fun hst => hs (h s hst)
    exact hs
  have hx' := (mem_kuhnCells.1 hc).1 t i
  have hy := (mem_kuhnCells.1 hf).1 (kuhnFlip c t).2 i
  exact hx ((add_eq_zero_iff_of_nonneg_left hy hx').1 hsum_i).2

/-- The face of the cell `c` opposite its vertex `t`, as the image of the other positions. -/
private lemma erase_kuhnVertex_eq_image (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n))
    (t : Fin (n + 1)) :
    (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t) =
      (univ.erase t).image (kuhnVertex c.1 c.2) := by
  rw [image_erase (kuhnVertex_injective _ _),
    show kuhnCellVertices c = univ.image (kuhnVertex c.1 c.2) by ext; simp]

/-- The count of cells containing a face, in positive dimension. -/
private lemma card_filter_erase_kuhnVertex_subset_succ
    {c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))} (hc : c ∈ kuhnCells (n + 1) N)
    (t : Fin (n + 2)) :
    #{d ∈ kuhnCells (n + 1) N |
        (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t) ⊆ kuhnCellVertices d} =
      if ∃ i, ∀ x ∈ (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t), x i = 0 then 1 else 2 := by
  have hface : ∀ {P : (Fin (n + 2) → ℤ) → Prop},
      (∀ x ∈ (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t), P x) ↔
        ∀ s ≠ t, P (kuhnVertex c.1 c.2 s) := by
    simp [erase_kuhnVertex_eq_image]
  have hflip : (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t) ⊆
      kuhnCellVertices (kuhnFlip c t).1 := by
    rw [erase_kuhnVertex_eq_image, ← image_erase_kuhnFlip]
    intro x hx
    obtain ⟨s, -, rfl⟩ := mem_image.1 hx
    exact kuhnVertex_mem_kuhnCellVertices _ s
  have hne : (kuhnFlip c t).1 ≠ c := by
    intro h
    refine kuhnFlip_ne c t (Prod.ext h ?_)
    by_contra ht
    have himage := image_erase_kuhnFlip c t
    rw [h] at himage
    have hmem : kuhnVertex c.1 c.2 t ∈ (univ.erase (kuhnFlip c t).2).image (kuhnVertex c.1 c.2) :=
      mem_image_of_mem _ (mem_erase.2 ⟨Ne.symm ht, mem_univ _⟩)
    rw [himage] at hmem
    simp at hmem
  have hcells : ∀ d, d ∈ kuhnCells (n + 1) N ∧
      (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t) ⊆ kuhnCellVertices d ↔
        d = c ∨ (d = (kuhnFlip c t).1 ∧ (kuhnFlip c t).1 ∈ kuhnCells (n + 1) N) := by
    intro d
    constructor
    · rintro ⟨hd, hsub⟩
      rcases eq_or_eq_kuhnFlip_of_forall_ne_mem (hface.1 fun x hx => hsub hx) with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨rfl, hd⟩
    · rintro (rfl | ⟨rfl, hf⟩)
      · exact ⟨hc, erase_subset _ _⟩
      · exact ⟨hf, hflip⟩
  split_ifs with hfacet
  · have hf : (kuhnFlip c t).1 ∉ kuhnCells (n + 1) N := by
      obtain ⟨i, hi⟩ := hfacet
      exact kuhnFlip_notMem_of_forall_ne_eq_zero hc (hface.1 hi)
    exact card_eq_one.2 ⟨c, by ext d; simp [hcells, hf]⟩
  · have hf : (kuhnFlip c t).1 ∈ kuhnCells (n + 1) N := by
      by_contra hf
      obtain ⟨i, hi⟩ := exists_eq_zero_of_kuhnFlip_notMem hc hf
      exact hfacet ⟨i, hface.2 hi⟩
    exact card_eq_two.2 ⟨c, (kuhnFlip c t).1, hne.symm, by ext d; simp [hcells, hf]⟩

/-- **Faces of the staircase subdivision.** The face of a cell opposite one of its vertices lies
in exactly two cells of the subdivision, or in exactly one when all its vertices lie on a common
facet `xᵢ = 0` of the simplex. -/
theorem card_filter_erase_kuhnVertex_subset_kuhnCellVertices
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} (hc : c ∈ kuhnCells n N) (t : Fin (n + 1)) :
    #{d ∈ kuhnCells n N |
        (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t) ⊆ kuhnCellVertices d} =
      if ∃ i, ∀ x ∈ (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t), x i = 0 then 1 else 2 := by
  cases n with
  | zero =>
    -- the face of a point is empty, and there is one cell
    have hempty : (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t) = ∅ := by
      rw [← card_eq_zero, card_erase_of_mem (kuhnVertex_mem_kuhnCellVertices c t),
        card_kuhnCellVertices]
    simp [hempty, card_kuhnCells]
  | succ n => exact card_filter_erase_kuhnVertex_subset_succ hc t

end TauCeti.TopologicalCombinatorics
