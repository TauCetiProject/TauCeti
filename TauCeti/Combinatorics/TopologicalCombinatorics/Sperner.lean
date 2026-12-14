/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Sperner's lemma on the staircase subdivision

A labelling of the grid `simplexGrid n N` by `Fin (n + 1)` is a *Sperner labelling*
(`IsSpernerLabelling`) when every grid point `x` gets a label `i` with `x i ≠ 0`. A cell of the
staircase subdivision `kuhnCells n N` is *fully labelled* (`fullyLabelledCells`) when its `n + 1`
vertices carry `n + 1` different labels. Sperner's lemma, `odd_card_fullyLabelledCells`, says that
every Sperner labelling has an odd number of fully labelled cells, so at least one. It is the
combinatorial input for fixed-point and fair-division arguments that pass to the limit over finer
and finer subdivisions.

## Implementation notes

The proof counts doors, as in Su's proof for arbitrary triangulations, by induction on `n`. A
door is a face of a cell carrying exactly the labels `1, …, n`. A fully labelled cell has one door
and every other cell none or two, so the pairs of a cell and one of its doors are as many as the
fully labelled cells, modulo `2`. The face of a cell opposite one of its vertices is also a face
of a neighbouring cell, obtained by swapping two consecutive steps, or by rotating the steps and
moving the base point by one step. This pairing is an involution without fixed points on the pairs
whose neighbour is again a cell of the subdivision. When the neighbour leaves the grid, the face
lies on a facet `xᵢ = 0` of the simplex; for a door the Sperner condition forces `i = 0`, and
these doors correspond to the fully labelled cells of the labelling induced on the facet `x₀ = 0`,
a Sperner labelling of the subdivision of dimension `n - 1`.

## Main results

* `TauCeti.TopologicalCombinatorics.odd_card_fullyLabelledCells`: Sperner's lemma.

## References

* F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math. Monthly 106 (1999),
  930–942, §2.
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4 (1960), 518–524.
-/

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ}

/-- A labelling `lab` of the grid `simplexGrid n N` by `Fin (n + 1)` is a *Sperner labelling* when
every grid point `x` gets a label `i` with `x i ≠ 0`: no point of the facet `xᵢ = 0` of the
simplex is labelled `i`. Only the values of `lab` on the grid matter. -/
def IsSpernerLabelling (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) : Prop :=
  ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0

/-- Unfolds `IsSpernerLabelling`. -/
theorem isSpernerLabelling_iff {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)} :
    IsSpernerLabelling n N lab ↔ ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0 :=
  Iff.rfl

/-- The cells of the staircase subdivision `kuhnCells n N` that are *fully labelled* by `lab`:
their `n + 1` vertices carry `n + 1` different labels. -/
def fullyLabelledCells (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) :
    Finset ((Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :=
  (kuhnCells n N).filter fun c => Function.Injective fun t => lab (kuhnVertex c.1 c.2 t)

/-- A cell is fully labelled when the labels of its vertices are pairwise distinct. -/
@[simp] theorem mem_fullyLabelledCells {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ fullyLabelledCells n N lab ↔
      c ∈ kuhnCells n N ∧ Function.Injective fun t => lab (kuhnVertex c.1 c.2 t) :=
  mem_filter

/-- A pair is a cell exactly when all its staircase vertices lie in the grid. -/
private lemma mem_kuhnCells_iff_forall_mem {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ kuhnCells n N ↔ ∀ t, kuhnVertex c.1 c.2 t ∈ simplexGrid n N := by
  simp only [mem_kuhnCells_iff_kuhnCellVertices_subset, subset_iff, mem_kuhnCellVertices,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- The step `e_j - e_(j+1)` of a staircase. -/
private def step (j : Fin n) : Fin (n + 1) → ℤ := Pi.single j.castSucc 1 - Pi.single j.succ 1

private lemma step_apply (j : Fin n) (i : Fin (n + 1)) :
    step j i = (if i = j.castSucc then 1 else 0) - (if i = j.succ then 1 else 0) := by
  simp [step, Pi.single_apply]

private lemma kuhnVertex_succ' (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) (t : Fin n) :
    kuhnVertex v σ t.succ = kuhnVertex v σ t.castSucc + step (σ t) :=
  kuhnVertex_succ v σ t

/-- The staircase vertices are the only sequence starting at `v` and taking the steps `σ`. -/
private lemma eq_kuhnVertex {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {f : Fin (n + 1) → Fin (n + 1) → ℤ} (h0 : f 0 = v)
    (hs : ∀ k, f k.succ = f k.castSucc + step (σ k)) : f = kuhnVertex v σ := by
  funext t
  induction t using Fin.induction with
  | zero => simp [h0]
  | succ k ih => rw [hs, ih, kuhnVertex_succ']

/-- Along the cell, coordinate `i` can only decrease at a step `σ k` with `(σ k).succ = i`. -/
private lemma kuhnVertex_apply_le {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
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
private def flip (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t : Fin (n + 2)) :
    ((Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) × Fin (n + 2) :=
  if h0 : t = 0 then ((c.1 + step (c.2 0), c.2 * finRotate (n + 1)), Fin.last _)
  else if hl : t = Fin.last _ then
    ((c.1 - step (c.2 (Fin.last _)), c.2 * (finRotate (n + 1))⁻¹), 0)
  else ((c.1, c.2 * Equiv.swap (t.pred h0) (t.castPred hl)), t)

/-- Starting one step later and taking the first step last shifts the vertices by one. -/
private lemma kuhnVertex_rotate_castSucc (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    (s : Fin (n + 1)) :
    kuhnVertex (v + step (σ 0)) (σ * finRotate (n + 1)) s.castSucc = kuhnVertex v σ s.succ := by
  induction s using Fin.induction with
  | zero => simp only [kuhnVertex_succ', Fin.castSucc_zero, kuhnVertex_zero]
  | succ k ih =>
    rw [← Fin.succ_castSucc, kuhnVertex_succ', ih, Equiv.Perm.mul_apply,
      show finRotate (n + 1) k.castSucc = k.succ by simp,
      kuhnVertex_succ' v σ k.succ, Fin.succ_castSucc]

private lemma kuhnVertex_rotate_last (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1))) :
    kuhnVertex (v + step (σ 0)) (σ * finRotate (n + 1)) (Fin.last _) =
      kuhnVertex v σ (Fin.last _) + step (σ 0) := by
  rw [← Fin.succ_last, kuhnVertex_succ', kuhnVertex_rotate_castSucc, Equiv.Perm.mul_apply,
    finRotate_last]

/-- Starting one step earlier and taking the last step first shifts the vertices by one. -/
private lemma kuhnVertex_rotate_inv_succ (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    (s : Fin (n + 1)) :
    kuhnVertex (v - step (σ (Fin.last _))) (σ * (finRotate (n + 1))⁻¹) s.succ =
      kuhnVertex v σ s.castSucc := by
  have := kuhnVertex_rotate_castSucc (v - step (σ (Fin.last _))) (σ * (finRotate (n + 1))⁻¹) s
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 finRotate_last.symm, sub_add_cancel,
    inv_mul_cancel_right] at this
  exact this.symm

/-- Swapping the two steps around the vertex `t` changes the vertex `t` only. -/
private lemma kuhnVertex_mul_swap (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    {t : Fin (n + 2)} (h0 : t ≠ 0) (hl : t ≠ Fin.last _) (s : Fin (n + 2)) :
    kuhnVertex v (σ * Equiv.swap (t.pred h0) (t.castPred hl)) s =
      if s = t then kuhnVertex v σ (t.pred h0).castSucc + step (σ (t.castPred hl))
      else kuhnVertex v σ s := by
  set p := t.pred h0
  set q := t.castPred hl
  have hp : p.succ = t := Fin.succ_pred t h0
  have hq : q.castSucc = t := Fin.castSucc_castPred t hl
  have hpt : p.castSucc ≠ t := fun h => by
    have h1 := congrArg Fin.val hp
    have := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at h1 this
    omega
  have hqt : q.succ ≠ t := fun h => by
    have h1 := congrArg Fin.val hq
    have := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at h1 this
    omega
  refine (congrFun (eq_kuhnVertex (f := fun s => if s = t then
    kuhnVertex v σ p.castSucc + step (σ q) else kuhnVertex v σ s) ?_ ?_) s).symm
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
private lemma flip_flip (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t : Fin (n + 2)) :
    flip (flip c t).1 (flip c t).2 = (c, t) := by
  obtain ⟨v, σ⟩ := c
  have hl0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  rcases eq_or_ne t 0 with rfl | h0
  · simp only [flip, hl0, ↓reduceDIte, Equiv.Perm.mul_apply, finRotate_last,
      add_sub_cancel_right, mul_inv_cancel_right]
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · simp only [flip, hl0, ↓reduceDIte, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq.2 finRotate_last.symm, sub_add_cancel, inv_mul_cancel_right]
  · simp [flip, h0, hl, mul_assoc]

/-- Flipping has no fixed points. -/
private lemma flip_ne (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t : Fin (n + 2)) :
    flip c t ≠ (c, t) := by
  obtain ⟨v, σ⟩ := c
  have hl0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  rcases eq_or_ne t 0 with rfl | h0
  · simp [flip, hl0]
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · simp [flip, hl0.symm]
  · simp only [flip, h0, hl, dite_false, ne_eq, Prod.mk.injEq, true_and, and_true]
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
private lemma exists_kuhnVertex_flip_eq (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 2)) {s : Fin (n + 2)} (hs : s ≠ (flip c t).2) :
    ∃ r, r ≠ t ∧ kuhnVertex (flip c t).1.1 (flip c t).1.2 s = kuhnVertex c.1 c.2 r := by
  obtain ⟨v, σ⟩ := c
  rcases eq_or_ne t 0 with rfl | h0
  · simp only [flip, dite_true] at hs ⊢
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hs
    exact ⟨s.succ, Fin.succ_ne_zero s, kuhnVertex_rotate_castSucc v σ s⟩
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · simp only [flip, h0, dite_true, dite_false] at hs ⊢
    obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.2 hs
    exact ⟨s.castSucc, Fin.castSucc_ne_last s, kuhnVertex_rotate_inv_succ v σ s⟩
  · simp only [flip, h0, hl, dite_false] at hs ⊢
    exact ⟨s, hs, by rw [kuhnVertex_mul_swap v σ h0 hl, ite_eq_right hs]⟩

/-- The flipped cell shares the face opposite the vertex `t`. -/
private lemma image_erase_flip (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    (univ.erase (flip c t).2).image (kuhnVertex (flip c t).1.1 (flip c t).1.2) =
      (univ.erase t).image (kuhnVertex c.1 c.2) := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · simp only [mem_image, mem_erase, mem_univ, and_true] at hx ⊢
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨r, hr, h⟩ := exists_kuhnVertex_flip_eq c t hs
    exact ⟨r, hr, h.symm⟩
  · rw [card_image_of_injective _ (kuhnVertex_injective _ _),
      card_image_of_injective _ (kuhnVertex_injective _ _), card_erase_of_mem (mem_univ _),
      card_erase_of_mem (mem_univ _)]

/-- A step `j` makes a nonnegative coordinate negative only at the coordinate `j + 1`, and only
when it vanishes. -/
private lemma eq_succ_of_add_step_neg {x : Fin (n + 1) → ℤ} {j : Fin n} {i : Fin (n + 1)}
    (hx : 0 ≤ x i) (h : x i + step j i < 0) : i = j.succ ∧ x i = 0 := by
  rw [step_apply] at h
  by_cases h2 : i = j.succ
  · have h1 : i ≠ j.castSucc := h2 ▸ (Fin.castSucc_lt_succ (i := j)).ne'
    rw [ite_eq_right h1, ite_eq_left h2] at h
    exact ⟨h2, by omega⟩
  · rw [ite_eq_right h2] at h
    split_ifs at h <;> omega

/-- Undoing a step `j` makes a nonnegative coordinate negative only at the coordinate `j`, and
only when it vanishes. -/
private lemma eq_castSucc_of_sub_step_neg {x : Fin (n + 1) → ℤ} {j : Fin n} {i : Fin (n + 1)}
    (hx : 0 ≤ x i) (h : x i - step j i < 0) : i = j.castSucc ∧ x i = 0 := by
  rw [step_apply] at h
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
    (h : 0 ≤ (x + step a + step b) i) : i = a.castSucc ∧ (x + step a + step b) i = 0 := by
  subst hi
  have hne : b.succ ≠ a.succ := fun h => hab (Fin.succ_injective _ h).symm
  have hcs : b.succ ≠ b.castSucc := (Fin.castSucc_lt_succ (i := b)).ne'
  simp only [Pi.add_apply, step_apply, hx, hne, hcs, ↓reduceIte] at h ⊢
  by_cases h' : b.succ = a.castSucc
  · simp [h']
  · simp [h'] at h

section Facet

variable {v : Fin (n + 2) → ℤ} {σ : Equiv.Perm (Fin (n + 1))} {i : Fin (n + 2)}

/-- If rotating away the first vertex leaves the grid, the remaining face lies on a facet. -/
private lemma eq_zero_of_flip_zero (hc : (v, σ) ∈ kuhnCells (n + 1) N)
    (h : kuhnVertex (v + step (σ 0)) (σ * finRotate (n + 1)) (Fin.last _) i < 0) :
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
private lemma eq_zero_of_flip_last (hc : (v, σ) ∈ kuhnCells (n + 1) N)
    (h : (v - step (σ (Fin.last _))) i < 0) :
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
private lemma eq_zero_of_flip_swap (hc : (v, σ) ∈ kuhnCells (n + 1) N) {t : Fin (n + 2)}
    (h0 : t ≠ 0) (hl : t ≠ Fin.last _)
    (h : (kuhnVertex v σ (t.pred h0).castSucc + step (σ (t.castPred hl))) i < 0) :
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
      kuhnVertex v σ p.castSucc + step (σ p) + step (σ q) := by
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
private lemma exists_eq_zero_of_flip_notMem {c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))}
    {t : Fin (n + 2)} (hc : c ∈ kuhnCells (n + 1) N) (hf : (flip c t).1 ∉ kuhnCells (n + 1) N) :
    ∃ i, ∀ s ≠ t, kuhnVertex c.1 c.2 s i = 0 := by
  -- the new vertex of the flipped cell leaves the grid; it has coordinate sum `N`
  have hneg : ∃ i, kuhnVertex (flip c t).1.1 (flip c t).1.2 (flip c t).2 i < 0 := by
    have hgrid (s) (hs : s ≠ (flip c t).2) :
        kuhnVertex (flip c t).1.1 (flip c t).1.2 s ∈ simplexGrid (n + 1) N := by
      obtain ⟨r, -, h⟩ := exists_kuhnVertex_flip_eq c t hs
      exact h ▸ mem_kuhnCells_iff_forall_mem.1 hc r
    obtain ⟨s, hs⟩ := not_forall.1 (mt mem_kuhnCells_iff_forall_mem.2 hf)
    obtain rfl : s = (flip c t).2 := by_contra fun h => hs (hgrid s h)
    obtain ⟨s', hs'⟩ : ∃ s', s' ≠ (flip c t).2 :=
      ⟨if (flip c t).2 = 0 then Fin.last _ else 0, by split_ifs with h <;> simp [h, Ne.symm]⟩
    have hsum := (mem_simplexGrid.1 (hgrid s' hs')).2
    rw [sum_kuhnVertex, ← sum_kuhnVertex (flip c t).1.1 (flip c t).1.2 (flip c t).2] at hsum
    by_contra hcon
    exact hs (mem_simplexGrid.2 ⟨fun i => not_lt.1 fun h => hcon ⟨i, h⟩, hsum⟩)
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨v, σ⟩ := c
  refine ⟨i, ?_⟩
  rcases eq_or_ne t 0 with rfl | h0
  · simp only [flip, ↓reduceDIte] at hi
    exact eq_zero_of_flip_zero hc hi
  rcases eq_or_ne t (Fin.last _) with rfl | hl
  · simp only [flip, h0, ↓reduceDIte, kuhnVertex_zero] at hi
    exact eq_zero_of_flip_last hc hi
  · simp only [flip, h0, hl, ↓reduceDIte, kuhnVertex_mul_swap v σ h0 hl] at hi
    exact eq_zero_of_flip_swap hc h0 hl hi

/-! ### Doors -/

/-- A map from `Fin (m + 1)` to itself that is not injective has an even number of points whose
removal leaves exactly the values `1, …, m`: none, or the two points of its only collision. -/
private lemma even_card_filter_image_erase_eq {m : ℕ} {f : Fin (m + 1) → Fin (m + 1)}
    (hinj : ¬Function.Injective f) : Even #{t | (univ.erase t).image f = univ.erase 0} := by
  obtain ⟨a, b, hfab, hab⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    simpa [Function.Injective] using hinj
  -- removing a point of a colliding pair does not change the image
  have himg (x y : Fin (m + 1)) (hxy : x ≠ y) (hf : f x = f y) :
      (univ.erase x).image f = univ.image f := by
    refine (image_subset_image (erase_subset _ _)).antisymm fun z hz => ?_
    obtain ⟨w, -, rfl⟩ := mem_image.1 hz
    by_cases hw : w = x
    · subst hw
      exact mem_image.2 ⟨y, mem_erase.2 ⟨hxy.symm, mem_univ _⟩, hf.symm⟩
    · exact mem_image_of_mem f (mem_erase.2 ⟨hw, mem_univ _⟩)
  set D : Finset (Fin (m + 1)) := {t | (univ.erase t).image f = univ.erase 0}
  -- removing any other point leaves a collision, so fewer than `m` values
  have hD : D ⊆ {a, b} := fun t ht => by
    simp only [D, mem_filter, mem_univ, true_and] at ht
    by_contra htab
    simp only [mem_insert, mem_singleton, not_or] at htab
    have hcard := congrArg card ht
    rw [card_erase_of_mem (mem_univ _), ← card_erase_of_mem (mem_univ t)] at hcard
    exact hab (card_image_iff.1 hcard (by simp [Ne.symm htab.1]) (by simp [Ne.symm htab.2]) hfab)
  have habD : a ∈ D ↔ b ∈ D := by
    simp only [D, mem_filter, mem_univ, true_and, himg a b hab hfab, himg b a hab.symm hfab.symm]
  by_cases ha : a ∈ D
  · rw [Subset.antisymm hD (insert_subset ha (singleton_subset_iff.2 (habD.1 ha))), card_pair hab]
    exact even_two
  · rw [eq_empty_of_forall_notMem (s := D) fun x hx => by
      rcases mem_insert.1 (hD hx) with rfl | hx'
      · exact ha hx
      · exact ha (habD.2 (mem_singleton.1 hx' ▸ hx))]
    simp

/-- A map from `Fin (m + 1)` to itself has an odd number of points whose removal leaves exactly
the values `1, …, m` exactly when it is injective; it then has one, the point mapped to `0`. -/
private lemma odd_card_filter_image_erase_eq_iff {m : ℕ} (f : Fin (m + 1) → Fin (m + 1)) :
    Odd #{t | (univ.erase t).image f = univ.erase 0} ↔ Function.Injective f := by
  refine ⟨fun hodd => by_contra fun hinj =>
    Nat.not_odd_iff_even.2 (even_card_filter_image_erase_eq hinj) hodd, fun hinj => ?_⟩
  have hsurj := Finite.injective_iff_surjective.1 hinj
  obtain ⟨a, ha⟩ := hsurj 0
  rw [card_eq_one.2 ⟨a, ?_⟩]
  · exact odd_one
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton, image_erase hinj,
    image_univ_of_surjective hsurj, erase_inj _ (mem_univ _)]
  exact ⟨fun h => hinj (h.trans ha.symm), fun h => h ▸ ha⟩

/-- The face of the cell `c` opposite its vertex `t` is a door when it carries exactly the labels
`1, …, n`. -/
private abbrev IsDoor (lab : (Fin (n + 1) → ℤ) → Fin (n + 1))
    (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) (t : Fin (n + 1)) : Prop :=
  (univ.erase t).image (fun s => lab (kuhnVertex c.1 c.2 s)) = univ.erase 0

/-- A face is a door of the cell and of its flipped cell alike. -/
private lemma isDoor_flip_iff {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (c : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t : Fin (n + 2)) :
    IsDoor lab (flip c t).1 (flip c t).2 ↔ IsDoor lab c t := by
  have h (c' : (Fin (n + 2) → ℤ) × Equiv.Perm (Fin (n + 1))) (t' : Fin (n + 2)) :
      (univ.erase t').image (fun s => lab (kuhnVertex c'.1 c'.2 s)) =
        ((univ.erase t').image (kuhnVertex c'.1 c'.2)).image lab :=
    image_image.symm
  simp only [IsDoor, h, image_erase_flip]

/-- Counting doors cell by cell: the number of pairs of a cell and a door of it has the parity of
the number of fully labelled cells. -/
private lemma odd_card_doors_iff (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) :
    Odd #((kuhnCells n N ×ˢ univ).filter fun p => IsDoor lab p.1 p.2) ↔
      Odd #(fullyLabelledCells n N lab) := by
  rw [card_filter, sum_product, odd_sum_iff_odd_card_odd]
  simp only [← card_filter]
  exact iff_of_eq (congrArg (fun s => Odd #s) (filter_congr fun c _ =>
    odd_card_filter_image_erase_eq_iff fun s => lab (kuhnVertex c.1 c.2 s)))

/-! ### The facet `x₀ = 0` -/

/-- If the face opposite `t` lies on the facet `x₀ = 0`, then `t` is the last vertex and the last
step of the cell is `σ (Fin.last n) = 0`. -/
private lemma eq_last_of_forall_ne_eq_zero {v : Fin (n + 2) → ℤ} {σ : Equiv.Perm (Fin (n + 1))}
    (hc : (v, σ) ∈ kuhnCells (n + 1) N) {t : Fin (n + 2)}
    (h : ∀ s ≠ t, kuhnVertex v σ s 0 = 0) : t = Fin.last _ ∧ σ (Fin.last _) = 0 := by
  set p := σ⁻¹ 0
  have hp : σ p = 0 := by simp [p]
  have hstep : 1 ≤ kuhnVertex v σ p.succ 0 := by
    rw [kuhnVertex_succ', Pi.add_apply, hp, step_apply, ite_eq_left (Fin.castSucc_zero).symm,
      ite_eq_right (Fin.succ_ne_zero _).symm]
    have := (mem_simplexGrid.1 (mem_kuhnCells_iff_forall_mem.1 hc p.castSucc)).1 0
    dsimp only at this
    omega
  have hlast : 1 ≤ kuhnVertex v σ (Fin.last _) 0 :=
    hstep.trans (kuhnVertex_apply_le (Fin.le_last _) fun k _ _ h => Fin.succ_ne_zero _ h.symm)
  have ht : t = Fin.last _ := by_contra fun ht => by have := h _ (Ne.symm ht); omega
  refine ⟨ht, ?_⟩
  have hpl : p.succ = Fin.last _ := by_contra fun hpl => by have := h _ (ht ▸ hpl); omega
  rw [← Fin.succ_last, Fin.succ_inj] at hpl
  rw [← hpl, hp]

/-- The grid points on the facet `x₀ = 0` are the grid points of dimension one less. -/
private lemma cons_zero_mem_simplexGrid {y : Fin (n + 1) → ℤ} :
    (Fin.cons 0 y : Fin (n + 2) → ℤ) ∈ simplexGrid (n + 1) N ↔ y ∈ simplexGrid n N := by
  simp [mem_simplexGrid, Fin.sum_cons, Fin.forall_fin_succ]

/-- The labelling induced on the facet `x₀ = 0`, with labels shifted down by one. -/
private def lowerLabel (lab : (Fin (n + 2) → ℤ) → Fin (n + 2)) (y : Fin (n + 1) → ℤ) :
    Fin (n + 1) :=
  if h : lab (Fin.cons 0 y) = 0 then 0 else (lab (Fin.cons 0 y)).pred h

/-- On the facet `x₀ = 0` the induced label is the original label shifted down by one. -/
private lemma succ_lowerLabel {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (hlab : IsSpernerLabelling (n + 1) N lab) {y : Fin (n + 1) → ℤ} (hy : y ∈ simplexGrid n N) :
    (lowerLabel lab y).succ = lab (Fin.cons 0 y) := by
  have h : lab (Fin.cons 0 y) ≠ 0 := fun h => hlab _ (cons_zero_mem_simplexGrid.2 hy) (by simp [h])
  simp [lowerLabel, h]

/-- The labelling induced on the facet `x₀ = 0` is a Sperner labelling. -/
private lemma isSpernerLabelling_lowerLabel {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (hlab : IsSpernerLabelling (n + 1) N lab) : IsSpernerLabelling n N (lowerLabel lab) :=
  fun y hy => by
    have := hlab _ (cons_zero_mem_simplexGrid.2 hy)
    rwa [← succ_lowerLabel hlab hy, Fin.cons_succ] at this

/-- The permutation of `Fin (n + 1)` that takes the steps `τ` on the coordinates `1, …, n` and then
the step `0`. -/
private def extendPerm (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ) * finRotate (n + 1)

/-- The inverse of `extendPerm` on the permutations with `σ (Fin.last n) = 0`. -/
private def restrictPerm (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  (Equiv.Perm.decomposeFin (σ * (finRotate (n + 1))⁻¹)).2

/-- `restrictPerm` is a left inverse of `extendPerm`. -/
private lemma restrictPerm_extendPerm (τ : Equiv.Perm (Fin n)) :
    restrictPerm (extendPerm τ) = τ := by
  rw [restrictPerm, extendPerm, mul_inv_cancel_right, Equiv.apply_symm_apply]

/-- `restrictPerm` is a right inverse of `extendPerm` on the permutations with
`σ (Fin.last n) = 0`. -/
private lemma extendPerm_restrictPerm {σ : Equiv.Perm (Fin (n + 1))}
    (h : σ (Fin.last n) = 0) : extendPerm (restrictPerm σ) = σ := by
  have h0 : (Equiv.Perm.decomposeFin (σ * (finRotate (n + 1))⁻¹)).1 = 0 := by
    have := DFunLike.congr_fun
      (Equiv.Perm.decomposeFin.symm_apply_apply (σ * (finRotate (n + 1))⁻¹)) 0
    rw [← Prod.mk.eta (p := Equiv.Perm.decomposeFin _),
      Equiv.Perm.decomposeFin_symm_apply_zero] at this
    rw [this, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 finRotate_last.symm, h]
  rw [extendPerm, restrictPerm, ← h0, Prod.mk.eta, Equiv.symm_apply_apply, inv_mul_cancel_right]

/-- A step of the facet `x₀ = 0`, seen in the simplex. -/
private lemma step_succ (j : Fin n) :
    step j.succ = (Fin.cons 0 (step j) : Fin (n + 2) → ℤ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [step_apply, (Fin.succ_ne_zero _).symm]
  · simp [step_apply]

private lemma extendPerm_castSucc (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    extendPerm τ k.castSucc = (τ k).succ := by
  simp [extendPerm]

private lemma extendPerm_last (τ : Equiv.Perm (Fin n)) : extendPerm τ (Fin.last n) = 0 := by
  simp [extendPerm]

/-- The vertices of `(cons 0 u, extendPerm τ)` but the last are those of `(u, τ)`, on the
facet `x₀ = 0`. -/
private lemma kuhnVertex_cons_extendPerm_castSucc (u : Fin (n + 1) → ℤ) (τ : Equiv.Perm (Fin n))
    (s : Fin (n + 1)) :
    kuhnVertex (Fin.cons 0 u) (extendPerm τ) s.castSucc = Fin.cons 0 (kuhnVertex u τ s) := by
  induction s using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [← Fin.succ_castSucc, kuhnVertex_succ', ih, kuhnVertex_succ',
      extendPerm_castSucc, step_succ]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The last vertex of `(cons 0 u, extendPerm τ)` leaves the facet `x₀ = 0` by the step `0`. -/
private lemma kuhnVertex_cons_extendPerm_last (u : Fin (n + 1) → ℤ) (τ : Equiv.Perm (Fin n)) :
    kuhnVertex (Fin.cons 0 u) (extendPerm τ) (Fin.last _) =
      Fin.cons 0 (kuhnVertex u τ (Fin.last _)) + step 0 := by
  rw [← Fin.succ_last, kuhnVertex_succ', kuhnVertex_cons_extendPerm_castSucc,
    extendPerm_last]

/-! ### Sperner's lemma -/

/-- A door whose flipped cell leaves the grid lies on the facet `x₀ = 0`, opposite the last vertex
of a cell whose last step is `0`. -/
private lemma eq_last_of_isDoor_of_flip_notMem {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (hlab : IsSpernerLabelling (n + 1) N lab) {v : Fin (n + 2) → ℤ}
    {σ : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 2)} (hc : (v, σ) ∈ kuhnCells (n + 1) N)
    (hd : IsDoor lab (v, σ) t) (hf : (flip (v, σ) t).1 ∉ kuhnCells (n + 1) N) :
    t = Fin.last _ ∧ σ (Fin.last _) = 0 ∧ ∀ s ≠ t, kuhnVertex v σ s 0 = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_zero_of_flip_notMem hc hf
  -- a facet `xᵢ = 0` with `i ≠ 0` carries no label `i`, while a door carries it
  obtain rfl : i = 0 := by
    by_contra h
    have : i ∈ univ.erase 0 := mem_erase.2 ⟨h, mem_univ _⟩
    rw [← hd, mem_image] at this
    obtain ⟨s, hs, hls⟩ := this
    dsimp only at hls
    exact hlab _ (mem_kuhnCells_iff_forall_mem.1 hc s)
      (by rw [hls]; exact hi s (ne_of_mem_erase hs))
  exact ⟨(eq_last_of_forall_ne_eq_zero hc hi).1, (eq_last_of_forall_ne_eq_zero hc hi).2, hi⟩

section Boundary

variable {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)} (hlab : IsSpernerLabelling (n + 1) N lab)
  {u : Fin (n + 1) → ℤ} {τ : Equiv.Perm (Fin n)}
include hlab

/-- On a fully labelled cell of the facet, the vertex labelled `0` is off the facet `x₁ = 0`, and
so is the last vertex. -/
private lemma one_le_kuhnVertex_last_zero
    (hc : (u, τ) ∈ fullyLabelledCells n N (lowerLabel lab)) :
    1 ≤ kuhnVertex u τ (Fin.last _) 0 := by
  obtain ⟨hc, hinj⟩ := mem_fullyLabelledCells.1 hc
  have hy (s : Fin (n + 1)) : kuhnVertex u τ s ∈ simplexGrid n N :=
    mem_kuhnCells_iff_forall_mem.1 hc s
  obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.1 hinj 0
  dsimp only at hs
  have h1 := hlab _ (cons_zero_mem_simplexGrid.2 (hy s))
  rw [← succ_lowerLabel hlab (hy s), hs, Fin.cons_succ] at h1
  have h2 := (mem_simplexGrid.1 (hy s)).1 0
  have h3 := kuhnVertex_apply_le (v := u) (σ := τ) (i := 0) (Fin.le_last s)
    fun k _ _ h => Fin.succ_ne_zero _ h.symm
  omega

/-- A fully labelled cell `(u, τ)` of the facet `x₀ = 0` extends by one more vertex, off the
facet, to the cell `(cons 0 u, extendPerm τ)`. -/
private lemma cons_extendPerm_mem_kuhnCells
    (hc : (u, τ) ∈ fullyLabelledCells n N (lowerLabel lab)) :
    (Fin.cons 0 u, extendPerm τ) ∈ kuhnCells (n + 1) N := by
  have hlast := one_le_kuhnVertex_last_zero hlab hc
  have hy (s : Fin (n + 1)) : kuhnVertex u τ s ∈ simplexGrid n N :=
    mem_kuhnCells_iff_forall_mem.1 (mem_fullyLabelledCells.1 hc).1 s
  refine mem_kuhnCells.2 (and_comm.1 ⟨?_, fun t i => ?_⟩)
  · have := (mem_simplexGrid.1 (hy 0)).2
    rw [kuhnVertex_zero] at this
    simp [Fin.sum_cons, this]
  induction t using Fin.lastCases with
  | last =>
    rw [kuhnVertex_cons_extendPerm_last]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [step_apply]
    · have := (mem_simplexGrid.1 (hy (Fin.last _))).1 i
      have hne : i.succ ≠ (0 : Fin (n + 1)).castSucc := fun h =>
        Fin.succ_ne_zero i (h.trans Fin.castSucc_zero)
      rw [Pi.add_apply, Fin.cons_succ, step_apply, ite_eq_right hne]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right fun h => hi (Fin.succ_injective _ h)]
        omega
  | cast s =>
    rw [kuhnVertex_cons_extendPerm_castSucc]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using (mem_simplexGrid.1 (hy s)).1 i

/-- The face of `(cons 0 u, extendPerm τ)` on the facet `x₀ = 0` is a door when `(u, τ)` is fully
labelled. -/
private lemma isDoor_cons_extendPerm (hc : (u, τ) ∈ fullyLabelledCells n N (lowerLabel lab)) :
    IsDoor lab (Fin.cons 0 u, extendPerm τ) (Fin.last _) := by
  obtain ⟨hc, hinj⟩ := mem_fullyLabelledCells.1 hc
  have hy (s : Fin (n + 1)) : kuhnVertex u τ s ∈ simplexGrid n N :=
    mem_kuhnCells_iff_forall_mem.1 hc s
  ext z
  simp only [mem_image, mem_erase, mem_univ, and_true, ne_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hs
    rw [kuhnVertex_cons_extendPerm_castSucc, ← succ_lowerLabel hlab (hy s)]
    exact Fin.succ_ne_zero _
  · intro hz
    obtain ⟨w, rfl⟩ := Fin.exists_succ_eq.2 hz
    obtain ⟨s, rfl⟩ := Finite.injective_iff_surjective.1 hinj w
    refine ⟨s.castSucc, Fin.castSucc_ne_last s, ?_⟩
    rw [kuhnVertex_cons_extendPerm_castSucc, succ_lowerLabel hlab (hy s)]

/-- Conversely, a door opposite the last vertex of a cell `(v, σ)` with `v 0 = 0` and
`σ (Fin.last n) = 0` comes from a fully labelled cell of the facet `x₀ = 0`. -/
private lemma tail_restrictPerm_mem_fullyLabelledCells {v : Fin (n + 2) → ℤ}
    {σ : Equiv.Perm (Fin (n + 1))} (hc : (v, σ) ∈ kuhnCells (n + 1) N)
    (hd : IsDoor lab (v, σ) (Fin.last _)) (hσ : σ (Fin.last _) = 0) (hv : v 0 = 0) :
    (Fin.tail v, restrictPerm σ) ∈ fullyLabelledCells n N (lowerLabel lab) := by
  have hx (s : Fin (n + 1)) : kuhnVertex v σ s.castSucc =
      Fin.cons 0 (kuhnVertex (Fin.tail v) (restrictPerm σ) s) := by
    conv_lhs => rw [← Fin.cons_self_tail v, hv, ← extendPerm_restrictPerm hσ]
    exact kuhnVertex_cons_extendPerm_castSucc _ _ _
  have hy (s) : kuhnVertex (Fin.tail v) (restrictPerm σ) s ∈ simplexGrid n N :=
    cons_zero_mem_simplexGrid.1 (hx s ▸ mem_kuhnCells_iff_forall_mem.1 hc s.castSucc)
  refine mem_fullyLabelledCells.2 ⟨mem_kuhnCells_iff_forall_mem.2 hy, fun a b hab => ?_⟩
  -- a door carries `n + 1` labels on its `n + 1` vertices
  have hinj : Set.InjOn (fun s => lab (kuhnVertex v σ s))
      ((univ.erase (Fin.last (n + 1)) : Finset (Fin (n + 2))) : Set (Fin (n + 2))) := by
    have := congrArg card hd
    rw [card_erase_of_mem (mem_univ _), ← card_erase_of_mem (mem_univ (Fin.last (n + 1)))]
      at this
    exact card_image_iff.1 this
  have := congrArg Fin.succ hab
  dsimp only at this
  rw [succ_lowerLabel hlab (hy a), succ_lowerLabel hlab (hy b), ← hx, ← hx] at this
  exact Fin.castSucc_injective _ (hinj (by simp [Fin.castSucc_ne_last])
    (by simp [Fin.castSucc_ne_last]) this)

/-- The doors whose flipped cells leave the grid correspond to the fully labelled cells of the
facet `x₀ = 0`. -/
private lemma card_filter_isDoor_filter_flip_notMem :
    #(((kuhnCells (n + 1) N ×ˢ univ).filter fun p => IsDoor lab p.1 p.2).filter
        fun p => (flip p.1 p.2).1 ∉ kuhnCells (n + 1) N) =
      #(fullyLabelledCells n N (lowerLabel lab)) := by
  symm
  refine card_nbij' (fun c => ((Fin.cons 0 c.1, extendPerm c.2), Fin.last _))
    (fun p => (Fin.tail p.1.1, restrictPerm p.1.2)) (fun c hc => ?_) (fun p hp => ?_)
    (fun c _ => by simp [restrictPerm_extendPerm]) (fun p hp => ?_)
  · have hc := mem_coe.1 hc
    simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true]
    refine ⟨⟨cons_extendPerm_mem_kuhnCells hlab hc, isDoor_cons_extendPerm hlab hc⟩, fun hf => ?_⟩
    -- the flipped cell has the base point `cons 0 c.1 - step 0`, with a coordinate `-1`
    have := (mem_simplexGrid.1 (mem_kuhnCells_iff_forall_mem.1 hf 0)).1 0
    simp [flip, Fin.last_pos.ne', extendPerm_last, step_apply] at this
  all_goals
    obtain ⟨⟨v, σ⟩, t⟩ := p
    simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨⟨hc, hd⟩, hf⟩ := hp
    obtain ⟨rfl, hσ, h0⟩ := eq_last_of_isDoor_of_flip_notMem hlab hc hd hf
    have hv := h0 0 Fin.last_pos.ne
    rw [kuhnVertex_zero] at hv
  · exact mem_coe.2 (tail_restrictPerm_mem_fullyLabelledCells hlab hc hd hσ hv)
  · simp only [extendPerm_restrictPerm hσ, Prod.mk.injEq, and_true]
    rw [← hv, Fin.cons_self_tail]

end Boundary

/-- The induction step of Sperner's lemma. -/
private lemma odd_card_fullyLabelledCells_succ {lab : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (hlab : IsSpernerLabelling (n + 1) N lab)
    (ih : Odd #(fullyLabelledCells n N (lowerLabel lab))) :
    Odd #(fullyLabelledCells (n + 1) N lab) := by
  set P := (kuhnCells (n + 1) N ×ˢ univ).filter fun p => IsDoor lab p.1 p.2
  -- flipping pairs up the doors whose flipped cells stay in the grid
  have heven : Even #(P.filter fun p => (flip p.1 p.2).1 ∈ kuhnCells (n + 1) N) := by
    have h := sum_involution (s := P.filter fun p => (flip p.1 p.2).1 ∈ kuhnCells (n + 1) N)
      (f := fun _ => (1 : ZMod 2)) (fun p _ => flip p.1 p.2) (fun _ _ => rfl)
      (fun p _ _ => flip_ne p.1 p.2) (fun p hp => ?_) (fun p _ => flip_flip p.1 p.2)
    · rw [sum_const, nsmul_eq_mul, mul_one] at h
      exact (ZMod.natCast_eq_zero_iff_even).1 h
    · simp only [P, mem_filter, mem_product, mem_univ, and_true] at hp ⊢
      exact ⟨⟨hp.2, (isDoor_flip_iff _ _).2 hp.1.2⟩, by rw [flip_flip]; exact hp.1.1⟩
  rw [← odd_card_doors_iff, ← card_filter_add_card_filter_not (s := P)
    (fun p => (flip p.1 p.2).1 ∈ kuhnCells (n + 1) N), card_filter_isDoor_filter_flip_notMem hlab]
  exact heven.add_odd ih

/-- **Sperner's lemma** on the staircase subdivision: for every Sperner labelling of the grid
`simplexGrid n N`, the number of fully labelled cells of the staircase subdivision is odd. In
particular a fully labelled cell exists. -/
theorem odd_card_fullyLabelledCells {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
    (hlab : IsSpernerLabelling n N lab) : Odd #(fullyLabelledCells n N lab) := by
  induction n with
  | zero =>
    -- the only cell is the point `(N)`, and it is fully labelled
    rw [card_eq_one.2 ⟨(fun _ => (N : ℤ), 1), ?_⟩]
    · exact odd_one
    ext ⟨v, σ⟩
    obtain rfl := Subsingleton.elim σ 1
    rw [mem_fullyLabelledCells, mem_kuhnCells_iff_forall_mem, mem_singleton, Prod.mk.injEq]
    have h0 (t : Fin 1) : t = 0 := Subsingleton.elim t 0
    constructor
    · rintro ⟨h, -⟩
      have := mem_simplexGrid.1 (h 0)
      rw [kuhnVertex_zero, Fin.sum_univ_one] at this
      exact ⟨funext fun i => by rw [h0 i]; exact this.2, rfl⟩
    · rintro ⟨rfl, -⟩
      refine ⟨fun t => ?_, fun a b _ => (h0 a).trans (h0 b).symm⟩
      rw [h0 t, kuhnVertex_zero, mem_simplexGrid]
      simp
  | succ n ih =>
    exact odd_card_fullyLabelledCells_succ hlab (ih (isSpernerLabelling_lowerLabel hlab))

end TauCeti.TopologicalCombinatorics
