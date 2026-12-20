/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Grading.Parity
public import TauCeti.KnotTheory.Grid.Mirror
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The gradings of the mirror image

Reflecting a grid diagram `G` of size `n` in a vertical axis (`GridDiagram.mirror`), together
with its grid states (`GridState.mirror`), negates both Maslov gradings and the Alexander grading
up to a shift:

`M_O(x.mirror) = 1 - n - M_O(x)`, `M_X(x.mirror) = 1 - n - M_X(x)`,
`A(x.mirror) = 1 - n - A(x)`,

the gradings on the left being those of `G.mirror`. Since the reflection also reverses the
differential (`TauCeti.KnotTheory.Grid.Differential.Mirror`), the bigraded fully blocked complex
of the mirror image is the dual of the original complex, with bidegrees `(m, a)` turned into
`(1 - n - m, 1 - n - a)`. This is the grading half of Ozsváth--Stipsicz--Szabó, Section 7.1.

The proof is a count over pairs of columns. The `O`-Maslov grading is
`M_O(x) = I(x, x) - (I(x, O) + I(O, x)) + I(O, O) + 1`, with the pairing of a state against the
markings taken at the centres of the marking squares (`GridDiagram.maslovOℤ_eq_card`). For two
columns, reflecting reverses the order of the two columns, so each pair counted by `I(x, x)` or
by `I(O, O)` is counted for exactly one of `G` and `G.mirror`; and each pair of a grid point and a
marking is counted exactly once between the two pairings. The only exception is column `0` of the
grid states: the reflection fixes its column line, so its pairs are counted twice or not at all.
Adding up, `M_O(x.mirror) + M_O(x) = 1 - n` whatever the state and the markings.

## Main results

* `TauCeti.GridDiagram.maslovOℤ_mirror`, `TauCeti.GridDiagram.maslovXℤ_mirror`: the reflection
  turns the integer Maslov gradings `m` into `1 - n - m`.
* `TauCeti.GridDiagram.alexanderTwoℤ_mirror`, `TauCeti.GridDiagram.alexander_mirror`: it turns
  the Alexander grading `a` into `1 - n - a`.
* `TauCeti.GridDiagram.componentCount_mirror`: the reflection preserves the number of components.
* `TauCeti.OddComponentGridDiagram.bidegree_mirror`: it turns the `(O-Maslov, Alexander)` bidegree
  `(m, a)` into `(1 - n - m, 1 - n - a)`.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Sections 4.3 and 7.1.
-/

public section

namespace TauCeti

open Finset

namespace GridState

variable {n : ℕ}

/-- A grid state is a bijection from columns to rows, so the pairs of columns whose rows are in
increasing order are as many as the pairs of rows in increasing order. -/
private theorem sum_rows_eq_sum_lt (x : GridState n) :
    ∑ p : Fin n × Fin n, (if x p.1 < x p.2 then (1 : ℤ) else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then 1 else 0 :=
  Fintype.sum_equiv (x.toPerm.prodCongr x.toPerm) _ _ fun _ => rfl

/-- Pairs `c < d` of columns whose rows in a state are in increasing order, once with the
columns reflected: each pair of distinct nonzero columns is counted exactly once, and the pairs
involving column `0` are counted twice or not at all. -/
private theorem card_lt_mirror_add_card_lt [NeZero n] (x : GridState n) :
    ((#{p : Fin n × Fin n | p.1 < p.2 ∧ x.mirror p.1 < x.mirror p.2} : ℕ) : ℤ) +
        #{p : Fin n × Fin n | p.1 < p.2 ∧ x p.1 < x p.2} =
      #{p : Fin n × Fin n | p.1 < p.2} + #{d | x 0 < x d} - #{c | x c < x 0} := by
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (finRotate n)
  have hσ (c : Fin n) : σ c = finRotate n c.rev := rfl
  have hmirror : ∑ p : Fin n × Fin n,
      (if p.1 < p.2 ∧ x.mirror p.1 < x.mirror p.2 then (1 : ℤ) else 0) =
        ∑ p : Fin n × Fin n,
          if finRotate n p.1.rev < finRotate n p.2.rev ∧ x p.1 < x p.2 then 1 else 0 :=
    (Fintype.sum_equiv (σ.prodCongr σ) _ _ fun p => by
      simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hσ,
        mirror_apply_finRotate_rev]).symm
  have hpoint (p : Fin n × Fin n) :
      ((if finRotate n p.1.rev < finRotate n p.2.rev ∧ x p.1 < x p.2 then 1 else 0 : ℤ) +
          if p.1 < p.2 ∧ x p.1 < x p.2 then 1 else 0) =
        (if x p.1 < x p.2 then 1 else 0) + (if p.1 = 0 ∧ x p.1 < x p.2 then 1 else 0) -
          if p.2 = 0 ∧ x p.1 < x p.2 then 1 else 0 := by
    obtain ⟨c, d⟩ := p
    rcases eq_or_ne c d with rfl | hcd
    · simp
    · have hval := Fin.val_ne_of_ne hcd
      have := c.isLt
      have := d.isLt
      simp only [Fin.lt_def, Fin.coe_finRotate_rev, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
  have hleft : ∑ p : Fin n × Fin n, (if p.1 = 0 ∧ x p.1 < x p.2 then (1 : ℤ) else 0) =
      ∑ d, if x 0 < x d then 1 else 0 := by
    simp only [Fintype.sum_prod_type, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, ite_true]
  have hright : ∑ p : Fin n × Fin n, (if p.2 = 0 ∧ x p.1 < x p.2 then (1 : ℤ) else 0) =
      ∑ c, if x c < x 0 then 1 else 0 := by
    simp only [Fintype.sum_prod_type_right, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, ite_true]
  simp only [natCast_card_filter]
  rw [hmirror, ← sum_add_distrib, sum_congr rfl fun p _ => hpoint p, sum_sub_distrib,
    sum_add_distrib, sum_rows_eq_sum_lt x, hleft, hright]

/-- Pairs `c < d` of columns whose rows in a state are in increasing order, once with the
columns reversed: each pair of distinct columns is counted exactly once. -/
private theorem card_lt_rev_add_card_lt (m m' : GridState n) (hm : ∀ c, m' c = m c.rev) :
    ((#{p : Fin n × Fin n | p.1 < p.2 ∧ m' p.1 < m' p.2} : ℕ) : ℤ) +
        #{p : Fin n × Fin n | p.1 < p.2 ∧ m p.1 < m p.2} =
      #{p : Fin n × Fin n | p.1 < p.2} := by
  have hrev : ∑ p : Fin n × Fin n, (if p.1 < p.2 ∧ m' p.1 < m' p.2 then (1 : ℤ) else 0) =
      ∑ p : Fin n × Fin n, if p.1.rev < p.2.rev ∧ m p.1 < m p.2 then 1 else 0 :=
    (Fintype.sum_equiv (Fin.revPerm.prodCongr Fin.revPerm) _ _ fun p => by
      simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Fin.revPerm_apply, hm,
        Fin.rev_rev]).symm
  have hpoint (p : Fin n × Fin n) :
      ((if p.1.rev < p.2.rev ∧ m p.1 < m p.2 then 1 else 0 : ℤ) +
          if p.1 < p.2 ∧ m p.1 < m p.2 then 1 else 0) = if m p.1 < m p.2 then 1 else 0 := by
    obtain ⟨c, d⟩ := p
    rcases eq_or_ne c d with rfl | hcd
    · simp
    · have hval := Fin.val_ne_of_ne hcd
      have := c.isLt
      have := d.isLt
      simp only [Fin.lt_def, Fin.val_rev]
      split_ifs <;> omega
  simp only [natCast_card_filter]
  rw [hrev, ← sum_add_distrib, sum_congr rfl fun p _ => hpoint p, sum_rows_eq_sum_lt m]

/-- The pairings of a grid state against a marking state taken at the centres of the marking
squares, once with the columns reflected: each pair of a column `c ≠ 0` and a marking column is
counted exactly once, and the pairs of column `0` with a marking weakly north of its point are
counted twice. -/
private theorem card_center_mirror_add_card_center [NeZero n] (x m m' : GridState n)
    (hm : ∀ c, m' c = m c.rev) :
    ((#{p : Fin n × Fin n | p.1 ≤ p.2 ∧ x.mirror p.1 ≤ m' p.2} : ℕ) : ℤ) +
          #{p : Fin n × Fin n | p.1 < p.2 ∧ m' p.1 < x.mirror p.2} +
        (#{p : Fin n × Fin n | p.1 ≤ p.2 ∧ x p.1 ≤ m p.2} +
          #{p : Fin n × Fin n | p.1 < p.2 ∧ m p.1 < x p.2}) =
      n * n - n + 2 * #{d | x 0 ≤ m d} := by
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (finRotate n)
  have hσ (c : Fin n) : σ c = finRotate n c.rev := rfl
  have h₁ : ∑ p : Fin n × Fin n,
      (if p.1 ≤ p.2 ∧ x.mirror p.1 ≤ m' p.2 then (1 : ℤ) else 0) =
        ∑ p : Fin n × Fin n, if finRotate n p.1.rev ≤ p.2.rev ∧ x p.1 ≤ m p.2 then 1 else 0 :=
    (Fintype.sum_equiv (σ.prodCongr Fin.revPerm) _ _ fun p => by
      simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hσ, Fin.revPerm_apply,
        mirror_apply_finRotate_rev, hm, Fin.rev_rev]).symm
  have h₂ : ∑ p : Fin n × Fin n,
      (if p.1 < p.2 ∧ m' p.1 < x.mirror p.2 then (1 : ℤ) else 0) =
        ∑ p : Fin n × Fin n, if p.2.rev < finRotate n p.1.rev ∧ m p.2 < x p.1 then 1 else 0 :=
    (Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr σ)) _ _ fun p => by
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map_fst,
        Prod.map_snd, Prod.fst_swap, Prod.snd_swap, hσ, Fin.revPerm_apply,
        mirror_apply_finRotate_rev, hm, Fin.rev_rev]).symm
  have h₃ : ∑ p : Fin n × Fin n, (if p.2 < p.1 ∧ m p.2 < x p.1 then (1 : ℤ) else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ m p.1 < x p.2 then 1 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  have hpoint (p : Fin n × Fin n) :
      ((if finRotate n p.1.rev ≤ p.2.rev ∧ x p.1 ≤ m p.2 then 1 else 0 : ℤ) +
          (if p.2.rev < finRotate n p.1.rev ∧ m p.2 < x p.1 then 1 else 0) +
        ((if p.1 ≤ p.2 ∧ x p.1 ≤ m p.2 then 1 else 0) +
          if p.2 < p.1 ∧ m p.2 < x p.1 then 1 else 0)) =
        1 - (if p.1 = 0 then 1 else 0) + 2 * if p.1 = 0 ∧ x p.1 ≤ m p.2 then 1 else 0 := by
    obtain ⟨c, d⟩ := p
    have := c.isLt
    have := d.isLt
    simp only [Fin.lt_def, Fin.le_def, Fin.coe_finRotate_rev, Fin.val_rev, Fin.ext_iff,
      Fin.val_zero]
    split_ifs <;> omega
  have hzero : ∑ p : Fin n × Fin n, (if p.1 = 0 then (1 : ℤ) else 0) = n := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single 0 fun c hc => by simp [hc]]
    simp
  have hleft : ∑ p : Fin n × Fin n, (if p.1 = 0 ∧ x p.1 ≤ m p.2 then (1 : ℤ) else 0) =
      ∑ d, if x 0 ≤ m d then 1 else 0 := by
    simp only [Fintype.sum_prod_type, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, ite_true]
  simp only [natCast_card_filter]
  rw [h₁, h₂, ← h₃, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    sum_congr rfl fun p _ => hpoint p, sum_add_distrib, sum_sub_distrib, ← mul_sum, hzero,
    hleft]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The integer Maslov grading of a state against a marking state, written as column counts,
is turned from `M` into `1 - n - M` by reflecting the state and reversing the marking columns. -/
private theorem maslov_card_mirror_add [NeZero n] (x m m' : GridState n)
    (hm : ∀ c, m' c = m c.rev) :
    (((#{p : Fin n × Fin n | p.1 < p.2 ∧ x.mirror p.1 < x.mirror p.2} : ℕ) : ℤ)
        - ((#{p : Fin n × Fin n | p.1 ≤ p.2 ∧ x.mirror p.1 ≤ m' p.2} : ℕ)
          + (#{p : Fin n × Fin n | p.1 < p.2 ∧ m' p.1 < x.mirror p.2} : ℕ))
        + (#{p : Fin n × Fin n | p.1 < p.2 ∧ m' p.1 < m' p.2} : ℕ) + 1) +
      (((#{p : Fin n × Fin n | p.1 < p.2 ∧ x p.1 < x p.2} : ℕ) : ℤ)
        - ((#{p : Fin n × Fin n | p.1 ≤ p.2 ∧ x p.1 ≤ m p.2} : ℕ)
          + (#{p : Fin n × Fin n | p.1 < p.2 ∧ m p.1 < x p.2} : ℕ))
        + (#{p : Fin n × Fin n | p.1 < p.2 ∧ m p.1 < m p.2} : ℕ) + 1) = 1 - n := by
  have hA := card_lt_mirror_add_card_lt x
  have hB := card_center_mirror_add_card_center x m m' hm
  have hC := card_lt_rev_add_card_lt m m' hm
  have hP : 2 * (#{p : Fin n × Fin n | p.1 < p.2} : ℤ) = n * n - n := by
    have h := Nat.two_mul_choose_two n
    have : 1 ≤ n := NeZero.one_le
    rw [Fintype.card_product_filter_lt, Fintype.card_fin]
    zify [this] at h
    linarith
  have hgt : (#{d | x 0 < x d} : ℤ) = n - 1 - x 0 := by
    rw [card_equiv x.toPerm (t := {r | x 0 < r}) fun _ => by simp, filter_lt_eq_Ioi, Fin.card_Ioi]
    have := (x 0).isLt
    omega
  have hlt : (#{c | x c < x 0} : ℤ) = x 0 := by
    rw [card_equiv x.toPerm (t := {r | r < x 0}) fun _ => by simp, filter_gt_eq_Iio,
      Fin.card_Iio]
  have hge : (#{d | x 0 ≤ m d} : ℤ) = n - x 0 := by
    rw [card_equiv m.toPerm (t := {r | x 0 ≤ r}) fun _ => by simp, filter_le_eq_Ici, Fin.card_Ici]
    have := (x 0).isLt
    omega
  linear_combination hA - hB + hC + hP + hgt - hlt - 2 * hge

end GridState

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The reflection turns the integer `O`-Maslov grading `m` of a grid state into `1 - n - m`.
For `n = 0` both gradings are `1`, so the grid must be nonempty. -/
theorem maslovOℤ_mirror [NeZero n] (x : GridState n) :
    G.mirror.maslovOℤ x.mirror = 1 - n - G.maslovOℤ x := by
  have h := GridState.maslov_card_mirror_add x G.O G.mirror.O G.mirror_O_apply
  rw [← maslovOℤ_eq_card, ← maslovOℤ_eq_card] at h
  linarith

/-- The reflection turns the integer `X`-Maslov grading `m` of a grid state into `1 - n - m`. -/
theorem maslovXℤ_mirror [NeZero n] (x : GridState n) :
    G.mirror.maslovXℤ x.mirror = 1 - n - G.maslovXℤ x := by
  have h := GridState.maslov_card_mirror_add x G.X G.mirror.X G.mirror_X_apply
  rw [← maslovXℤ_eq_card, ← maslovXℤ_eq_card] at h
  linarith

/-- The reflection turns the `O`-Maslov grading `m` of a grid state into `1 - n - m`. -/
theorem maslovO_mirror [NeZero n] (x : GridState n) :
    G.mirror.maslovO x.mirror = 1 - n - G.maslovO x := by
  rw [maslovO_eq_intCast, maslovO_eq_intCast, maslovOℤ_mirror]
  push_cast
  ring

/-- The reflection turns the `X`-Maslov grading `m` of a grid state into `1 - n - m`. -/
theorem maslovX_mirror [NeZero n] (x : GridState n) :
    G.mirror.maslovX x.mirror = 1 - n - G.maslovX x := by
  rw [maslovX_eq_intCast, maslovX_eq_intCast, maslovXℤ_mirror]
  push_cast
  ring

/-- The reflection turns twice the Alexander grading `2a` of a grid state into
`2 (1 - n - a)`. -/
theorem alexanderTwoℤ_mirror [NeZero n] (x : GridState n) :
    G.mirror.alexanderTwoℤ x.mirror = -G.alexanderTwoℤ x - 2 * ((n : ℤ) - 1) := by
  rw [alexanderTwoℤ_def, alexanderTwoℤ_def, maslovOℤ_mirror, maslovXℤ_mirror]
  ring

/-- The reflection turns the Alexander grading `a` of a grid state into `1 - n - a`. -/
theorem alexander_mirror [NeZero n] (x : GridState n) :
    G.mirror.alexander x.mirror = 1 - n - G.alexander x := by
  have h := G.mirror.two_mul_alexander_eq_intCast x.mirror
  have h' := G.two_mul_alexander_eq_intCast x
  rw [alexanderTwoℤ_mirror] at h
  push_cast at h h'
  linarith

/-- The reflection preserves the number of link components of a grid diagram. -/
@[simp]
theorem componentCount_mirror : G.mirror.componentCount = G.componentCount := by
  rw [mirror_def, componentCount_relabelColumns]

/-- The reflection of a grid diagram presents a knot exactly when the diagram does. -/
@[simp]
theorem isKnot_mirror : G.mirror.IsKnot ↔ G.IsKnot := by
  rw [isKnot_def, isKnot_def, componentCount_mirror]

end GridDiagram

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

/-- The reflection of a grid diagram with an odd number of components. -/
abbrev mirror : OddComponentGridDiagram n :=
  ⟨G.val.mirror, by rw [GridDiagram.componentCount_mirror]; exact G.property⟩

/-- The underlying diagram of the reflection is the reflected underlying diagram. -/
@[simp]
theorem val_mirror : G.mirror.val = G.val.mirror :=
  (rfl)

/-- The reflection is an involution on diagrams with an odd number of components. -/
@[simp]
theorem mirror_mirror : G.mirror.mirror = G :=
  Subtype.ext G.val.mirror_mirror

/-- The reflection turns the integer Alexander grading `a` of a grid state into `1 - n - a`. -/
@[simp]
theorem alexanderℤ_mirror [NeZero n] (x : GridState n) :
    G.mirror.alexanderℤ x.mirror = 1 - n - G.alexanderℤ x := by
  have h := G.mirror.two_mul_alexanderℤ x.mirror
  rw [val_mirror, GridDiagram.alexanderTwoℤ_mirror, ← G.two_mul_alexanderℤ x] at h
  omega

/-- The reflection turns the `(O-Maslov, Alexander)` bidegree `(m, a)` of a grid state into
`(1 - n - m, 1 - n - a)`. -/
theorem bidegree_mirror [NeZero n] (x : GridState n) :
    G.mirror.bidegree x.mirror = (1 - n - (G.bidegree x).1, 1 - n - (G.bidegree x).2) := by
  refine Prod.ext ?_ ?_
  · rw [bidegree_fst, bidegree_fst, val_mirror, GridDiagram.maslovOℤ_mirror]
  · rw [bidegree_snd, bidegree_snd, alexanderℤ_mirror]

end OddComponentGridDiagram

end TauCeti
