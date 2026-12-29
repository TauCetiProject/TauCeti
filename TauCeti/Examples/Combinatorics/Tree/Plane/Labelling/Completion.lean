/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Labelling.Completion.Count

/-!
# Examples of completions of a revealed part of a labelled tree

Take labelled trees with two edges and positive labels whose root has the label `1`, and reveal that
the first step goes to a child with the label `1`. One edge remains to be explored. It is attached
to the root or to this child, and in both cases its other end has the label `1` or `2`. So there are
four completions. The same count holds when the last step is revealed instead.
-/

public section

open Finset

namespace TauCeti.Examples.Completion

/-- The distributions of one edge among two vertices. -/
theorem piAntidiag_one :
    (univ : Finset (Fin 2)).piAntidiag 1 = {![1, 0], ![0, 1]} := by
  ext m
  simp only [mem_piAntidiag, Fin.sum_univ_two, mem_insert, mem_singleton, funext_iff,
    Fin.forall_fin_two]
  simp
  omega

/-- The sum in the count of the completions, when one edge remains and the revealed vertex is a
child of the root with the label `1`. -/
theorem sum_completions (x : LabelledTree 2) {k : ℕ} (hk : x.visit k = (1, 0)) :
    ∑ m ∈ (univ : Finset (Fin 2)).piAntidiag 1, ∏ j : Fin 2,
      positiveLabelCount (((1 : ℕ) : ℤ) + x.ancestorLabel k j).toNat (m j) = 4 := by
  have h₁ : x.ancestorLabel k 1 = 0 := by rw [x.ancestorLabel_of_le (by rw [hk]), hk]
  have h₂ : positiveLabelCount 1 0 = 1 := positiveLabelCount_succ_zero 0
  have h₃ : positiveLabelCount 1 1 = 2 := by simp [positiveLabelCount_succ_succ 0 0]
  rw [piAntidiag_one, sum_pair (by simp)]
  simp [h₁, h₂, h₃]

-- The first step goes to a child with the label `1`: there are four completions.
example {x : LabelledTree 2} (hx : x ∈ LabelledTree.positive 2 1) (h : x.visit 1 = (1, 0)) :
    (LabelledTree.positive 2 1 ∩ LabelledTree.visitAtom 0 1 x).ncard = 4 := by
  rw [LabelledTree.ncard_positive_inter_visitAtom_zero hx (h := 1) (r := 1) (by rw [h]) rfl]
  exact sum_completions x h

-- The last step comes from a child with the label `1`: there are four completions.
example {x : LabelledTree 2} (hx : x ∈ LabelledTree.positive 2 1) (h : x.visit 3 = (1, 0)) :
    (LabelledTree.positive 2 1 ∩ LabelledTree.visitAtom 3 (2 * 2) x).ncard = 4 := by
  rw [LabelledTree.ncard_positive_inter_visitAtom_two_mul hx (h := 1) (r := 1) (by decide)
    (by rw [h]) rfl]
  exact sum_completions x h

end TauCeti.Examples.Completion
