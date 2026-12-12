/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Derivability
public import TauCeti.Logic.Modal.System

/-!
# Two axiomatizations of S5

In KT5, the dual form of T followed by 5 gives B. Applying B to a boxed formula
and then using the dual of 5 under a box gives 4. Conversely, in KB4 we apply B
to a diamond formula and use the dual of 4 under a box to obtain 5.
Thus KT5 and KTB4 prove the same formulas, independently of completeness.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Propositions 3.27, 3.28 and 3.30.
-/

public section

namespace TauCeti.Modal

open Formula

variable {α : Type*} (φ : Formula α)

/-- The dual of T says that actuality implies possibility. -/
theorem proves_imp_dia : Proves axT (imp φ φ.dia) := by
  have h : Proves axT (imp (box φ.neg) φ.neg) := .ax (by simp)
  rw [dia_def]
  exact (Proves.imp_neg_neg φ).imp_trans h.contrapose

/-- The dual of 4 collapses two successive diamonds to one. -/
theorem proves_dia_dia_imp_dia : Proves ax4 (imp φ.dia.dia φ.dia) := by
  have h : Proves ax4 (imp (box φ.neg) (box (box φ.neg))) := .ax (by simp)
  simp only [dia_def]
  exact (h.imp_trans (Proves.imp_neg_neg _).box_imp_box).contrapose

/-- The dual of 5 says that possible necessity implies necessity. -/
theorem proves_dia_box_imp_box : Proves ax5 (imp (box φ).dia (box φ)) := by
  have h : Proves ax5 (imp φ.neg.dia (box φ.neg.dia)) := .ax (by simp)
  have hd : Proves ax5 (imp (box φ.neg.neg).dia (box φ.neg.neg)) := by
    simp only [dia_def] at h ⊢
    exact h.contrapose.imp_trans (.neg_neg_imp _)
  exact ((Proves.imp_neg_neg φ).box_imp_box.dia_imp_dia.imp_trans hd).imp_trans
    (Proves.neg_neg_imp φ).box_imp_box

/-- KT5 proves every instance of B. -/
theorem proves_axB_of_axT_union_ax5 : Proves (axT ∪ ax5) (imp φ (box φ.dia)) :=
  ((proves_imp_dia φ).mono Set.subset_union_left).imp_trans (.ax (by simp))

/-- KT5 proves every instance of 4. -/
theorem proves_ax4_of_axT_union_ax5 : Proves (axT ∪ ax5) (imp (box φ) (box (box φ))) :=
  (proves_axB_of_axT_union_ax5 (box φ)).imp_trans
    ((proves_dia_box_imp_box φ).mono Set.subset_union_right).box_imp_box

/-- KB4 proves every instance of 5, without using T. -/
theorem proves_ax5_of_axB_union_ax4 : Proves (axB ∪ ax4) (imp φ.dia (box φ.dia)) := by
  have h : Proves (axB ∪ ax4) (imp φ.dia (box φ.dia.dia)) := .ax (by simp)
  exact h.imp_trans ((proves_dia_dia_imp_dia φ).mono Set.subset_union_right).box_imp_box

/-- The presentations KT5 and KTB4 of S5 prove the same formulas. -/
theorem proves_axT_union_ax5_iff :
    Proves (axT ∪ ax5) φ ↔ Proves (axT ∪ axB ∪ ax4) φ := by
  constructor <;> intro h <;> apply h.of_axioms
  · rintro ψ (hT | h5)
    · exact .ax (Or.inl (Or.inl hT))
    obtain ⟨χ, rfl⟩ := mem_ax5.mp h5
    exact (proves_ax5_of_axB_union_ax4 χ).mono
      (Set.union_subset_union_left _ Set.subset_union_right)
  · rintro ψ ((hT | hB) | h4)
    · exact .ax (Or.inl hT)
    · obtain ⟨χ, rfl⟩ := mem_axB.mp hB
      exact proves_axB_of_axT_union_ax5 χ
    · obtain ⟨χ, rfl⟩ := mem_ax4.mp h4
      exact proves_ax4_of_axT_union_ax5 χ

end TauCeti.Modal
