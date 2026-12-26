/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.Hall.Number
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Quotient

/-!
# Hall coefficients for elementary abelian subgroups

The Hall coefficient with subgroup type `(1^m)` is positive exactly for vertical strips
of size `m`. The quotient criterion and the construction of a surjection for each strip
are proved in `TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Quotient`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter II, §4.
-/

public section

namespace TauCeti

open YoungDiagram FinAbPGroupClass

variable {p : ℕ}

/-- **Support of Hall coefficients with elementary subgroup.** A subgroup of type `(1^m)`
and cotype `B` occurs in type `A` exactly when `A / B` is a vertical strip of size `m`. -/
theorem hallCoeff_columnClass_pos_iff (hp : p.Prime) (A B : FinAbPGroupClass) (m : ℕ) :
    0 < hallCoeff p A B (columnClass m) ↔
      (ofPartition A.2).IsVerticalStrip (ofPartition B.2) ∧ A.1 = B.1 + m := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h
    have ho := fst_eq_add_of_hallCoeff_ne_zero hp.one_lt h.ne'
    rw [fst_columnClass] at ho
    rw [hallCoeff_def, hallNumber_def] at h
    obtain ⟨R, ⟨e⟩, hR⟩ := (Nat.card_ne_zero.mp h.ne').1
    have hk := ((nonempty_addEquiv_toGroup_columnClass_iff hp m).mp hR).2
    refine ⟨isVerticalStrip_of_quotient hp.one_lt e ?_, ho⟩
    intro x hx
    exact AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Subtype.val (hk ⟨x, hx⟩))
  · rintro ⟨h, hm⟩
    rw [hallCoeff_def, hallNumber_def, Nat.card_pos_iff, and_iff_left (by infer_instance)]
    obtain ⟨f, hf, hk⟩ := exists_surjective_of_isVerticalStrip p h
    refine ⟨f.ker, ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hf⟩,
      (nonempty_addEquiv_toGroup_columnClass_iff hp m).mpr ⟨?_, ?_⟩⟩
    · have hc := AddSubgroup.card_ker_mul_card_of_surjective hf
      rw [card_toGroup, card_toGroup, congrArg (p ^ ·) hm, pow_add, mul_comm] at hc
      exact mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hc
    · exact fun x ↦ Subtype.ext (hk x x.property)

end TauCeti
