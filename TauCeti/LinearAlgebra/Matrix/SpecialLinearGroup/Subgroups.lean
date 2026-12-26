/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Quasisimple
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Normal subgroups of the special linear group over a field

A perfect special linear group of degree at least two is quasisimple by simplicity of
its projective quotient. Thus every proper normal subgroup is central.

In degree two, the only possibilities inside the special linear group are the trivial
subgroup, the centre and the whole group. For fields with at least four elements, use
`Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard` for the perfectness hypothesis.
-/

public section

open Matrix Subgroup
open scoped MatrixGroups

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

namespace Matrix.SpecialLinearGroup

/-- Perfect special linear groups of degree at least two are quasisimple. -/
theorem isQuasisimple_of_commutator_eq_top [Nontrivial ι]
    (h : commutator (SpecialLinearGroup ι F) = ⊤) :
    TauCeti.IsQuasisimple (SpecialLinearGroup ι F) :=
  ⟨⟨h⟩, ProjectiveSpecialLinearGroup.isSimpleGroup_of_commutator_eq_top h⟩

end Matrix.SpecialLinearGroup

namespace Subgroup

/-- A subgroup of a perfect special linear group over a field is normal exactly when
it is central or the whole group. -/
theorem normal_iff_le_center_or_eq_top_specialLinearGroup
    (N : Subgroup (SpecialLinearGroup ι F))
    (h : _root_.commutator (SpecialLinearGroup ι F) = ⊤) :
    N.Normal ↔ N ≤ center (SpecialLinearGroup ι F) ∨ N = ⊤ := by
  constructor
  · intro hN
    cases subsingleton_or_nontrivial ι
    · exact Or.inr (Subsingleton.elim _ _)
    exact or_iff_not_imp_right.mpr
      ((SpecialLinearGroup.isQuasisimple_of_commutator_eq_top h).le_center_of_normal hN)
  · rintro (hc | rfl)
    · exact normal_of_le_center hc
    · infer_instance

/-- Classification of the normal subgroups of a perfect `SL₂`. In characteristic two the
first two possibilities coincide. -/
theorem normal_iff_eq_bot_or_eq_center_or_eq_top_sl2 (N : Subgroup (SL(2, F)))
    (h : _root_.commutator (SL(2, F)) = ⊤) :
    N.Normal ↔ N = ⊥ ∨ N = center (SL(2, F)) ∨ N = ⊤ := by
  constructor
  · intro hN
    obtain hZ | ht := (normal_iff_le_center_or_eq_top_specialLinearGroup N h).mp hN
    case inr => exact Or.inr (Or.inr ht)
    by_cases hneg : (-1 : SL(2, F)) ∈ N
    · exact Or.inr (Or.inl (le_antisymm hZ (SpecialLinearGroup.center_le_iff_neg_one_mem.mpr hneg)))
    left
    refine eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr ?_
    exact (SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp (hZ hx)).resolve_right
      fun he ↦ hneg (he ▸ hx)
  · rintro (rfl | rfl | rfl) <;> infer_instance

end Subgroup
