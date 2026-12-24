/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
import Mathlib.Order.Antisymmetrization
import TauCeti.Data.Fintype.Sort
import TauCeti.Order.Extension.Linear

/-!
# Enumerating a finite family with larger elements first

A finite family `f` of elements of a preorder, possibly with repetitions, can be enumerated so that
strictly larger elements come first (`Fintype.exists_equiv_fin_lt_of_lt`). For a family in a linear
order this is `Fintype.exists_equiv_fin_antitone_comp_symm`, to which it is reduced by a linear
extension of the order.

## Main statements

* `Fintype.exists_equiv_fin_lt_of_lt`.
-/

public section

/-- **A finite family in a preorder can be enumerated with larger elements first**: if one member of
the family is strictly larger than another one, then it comes earlier. Members that are equivalent
or incomparable may come in any order. -/
theorem Fintype.exists_equiv_fin_lt_of_lt {I α : Type*} [Fintype I] [Preorder α] (f : I → α) {n : ℕ}
    (hn : Fintype.card I = n) : ∃ e : Fin n ≃ I, ∀ i j, f (e i) < f (e j) → j < i := by
  subst hn
  obtain ⟨σ, hσ⟩ := exists_equiv_fin_antitone_comp_symm
    fun i ↦ toLinearExtension (toAntisymmetrization (· ≤ ·) (f i))
  refine ⟨σ.symm, fun i j hij ↦ hσ.reflect_lt (lt_of_le_of_ne ?_ fun h ↦ ?_)⟩
  · exact toLinearExtension.monotone (toAntisymmetrization_le_toAntisymmetrization_iff.mpr hij.le)
  · exact (toAntisymmetrization_lt_toAntisymmetrization_iff.mpr hij).ne
      (TauCeti.linearExtensionEquiv.injective
        (by simpa only [TauCeti.coe_linearExtensionEquiv, Function.comp_apply] using h))
