/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Module.Torsion.Free
public import TauCeti.CategoryTheory.Preadditive.TorsionFree
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Torsion-free objects of the category of abelian groups

An abelian group is a torsion-free object of the preadditive category of abelian groups, in the
sense of `CategoryTheory.ObjectProperty.torsionFree`, if and only if it is torsion-free as a
`ℤ`-module.

## Main declarations

* `CategoryTheory.ObjectProperty.torsionFree_addCommGrpCat_iff`: the comparison with
  `Module.IsTorsionFree ℤ`.
-/

public section

namespace CategoryTheory.ObjectProperty

/-- An abelian group is a torsion-free object of the category of abelian groups if and only if it is
torsion-free as a `ℤ`-module. -/
lemma torsionFree_addCommGrpCat_iff (X : AddCommGrpCat) :
    torsionFree AddCommGrpCat X ↔ Module.IsTorsionFree ℤ X := by
  have h (m : ℤ) : Mono (m • 𝟙 X) ↔ Function.Injective fun x : X ↦ m • x := by
    rw [AddCommGrpCat.mono_iff_injective]
    exact iff_of_eq (congrArg _ (funext fun x ↦ by simp))
  rw [torsionFree_iff]
  refine ⟨fun hX ↦ ⟨fun m hm ↦ (h m).1 (hX m hm.ne_zero)⟩, fun hX m hm ↦ (h m).2 ?_⟩
  exact hX.isSMulRegular (isRegular_iff_ne_zero.2 hm)

end CategoryTheory.ObjectProperty
