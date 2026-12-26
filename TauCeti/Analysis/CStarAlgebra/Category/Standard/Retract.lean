/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Standard

/-!
# Subobjects and standard solutions in C*-tensor categories

Let `P` be a standard solution of the conjugate equations for an object `X` of a C*-tensor
category, with right dual `Y`. No condition is imposed on the endomorphisms of `X` or of the unit.
The mate of the range projection of an isometry `v : Z ⟶ X` is again a self-adjoint projection. If
the category has unitary splittings, this projection is the range projection of an isometry
`w : W ⟶ Y`, and compressing `P` along `v` and `w` gives a standard solution for `Z`.

## Main declarations

* `CategoryTheory.ExactPairing.IsStandard.exists_isStandard_ofRetract`: in a C*-tensor category
  with unitary splittings, subobjects inherit standard solutions.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] [Preadditive C] [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ A B : C, Norm (A ⟶ B)] [CStarCategory C] {X Y Z : C}

/-- In a C*-tensor category with unitary splittings, subobjects inherit standard solutions: if `P`
is a standard pairing of `X` with `Y` and `v : Z ⟶ X` is an isometry, then the mate of the range
projection of `v` is the range projection of an isometry `w : W ⟶ Y`, and the compression of `P`
along `v` and `w` is a standard pairing of `Z` with `W`. -/
theorem IsStandard.exists_isStandard_ofRetract [HasUnitarySplittings C] {P : ExactPairing X Y}
    (hP : P.IsStandard) {v : Z ⟶ X} (hv : v ≫ dagger v = 𝟙 Z) :
    ∃ (W : C) (w : W ⟶ Y) (hw : w ≫ dagger w = 𝟙 W)
      (h : rightMate P P (dagger v ≫ v) = dagger w ≫ w),
      (P.ofRetract ⟨v, dagger v, hv⟩ ⟨w, dagger w, hw⟩ h).IsStandard := by
  obtain ⟨W, w, hw, h⟩ := HasUnitarySplittings.exists_isometry Y (rightMate P P (dagger v ≫ v))
    (by simp [hP.dagger_rightMate_of_normal (f := dagger v ≫ v) (by simp)])
    (by rw [← comp_rightMate, Category.assoc, reassoc_of% hv])
  exact ⟨W, w, hw, h.symm, hP.ofRetract _ _ _ rfl rfl⟩

end CategoryTheory.ExactPairing
