/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Standard
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Subobjects and standard solutions in C*-tensor categories

Let `P` be a standard solution of the conjugate equations for an object `X` of a C*-tensor
category, with right dual `Y`. No condition is imposed on the endomorphisms of `X` or of the unit.
Taking mates of endomorphisms of `X` with respect to `P` commutes with the dagger. In particular
the mate of the range projection of an isometry `v : Z ⟶ X` is again a self-adjoint projection. If
the category has unitary splittings, this projection is the range projection of an isometry
`w : W ⟶ Y`, and compressing `P` along `v` and `w` gives a standard solution for `Z`.

## Main declarations

* `CategoryTheory.ExactPairing.IsStandard.dagger_rightMate`: mates of endomorphisms with respect to
  a standard pairing commute with the dagger;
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

/-- In a C*-tensor category, the mate of a normal endomorphism with respect to a standard pairing
commutes with the dagger. Additivity of the tensor product is not needed. -/
theorem IsStandard.dagger_rightMate_of_normal {P : ExactPairing X Y} (hP : P.IsStandard)
    {f : X ⟶ X} (hf : f ≫ dagger f = dagger f ≫ f) :
    dagger (rightMate P P f) = rightMate P P (dagger f) := by
  refine (hP.dagger_rightMate_eq_iff hP (fun c d hc hd ↦ ?_) f).2 (by rw [hf])
  exact sub_eq_zero.1 (CStarCategory.self_comp_dagger_eq_zero.1 (by simp [hc, hd]))

/-- In a C*-tensor category, taking mates of endomorphisms with respect to a standard pairing
commutes with the dagger. No condition on the endomorphisms of the unit is needed. -/
theorem IsStandard.dagger_rightMate [MonoidalPreadditive C] {P : ExactPairing X Y}
    (hP : P.IsStandard) (f : X ⟶ X) : dagger (rightMate P P f) = rightMate P P (dagger f) := by
  have hadd (g h : X ⟶ X) : rightMate P P (g + h) = rightMate P P g + rightMate P P h := by
    let : HasRightDual X := ⟨Y⟩
    have key := rightAdjointMate_add g h
    simp only [rightAdjointMate_eq_rightMate] at key
    exact key
  have hsub (g h : X ⟶ X) : rightMate P P (g - h) = rightMate P P g - rightMate P P h :=
    map_sub (AddMonoidHom.mk' (rightMate P P) hadd) g h
  -- The self-adjoint `f + f†` and the skew-adjoint `f - f†` are normal, with sum `2 f`.
  have h₁ := hP.dagger_rightMate_of_normal (f := f + dagger f) (by simp [add_comm])
  have h₂ := hP.dagger_rightMate_of_normal (f := f - dagger f) (by
    simp only [dagger_sub, dagger_dagger, Preadditive.sub_comp, Preadditive.comp_sub]
    abel)
  simp only [dagger_add, dagger_sub, dagger_dagger, hadd, hsub] at h₁ h₂
  have h₃ : (2 : ℂ) • dagger (rightMate P P f) = (2 : ℂ) • rightMate P P (dagger f) := by
    simpa only [two_smul, add_add_sub_cancel] using congrArg₂ (· + ·) h₁ h₂
  exact smul_right_injective _ (two_ne_zero' ℂ) h₃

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
