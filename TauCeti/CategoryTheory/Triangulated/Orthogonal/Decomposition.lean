/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

import Mathlib.CategoryTheory.Adjunction.Comma
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Triangulated.HomExact

/-!
# Decomposition triangles for a class of objects and its right orthogonal

Let `P` be a class of objects of a pretriangulated category such that every object `X` sits in a
distinguished triangle `S ⟶ X ⟶ L ⟶ S⟦1⟧` with `S` in `P` and `L` right orthogonal to `P`. In
Mathlib's terms, `P.extensionProduct P.rightOrthogonal = ⊤`. This file proves two consequences.

* `CategoryTheory.ObjectProperty.leftOrthogonal_rightOrthogonal_of_extensionProduct_eq_top`: if `P`
  is stable under retracts, then `P` is the left orthogonal of its right orthogonal.
* `CategoryTheory.ObjectProperty.isLeftAdjoint_ι_of_extensionProduct_eq_top`: if `P` is stable under
  the shift by `1`, then the inclusion of `P` has a right adjoint, which sends `X` to `S`.

Thick subcategories with a right adjoint to the inclusion are called Bousfield subcategories. The
aisle of a t-structure is stable under the shift by `1`, but not under all shifts.

## References

* H. Krause, *Localization theory for triangulated categories*, in *Triangulated categories*,
  London Math. Soc. Lecture Note Ser. 375 (2010), Proposition 4.9.1.
* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Theorem 2.6.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P : ObjectProperty C}

/-- Extension by a nonempty class of zero objects gives exactly the isomorphism closure.
In particular, if only zero objects are right orthogonal to `P`, a decomposition triangle
exists precisely for objects isomorphic to objects of `P`, even though the inclusion of
the right orthogonal has a left adjoint. -/
theorem extensionProduct_of_le_isZero {Q : ObjectProperty C} [Q.Nonempty] (h : Q ≤ IsZero) :
    P.extensionProduct Q = P.isoClosure := by
  refine le_antisymm ?_ ?_
  · intro X hX
    obtain ⟨S, L, a, b, c, hT, hS, hL⟩ := (P.extensionProduct_iff Q X).1 hX
    have : IsIso a := (Triangle.isZero₃_iff_isIso₁ _ hT).mp (h L hL)
    exact ⟨S, hS, ⟨(asIso a).symm⟩⟩
  · obtain ⟨Z, hZ⟩ := Q.exists_prop_of_nonempty
    have : Q.ContainsZero := ⟨Z, h Z hZ, hZ⟩
    rw [isoClosure_le_iff]
    exact le_extensionProduct_left Q

/-- If every object is an extension of an object right orthogonal to `P` by an object of `P`, and
`P` is stable under retracts, then `P` is the left orthogonal of its right orthogonal. -/
theorem leftOrthogonal_rightOrthogonal_of_extensionProduct_eq_top [P.IsStableUnderRetracts]
    (h : P.extensionProduct P.rightOrthogonal = ⊤) : P.rightOrthogonal.leftOrthogonal = P := by
  refine le_antisymm (fun X hX ↦ ?_) P.le_leftOrthogonal_rightOrthogonal
  obtain ⟨S, L, a, b, c, hT, hS, hL⟩ := (P.extensionProduct_iff P.rightOrthogonal X).1 (by simp [h])
  -- The morphism `X ⟶ L` vanishes, so the identity of `X` factors through `S`.
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 X) (by simpa using hX b hL)
  exact P.prop_of_retract ⟨r, a, hr.symm⟩ hS

/-- If every object is an extension of an object right orthogonal to `P` by an object of `P`, and
`P` is stable under the shift by `1`, then the inclusion of `P` has a right adjoint. -/
theorem isLeftAdjoint_ι_of_extensionProduct_eq_top [P.IsStableUnderShiftBy (1 : ℤ)]
    (h : P.extensionProduct P.rightOrthogonal = ⊤) : P.ι.IsLeftAdjoint := by
  have (X : C) : HasTerminal (CostructuredArrow P.ι X) := by
    obtain ⟨S, L, a, b, c, hT, hS, hL⟩ :=
      (P.extensionProduct_iff P.rightOrthogonal X).1 (by simp [h])
    have hinj (Y : C) (hY : P Y) : Function.Injective fun f : Y ⟶ S ↦ f ≫ a :=
      Triangle.comp_mor₁_injective _ hT <| (forall_shift_hom_eq_zero_iff Y L (add_neg_cancel 1)).1
        fun φ ↦ hL φ (P.le_shift (1 : ℤ) Y hY)
    have hsurj (Y : CostructuredArrow P.ι X) : ∃ f : Y.left.obj ⟶ S, f ≫ a = Y.hom := by
      obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hT Y.hom (hL _ Y.left.property)
      exact ⟨f, hf.symm⟩
    choose f hf using hsurj
    let S' : P.FullSubcategory := ⟨S, hS⟩
    let A : CostructuredArrow P.ι X := CostructuredArrow.mk (Y := S') a
    let l (Y : CostructuredArrow P.ι X) : Y ⟶ A :=
      CostructuredArrow.homMk (homMk (f Y)) (by simpa [A] using hf Y)
    refine (IsTerminal.ofUniqueHom l fun Y m ↦ ?_).hasTerminal
    ext
    refine hinj _ Y.left.property ?_
    simpa [A, l, hf] using CostructuredArrow.w m
  exact isLeftAdjoint_of_costructuredArrowTerminals _

end CategoryTheory.ObjectProperty
