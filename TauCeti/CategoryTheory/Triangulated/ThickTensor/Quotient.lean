/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import TauCeti.CategoryTheory.Localization.Monoidal.Functor
public import TauCeti.CategoryTheory.Localization.Monoidal.Triangulated
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal

/-!
# The Verdier quotient by a thick tensor ideal

Let `C` be a braided monoidal triangulated category whose tensor product commutes with shifts and is
exact in the second variable, and let `J` be a thick tensor ideal of `C`. The morphisms with cone in
`J` are stable under tensoring, so the Verdier quotient `C/J` is a braided monoidal category, and
the quotient functor is a braided monoidal functor. The quotient is triangulated, its tensor product
commutes with shifts, and it is exact in each variable in which the tensor product of `C` is exact.
If `C` is symmetric, then so is `C/J`. The kernel of the quotient functor is `J`.

The universal property is stated for any monoidal triangle functor `L : C ⥤ D` that is a
localization functor at the morphisms with cone in `J`, for example for the quotient functor. A
monoidal triangle functor `F : C ⥤ E` that kills `J` factors through `L` by a monoidal triangle
functor `TrWLocalization.lift J L F hF : D ⥤ E`, which is braided if `F` and `L` are, and the
isomorphism `TrWLocalization.fac J L F hF : L ⋙ TrWLocalization.lift J L F hF ≅ F` is monoidal and
commutes with shifts. If `F` is itself a localization functor at the morphisms with cone in `J`,
then `TrWLocalization.lift J L F hF` is an equivalence. Factorizations are unique up to a unique
isomorphism that is monoidal and commutes with shifts, by
`CategoryTheory.Localization.Monoidal.existsUnique_isMonoidal_commShift_isoWhiskerLeft_eq`.

## Main declarations

* `CategoryTheory.ObjectProperty.TensorQuotient`: the Verdier quotient by a thick tensor ideal;
* `CategoryTheory.ObjectProperty.tensorQuotientFunctor`: the quotient functor;
* `CategoryTheory.ObjectProperty.kernel_tensorQuotientFunctor`: its kernel.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*,
  J. Reine Angew. Math. 588 (2005), Remark 3.10.
-/

public section

noncomputable section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory Pretriangulated Localization.Monoidal

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  (J : ObjectProperty C)

section Quotient

variable [IsTriangulated C] [BraidedCategory C] [(curriedTensor C).CommShift₂Int]
  [∀ X : C, (tensorLeft X).IsTriangulated] [J.IsThickTensorIdeal]

/-- The Verdier quotient of `C` by a thick tensor ideal `J`, with the localized monoidal structure.
Its unit is the image of the unit of `C`. -/
def TensorQuotient := LocalizedMonoidal J.trW.Q J.trW (Iso.refl _)

local notation "C'" => LocalizedMonoidal J.trW.Q J.trW (Iso.refl _)

-- `TensorQuotient` is a definition with its own instances, as the instances on the underlying
-- `LocalizedMonoidal` are so large that instance search rejects terms built from them.

instance : Category J.TensorQuotient := inferInstanceAs (Category C')

instance : MonoidalCategory J.TensorQuotient := inferInstanceAs (MonoidalCategory C')

instance : BraidedCategory J.TensorQuotient := inferInstanceAs (BraidedCategory C')

instance : HasZeroObject J.TensorQuotient := inferInstanceAs (HasZeroObject C')

instance : HasShift J.TensorQuotient ℤ := inferInstanceAs (HasShift C' ℤ)

instance : Preadditive J.TensorQuotient := inferInstanceAs (Preadditive C')

instance (n : ℤ) : (shiftFunctor J.TensorQuotient n).Additive :=
  inferInstanceAs (shiftFunctor C' n).Additive

instance : Pretriangulated J.TensorQuotient := inferInstanceAs (Pretriangulated C')

instance : IsTriangulated J.TensorQuotient := inferInstanceAs (IsTriangulated C')

instance [MonoidalPreadditive C] : MonoidalPreadditive J.TensorQuotient :=
  inferInstanceAs (MonoidalPreadditive C')

instance : (curriedTensor J.TensorQuotient).CommShift₂Int :=
  inferInstanceAs (curriedTensor C').CommShift₂Int

instance (X : J.TensorQuotient) : (tensorLeft X).IsTriangulated :=
  isTriangulated_tensorLeft (toMonoidalCategory J.trW.Q J.trW (Iso.refl _)) J.trW X

instance [∀ X : C, (tensorRight X).IsTriangulated] (X : J.TensorQuotient) :
    (tensorRight X).IsTriangulated :=
  isTriangulated_tensorRight (toMonoidalCategory J.trW.Q J.trW (Iso.refl _)) J.trW X

/-- The quotient functor from `C` to its Verdier quotient by a thick tensor ideal `J`. -/
def tensorQuotientFunctor : C ⥤ J.TensorQuotient := toMonoidalCategory J.trW.Q J.trW (Iso.refl _)

local notation "L'" => toMonoidalCategory J.trW.Q J.trW (Iso.refl _)

instance : J.tensorQuotientFunctor.IsLocalization J.trW :=
  inferInstanceAs ((L').IsLocalization J.trW)

instance : J.tensorQuotientFunctor.Braided := inferInstanceAs (L').Braided

instance : J.tensorQuotientFunctor.CommShift ℤ := inferInstanceAs ((L').CommShift ℤ)

instance : J.tensorQuotientFunctor.IsTriangulated := inferInstanceAs (L').IsTriangulated

/-- The tensorator of the quotient functor commutes with shifts in the second variable. -/
@[reassoc]
lemma commShiftIso_tensorLeft_hom_app_μ_tensorQuotientFunctor (X Y : C) (n : ℤ) :
    J.tensorQuotientFunctor.obj X ◁ (J.tensorQuotientFunctor.commShiftIso n).hom.app Y ≫
        ((tensorLeft (J.tensorQuotientFunctor.obj X)).commShiftIso n).hom.app _ ≫
          (Functor.LaxMonoidal.μ J.tensorQuotientFunctor X Y)⟦n⟧' =
      Functor.LaxMonoidal.μ J.tensorQuotientFunctor X (Y⟦n⟧) ≫
        J.tensorQuotientFunctor.map (((tensorLeft X).commShiftIso n).hom.app Y) ≫
          (J.tensorQuotientFunctor.commShiftIso n).hom.app (X ⊗ Y) :=
  commShiftIso_tensorLeft_hom_app_μ (L') J.trW X Y n

/-- The tensorator of the quotient functor commutes with shifts in the first variable. -/
@[reassoc]
lemma commShiftIso_tensorRight_hom_app_μ_tensorQuotientFunctor (X Y : C) (n : ℤ) :
    (J.tensorQuotientFunctor.commShiftIso n).hom.app X ▷ J.tensorQuotientFunctor.obj Y ≫
        ((tensorRight (J.tensorQuotientFunctor.obj Y)).commShiftIso n).hom.app _ ≫
          (Functor.LaxMonoidal.μ J.tensorQuotientFunctor X Y)⟦n⟧' =
      Functor.LaxMonoidal.μ J.tensorQuotientFunctor (X⟦n⟧) Y ≫
        J.tensorQuotientFunctor.map (((tensorRight Y).commShiftIso n).hom.app X) ≫
          (J.tensorQuotientFunctor.commShiftIso n).hom.app (X ⊗ Y) :=
  commShiftIso_tensorRight_hom_app_μ (L') J.trW X Y n

/-- The kernel of the quotient functor by a thick tensor ideal is the ideal. -/
@[simp]
theorem kernel_tensorQuotientFunctor : J.tensorQuotientFunctor.kernel = J := by
  ext X
  exact TrWLocalization.isZero_obj_iff J J.tensorQuotientFunctor X

end Quotient

section Symmetric

variable [IsTriangulated C] [SymmetricCategory C] [(curriedTensor C).CommShift₂Int]
  [∀ X : C, (tensorLeft X).IsTriangulated] [J.IsThickTensorIdeal]

instance : SymmetricCategory J.TensorQuotient where
  -- The braiding is the one above. The tactic block may unfold `TensorQuotient`, a term may not.
  symmetry := by
    exact SymmetricCategory.symmetry (C := LocalizedMonoidal J.trW.Q J.trW (Iso.refl _))

end Symmetric

namespace TrWLocalization

/-! ### Monoidal functors out of the quotient -/

variable [J.ContainsZero] {D E : Type*} [Category* D] [Category* E] [HasZeroObject E]
  [Preadditive E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  [MonoidalCategory D] [MonoidalCategory E]
  (L : C ⥤ D) [L.IsLocalization J.trW] (F : C ⥤ E) [F.CommShift ℤ] [F.IsTriangulated]
  (hF : J ≤ F.kernel)

/-- The functor out of a monoidal Verdier localization induced by a monoidal triangle functor is
monoidal. -/
instance [L.Monoidal] [F.Monoidal] : (lift J L F hF).Monoidal :=
  functorMonoidalOfComp L J.trW _ F

/-- The identification of a monoidal triangle functor with its extension to a monoidal Verdier
localization is monoidal. -/
instance [L.Monoidal] [F.Monoidal] : NatTrans.IsMonoidal (fac J L F hF).hom :=
  lifting_isMonoidal L J.trW _ F

/-- The functor out of a braided monoidal Verdier localization induced by a braided monoidal
triangle functor is braided. -/
instance [BraidedCategory C] [BraidedCategory D] [BraidedCategory E] [L.Braided] [F.Braided] :
    (lift J L F hF).Braided :=
  functorBraidedOfComp L J.trW _ F

end TrWLocalization

end CategoryTheory.ObjectProperty
