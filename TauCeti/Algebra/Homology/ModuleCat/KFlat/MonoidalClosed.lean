/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivedTensorHom
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal

/-!
# The derived category of modules is closed monoidal

Let `A` be a commutative ring. The derived tensor product makes the unbounded derived category
`D(A)` a symmetric monoidal category. The derived tensor–Hom adjunction
(`TauCeti.derivedTensorHomAdj`) says that it is closed, with internal Hom `RHom_A(L, -)`.

## Main definitions

* `DerivedCategory.instMonoidalClosedModuleCat`: the closed structure on `D(A)`.

## Main results

* `DerivedCategory.ihom_obj_obj`, `DerivedCategory.ihom_map`: the internal Hom is
  `TauCeti.derivedHom`.
* `DerivedCategory.curry_eq`: currying is the derived tensor–Hom adjunction.

## References

* The closed structure and the formula for currying adapt
  `TauCeti.derivedCompleteAt.instMonoidalClosed` and `TauCeti.derivedCompleteAt.curry_eq` in
  `TauCeti.RingTheory.AdicCompletion.DerivedComplete.Monoidal`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite TauCeti

universe w u

namespace DerivedCategory

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- **The derived category of `A`-modules is closed monoidal.** The internal Hom out of `L` is
`RHom_A(L, -)`. -/
instance instMonoidalClosedModuleCat : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)) where
  closed L :=
    { rightAdj := (derivedHom A (ModuleCat.{u} A)).obj (op L)
      adj := (derivedTensorHomAdj (derivedTensor (ModuleCat.{u} A))
        (derivedTensorCounit _) L).ofNatIsoLeft
          (((flipFunctor _ _ _).mapIso (derivedTensorIsoCurriedTensor (ModuleCat.{u} A))).app L ≪≫
            (BraidedCategory.tensorLeftIsoTensorRight L).symm) }

/-- The internal Hom of `D(A)` is `RHom_A(L, M)`. -/
@[simp]
theorem ihom_obj_obj (L M : DerivedCategory (ModuleCat.{u} A)) :
    (ihom L).obj M = ((derivedHom A (ModuleCat.{u} A)).obj (op L)).obj M :=
  (rfl)

/-- The internal Hom of `D(A)` acts on morphisms by `RHom_A(L, f)`. -/
@[simp]
theorem ihom_map (L : DerivedCategory (ModuleCat.{u} A))
    {M N : DerivedCategory (ModuleCat.{u} A)} (f : M ⟶ N) :
    (ihom L).map f = ((derivedHom A (ModuleCat.{u} A)).obj (op L)).map f :=
  (rfl)

/-- Currying `L ⊗ M ⟶ N` in `D(A)` is the adjunction `TauCeti.derivedTensorHomAdj` between
`- ⊗^L L` and `RHom_A(L, -)`, after the identification `M ⊗^L L ≅ M ⊗ L ≅ L ⊗ M`. -/
theorem curry_eq {L M N : DerivedCategory (ModuleCat.{u} A)} (f : L ⊗ M ⟶ N) :
    MonoidalClosed.curry f =
      (derivedTensorHomAdj (derivedTensor (ModuleCat.{u} A)) (derivedTensorCounit _) L).homEquiv
        M N (((derivedTensorIsoCurriedTensor (ModuleCat.{u} A)).hom.app M).app L ≫
          (β_ M L).hom ≫ f) := by
  rw [← MonoidalClosed.homEquiv_apply_eq]
  -- By definition of `instMonoidalClosedModuleCat`, the adjunction of the internal Hom is
  -- `derivedTensorHomAdj` transported along `M ⊗^L L ≅ M ⊗ L ≅ L ⊗ M`.
  refine (Adjunction.homEquiv_ofNatIsoLeft_apply ..).trans (congrArg _ ?_)
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding L M]
  exact Category.assoc _ _ _

end DerivedCategory
