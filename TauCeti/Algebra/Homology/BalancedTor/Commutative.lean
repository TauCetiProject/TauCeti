/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.Algebra.Homology.BalancedTor.Swap
public import TauCeti.CategoryTheory.Abelian.LeftDerived
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Additive
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Monoidal

/-!
# Tor over a commutative ring

Over a commutative ring `R`, the `Tor` bifunctor `TauCeti.BalancedTor R R n`, derived from the
balanced tensor product, agrees with Mathlib's `CategoryTheory.Tor (ModuleCat R) n`, derived from
the tensor product of the monoidal category `ModuleCat R`, once an `R`-module is viewed as a right
`R`-module by restriction of scalars along `(RingEquiv.toOpposite R).symm`
(`TauCeti.balancedTorIsoTor`). Both derive the tensor product in its second variable, so the
comparison is the left derived functor of the comparison of tensor products
`TauCeti.BalancedTensorProduct.functorIsoTensoringLeft`.

Results proved for `BalancedTor` over an arbitrary ring therefore apply to Mathlib's `Tor` over a
commutative ring, and conversely. In particular the balance of `Tor` over a ring
(`TauCeti.balancedTorSwapIso`) shows that Mathlib's `Tor (ModuleCat R) n`, derived in the second
variable, agrees with `Tor' (ModuleCat R) n`, derived in the first (`TauCeti.torIsoTor'`). Here
`BalancedTor R Rᵐᵒᵖ n` at `Y` and `X` is identified with the left derived functor of `- ⊗ Y` at
`X`, through the comparison of tensor products
`TauCeti.BalancedTensorProduct.functorMulOppositeIsoTensoringRight` and the commutation of left
derived functors with precomposition by an equivalence
(`CategoryTheory.Functor.leftDerivedPrecompIso`). With the symmetry of the tensor product, this
gives
`Tor_n(X, Y) ≅ Tor_n(Y, X)`, naturally in both modules (`TauCeti.torSwapIso`).

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 2.7.2, p. 58, where
  `Tor_n^R(A, B)` for a right `R`-module `A` and a left `R`-module `B` is `L_n(A ⊗_R -)(B)`; over a
  commutative ring every module is both. The same theorem states the balance
  `L_n(A ⊗_R -)(B) ≅ L_n(- ⊗_R B)(A)`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti

variable (R : Type u) [CommRing R]

/-- Over a commutative ring `R`, `BalancedTor R R n`, with its first argument an `R`-module viewed
as a right `R`-module, is Mathlib's `Tor (ModuleCat R) n`, naturally in both modules. -/
def balancedTorIsoTor (n : ℕ) :
    ModuleCat.restrictScalars.{u} (RingEquiv.toOpposite R).symm.toRingHom ⋙ BalancedTor.{u} R R n ≅
      Tor (ModuleCat.{u} R) n :=
  NatIso.ofComponents
    (fun X ↦ NatIso.leftDerived
      (F := (BalancedTensorProduct.functor R R).obj
        ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X))
      ((BalancedTensorProduct.functorIsoTensoringLeft R).app X) n)
    fun {X Y} f ↦ by
      -- The slices of the composite are the slices of `functor R R`, but instance search does not
      -- unfold `Functor.comp`.
      have (Z : ModuleCat.{u} R) :
          ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom ⋙
            BalancedTensorProduct.functor R R).obj Z).Additive :=
        inferInstanceAs ((BalancedTensorProduct.functor R R).obj
          ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj Z)).Additive
      -- Both sides are left derived from the two sides of the naturality square of
      -- `functorIsoTensoringLeft`.
      rw [NatIso.leftDerived_hom, NatIso.leftDerived_hom]
      exact (NatTrans.leftDerived_comp _ _ n).symm.trans
        ((congrArg (NatTrans.leftDerived · n)
          ((BalancedTensorProduct.functorIsoTensoringLeft R).hom.naturality f)).trans
          (NatTrans.leftDerived_comp _ _ n))

/-- The component of `balancedTorIsoTor` at an `R`-module `X` is the left derived functor of the
comparison of tensor products at `X`. -/
theorem balancedTorIsoTor_app (n : ℕ) (X : ModuleCat.{u} R) :
    (balancedTorIsoTor R n).app X =
      NatIso.leftDerived
        (F := (BalancedTensorProduct.functor R R).obj
          ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X))
        ((BalancedTensorProduct.functorIsoTensoringLeft R).app X) n :=
  (rfl)

/-- On a projective resolution `P` of `N`, the component of `balancedTorIsoTor` is the homology
of the comparison of tensor products applied to `P`. -/
@[reassoc]
theorem balancedTorIsoTor_hom_app_app_comp_isoLeftDerivedObj_hom (n : ℕ) (X : ModuleCat.{u} R)
    {N : ModuleCat.{u} R} (P : ProjectiveResolution N) :
    ((balancedTorIsoTor R n).hom.app X).app N ≫
        (P.isoLeftDerivedObj ((MonoidalCategory.tensoringLeft (ModuleCat.{u} R)).obj X) n).hom =
      (P.isoLeftDerivedObj ((BalancedTensorProduct.functor R R).obj
          ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X)) n).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex
          (F := (BalancedTensorProduct.functor R R).obj
            ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X))
          ((BalancedTensorProduct.functorIsoTensoringLeft R).hom.app X) _).app P.complex) n :=
  by
    rw [← Iso.app_hom, balancedTorIsoTor_app, NatIso.leftDerived_hom]
    exact P.leftDerived_app_comp_isoLeftDerivedObj_hom _ n

/-- **`Tor` over a commutative ring.** `BalancedTor R R n` agrees with Mathlib's
`Tor (ModuleCat R) n`, naturally in both modules. -/
theorem nonempty_balancedTorIsoTor (n : ℕ) :
    Nonempty (ModuleCat.restrictScalars.{u} (RingEquiv.toOpposite R).symm.toRingHom ⋙
        BalancedTor.{u} R R n ≅
      Tor (ModuleCat.{u} R) n) :=
  ⟨balancedTorIsoTor R n⟩

/-- **Balance of `Tor` over a commutative ring.** Mathlib's `Tor (ModuleCat R) n`, derived from
the tensor product in its second variable, agrees with `Tor' (ModuleCat R) n`, derived in its first
variable, naturally in both modules. The isomorphism is the comparison `balancedTorIsoTor` with
`BalancedTor R R n`, followed by the balance `balancedTorSwapIso` of `Tor` over a ring and the
identification of `BalancedTor R Rᵐᵒᵖ n` at `Y` and `X` with the left derived functor of `- ⊗ Y`
at `X` (`BalancedTensorProduct.functorMulOppositeIsoTensoringRight`). -/
def torIsoTor' (n : ℕ) : Tor (ModuleCat.{u} R) n ≅ Tor' (ModuleCat.{u} R) n :=
  (balancedTorIsoTor R n).symm ≪≫
    Functor.isoWhiskerLeft (ModuleCat.restrictScalars.{u} (RingEquiv.toOpposite R).symm.toRingHom)
      (balancedTorSwapIso R R n) ≪≫
    (flipFunctor _ _ _).mapIso
      (NatIso.ofComponents
        (F := ModuleCat.restrictScalars.{u} (RingEquiv.opOp R).symm.toRingHom ⋙
          BalancedTor.{u} R Rᵐᵒᵖ n ⋙ (Functor.whiskeringLeft _ _ _).obj
            (ModuleCat.restrictScalars.{u} (RingEquiv.toOpposite R).symm.toRingHom))
        (G := (tensoringRight (ModuleCat.{u} R)).leftDerivedLeft n)
        (fun Y ↦ Functor.leftDerivedPrecompIso _
          ((BalancedTensorProduct.functorMulOppositeIsoTensoringRight R).app Y) n)
        fun {Y Y'} g ↦ Functor.leftDerivedPrecompIso_naturality
          ((BalancedTensorProduct.functorMulOppositeIsoTensoringRight R).app Y)
          ((BalancedTensorProduct.functorMulOppositeIsoTensoringRight R).app Y')
          ((BalancedTensorProduct.functor R Rᵐᵒᵖ).map
            ((ModuleCat.restrictScalars.{u} (RingEquiv.opOp R).symm.toRingHom).map g))
          ((tensoringRight (ModuleCat.{u} R)).map g)
          ((BalancedTensorProduct.functorMulOppositeIsoTensoringRight R).hom.naturality g) n)

/-- The component of `torIsoTor'` at `X` and `Y` is the inverse of the comparison
`balancedTorIsoTor`, followed by the balance `balancedTorSwapIso` and the left derived functor of
the comparison of tensor products at `Y`. -/
theorem torIsoTor'_hom_app_app (n : ℕ) (X Y : ModuleCat.{u} R) :
    ((torIsoTor' R n).hom.app X).app Y =
      ((balancedTorIsoTor R n).inv.app X).app Y ≫
        ((balancedTorSwapIso R R n).hom.app
          ((ModuleCat.restrictScalars.{u} (RingEquiv.toOpposite R).symm.toRingHom).obj X)).app Y ≫
        (Functor.leftDerivedPrecompIso
          (ModuleCat.restrictScalars.{u} (RingEquiv.toOpposite R).symm.toRingHom)
          ((BalancedTensorProduct.functorMulOppositeIsoTensoringRight R).app Y) n).hom.app X :=
  (rfl)

/-- **Balance of `Tor` over a commutative ring**, as an existence statement:
`Tor (ModuleCat R) n ≅ Tor' (ModuleCat R) n`. See `torIsoTor'` for the isomorphism. -/
theorem nonempty_torIsoTor' (n : ℕ) :
    Nonempty (Tor (ModuleCat.{u} R) n ≅ Tor' (ModuleCat.{u} R) n) :=
  ⟨torIsoTor' R n⟩

/-- **Symmetry of `Tor` over a commutative ring**: `Tor_n(X, Y) ≅ Tor_n(Y, X)`, naturally in both
modules. It is the balance `torIsoTor'` followed by the symmetry of the tensor product. -/
def torSwapIso (n : ℕ) : Tor (ModuleCat.{u} R) n ≅ (Tor (ModuleCat.{u} R) n).flip :=
  torIsoTor' R n ≪≫ (flipFunctor _ _ _).mapIso
    (NatIso.ofComponents
      (F := (tensoringRight (ModuleCat.{u} R)).leftDerivedLeft n)
      (G := Tor (ModuleCat.{u} R) n)
      (fun Y ↦ NatIso.leftDerived (BraidedCategory.tensorLeftIsoTensorRight Y).symm n)
      fun {Y Y'} g ↦ by
        have h : (tensoringRight (ModuleCat.{u} R)).map g ≫
              (BraidedCategory.tensorLeftIsoTensorRight Y').symm.hom =
            (BraidedCategory.tensorLeftIsoTensorRight Y).symm.hom ≫
              (tensoringLeft (ModuleCat.{u} R)).map g := by
          ext Z : 2
          simp
        rw [NatIso.leftDerived_hom, NatIso.leftDerived_hom]
        exact (NatTrans.leftDerived_comp _ _ n).symm.trans
          ((congrArg (NatTrans.leftDerived · n) h).trans (NatTrans.leftDerived_comp _ _ n)))

/-- The component of `torSwapIso` at `X` and `Y` is that of `torIsoTor'`, followed by the left
derived functor of the braiding `- ⊗ Y ≅ Y ⊗ -` of the tensor product. -/
theorem torSwapIso_hom_app_app (n : ℕ) (X Y : ModuleCat.{u} R) :
    ((torSwapIso R n).hom.app X).app Y = ((torIsoTor' R n).hom.app X).app Y ≫
      (NatIso.leftDerived (BraidedCategory.tensorLeftIsoTensorRight Y).symm n).hom.app X :=
  (rfl)

end TauCeti
