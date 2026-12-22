/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Transitivity of derived extension of scalars

For homomorphisms `f : R →+* S` and `g : S →+* T` of commutative rings, derived extension of scalars
along `g.comp f` is derived extension of scalars along `f` followed by the one along `g`:
`M ⊗^L_R T ≅ (M ⊗^L_R S) ⊗^L_S T`, naturally in `M` in `D(R)`. Both functors are left adjoint to
restriction of scalars along `g.comp f`, and the isomorphism is the resulting one.

## Main definitions

* `TauCeti.derivedExtendScalarsComp`: the isomorphism.

## Main results

* `TauCeti.homEquiv_derivedExtendScalarsComp_hom_app`: it is compatible with the units of the
  adjunctions, which determines it.
-/

public section

noncomputable section

open CategoryTheory

universe w₁ w₂ w₃ u

namespace TauCeti

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
  [HasDerivedCategory.{w₁} (ModuleCat.{u} R)] [HasDerivedCategory.{w₂} (ModuleCat.{u} S)]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} T)]

/-- Successive derived extension of scalars along `f` and `g` is left adjoint to restriction of
scalars along `g.comp f`. -/
def derivedExtendScalarsCompAdj :
    derivedExtendScalars.{u, w₁, w₂} f ⋙ derivedExtendScalars.{u, w₂, w₃} g ⊣
      (ModuleCat.restrictScalars.{u} (g.comp f)).mapDerivedCategory :=
  ((derivedExtendScalarsAdj f).comp (derivedExtendScalarsAdj g)).ofNatIsoRight
    (Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategory (ModuleCat.restrictScalarsComp.{u} f g).symm)

/-- **Transitivity of derived extension of scalars**: `M ⊗^L_R T ≅ (M ⊗^L_R S) ⊗^L_S T`, naturally
in the object `M` of `D(R)`. -/
def derivedExtendScalarsComp :
    derivedExtendScalars.{u, w₁, w₃} (g.comp f) ≅
      derivedExtendScalars.{u, w₁, w₂} f ⋙ derivedExtendScalars.{u, w₂, w₃} g :=
  (derivedExtendScalarsAdj (g.comp f)).leftAdjointUniq (derivedExtendScalarsCompAdj f g)

/-- The transitivity isomorphism is adjoint to the unit of `derivedExtendScalarsCompAdj`. -/
theorem homEquiv_derivedExtendScalarsComp_hom_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsAdj (g.comp f)).homEquiv _ _
        ((derivedExtendScalarsComp.{w₁, w₂, w₃} f g).hom.app M) =
      (derivedExtendScalarsCompAdj f g).unit.app M :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app ..

end TauCeti
