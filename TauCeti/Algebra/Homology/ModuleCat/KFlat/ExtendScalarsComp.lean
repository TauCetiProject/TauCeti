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
* `TauCeti.derivedExtendScalarsCompAdj`: the composite adjunction defining it, with its unit and
  hom-set bijection described by `TauCeti.derivedExtendScalarsCompAdj_unit_app` and
  `TauCeti.derivedExtendScalarsCompAdj_homEquiv_apply`.

## Main results

* `TauCeti.homEquiv_derivedExtendScalarsComp_hom_app`: it is compatible with the units of the
  adjunctions, which determines it.
* `TauCeti.unit_derivedExtendScalarsComp_hom_app` and
  `TauCeti.derivedExtendScalarsComp_hom_app_counit`: the same compatibility in rewriting form, with
  the units and with the counits.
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

/-- The hom-set bijection of `derivedExtendScalarsCompAdj` is the composite of the bijections
along `g` and along `f`, followed by the comparison of derived restrictions of scalars. -/
theorem derivedExtendScalarsCompAdj_homEquiv_apply {M : DerivedCategory (ModuleCat.{u} R)}
    {N : DerivedCategory (ModuleCat.{u} T)}
    (φ : (derivedExtendScalars g).obj ((derivedExtendScalars f).obj M) ⟶ N) :
    (derivedExtendScalarsCompAdj f g).homEquiv M N φ =
      (derivedExtendScalarsAdj f).homEquiv _ _ ((derivedExtendScalarsAdj g).homEquiv _ _ φ) ≫
        (Functor.mapDerivedCategoryCompIso _ _).hom.app N ≫
        (NatTrans.mapDerivedCategory (ModuleCat.restrictScalarsComp.{u} f g).inv).app N := by
  simp [derivedExtendScalarsCompAdj, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv]

/-- The unit of `derivedExtendScalarsCompAdj` is the unit along `f` followed by the image of the
unit along `g`, then the comparison of derived restrictions of scalars. -/
@[simp, reassoc]
theorem derivedExtendScalarsCompAdj_unit_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsCompAdj f g).unit.app M =
      (derivedExtendScalarsAdj f).unit.app M ≫
        (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.map
          ((derivedExtendScalarsAdj g).unit.app ((derivedExtendScalars f).obj M)) ≫
        (Functor.mapDerivedCategoryCompIso _ _).hom.app _ ≫
        (NatTrans.mapDerivedCategory (ModuleCat.restrictScalarsComp.{u} f g).inv).app _ := by
  rw [← Adjunction.homEquiv_id, derivedExtendScalarsCompAdj_homEquiv_apply]
  simp only [Functor.comp_obj, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.assoc]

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

/-- The unit along `g.comp f` followed by the image of the transitivity isomorphism is the unit of
`derivedExtendScalarsCompAdj`. -/
@[reassoc (attr := simp)]
theorem unit_derivedExtendScalarsComp_hom_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsAdj (g.comp f)).unit.app M ≫
        (ModuleCat.restrictScalars.{u} (g.comp f)).mapDerivedCategory.map
          ((derivedExtendScalarsComp.{w₁, w₂, w₃} f g).hom.app M) =
      (derivedExtendScalarsCompAdj f g).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app ..

/-- The transitivity isomorphism followed by the counit of `derivedExtendScalarsCompAdj` is the
counit along `g.comp f`. -/
@[reassoc (attr := simp)]
theorem derivedExtendScalarsComp_hom_app_counit (N : DerivedCategory (ModuleCat.{u} T)) :
    (derivedExtendScalarsComp.{w₁, w₂, w₃} f g).hom.app
          ((ModuleCat.restrictScalars.{u} (g.comp f)).mapDerivedCategory.obj N) ≫
        (derivedExtendScalarsCompAdj f g).counit.app N =
      (derivedExtendScalarsAdj (g.comp f)).counit.app N :=
  Adjunction.leftAdjointUniq_hom_app_counit ..

end TauCeti
