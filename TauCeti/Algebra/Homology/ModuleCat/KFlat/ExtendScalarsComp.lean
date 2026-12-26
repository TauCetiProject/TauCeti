/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.RestrictScalars
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Unitality and transitivity of derived extension of scalars

For homomorphisms `f : R →+* S` and `g : S →+* T` of commutative rings, derived extension of scalars
along `g.comp f` is derived extension of scalars along `f` followed by the one along `g`:
`M ⊗^L_R T ≅ (M ⊗^L_R S) ⊗^L_S T`, naturally in `M` in `D(R)`. Both functors are left adjoint to
restriction of scalars along `g.comp f`, and the isomorphism is the resulting one. In the same way,
derived extension of scalars along the identity of `R` is the identity functor of `D(R)`.

## Main definitions

* `TauCeti.derivedExtendScalarsComp`: the isomorphism for a composite.
* `TauCeti.derivedExtendScalarsId`: the isomorphism for the identity.
* `TauCeti.derivedExtendScalarsCompAdj`: the composite adjunction defining it, with its unit and
  hom-set bijection described by `TauCeti.derivedExtendScalarsCompAdj_unit_app` and
  `TauCeti.derivedExtendScalarsCompAdj_homEquiv_apply`.

## Main results

* `TauCeti.homEquiv_derivedExtendScalarsComp_hom_app`: it is compatible with the units of the
  adjunctions, which determines it.
* `TauCeti.unit_derivedExtendScalarsComp_hom_app` and
  `TauCeti.derivedExtendScalarsComp_hom_app_counit`: the same compatibility in rewriting form, with
  the units and with the counits.
* `TauCeti.unit_derivedExtendScalarsId_hom_app` and
  `TauCeti.derivedExtendScalarsId_hom_app_counit`: the isomorphism for the identity is compatible
  with the units and with the counits.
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

section Id

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{u} R)]

/-- The identity functor of `D(R)` is left adjoint to restriction of scalars along the identity
of `R`. -/
def derivedExtendScalarsIdAdj :
    𝟭 (DerivedCategory (ModuleCat.{u} R)) ⊣
      (ModuleCat.restrictScalars.{u} (RingHom.id R)).mapDerivedCategory :=
  Adjunction.id.ofNatIsoRight (restrictScalarsIdMapDerivedCategoryIso R).symm

/-- The unit of `derivedExtendScalarsIdAdj` is the comparison of the identity with restriction of
scalars along the identity. -/
@[simp, reassoc]
theorem derivedExtendScalarsIdAdj_unit_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsIdAdj R).unit.app M =
      (restrictScalarsIdMapDerivedCategoryIso R).inv.app M := by
  rw [derivedExtendScalarsIdAdj, Adjunction.ofNatIsoRight_unit]
  simp

/-- The counit of `derivedExtendScalarsIdAdj` is the comparison of restriction of scalars along the
identity with the identity. -/
@[simp, reassoc]
theorem derivedExtendScalarsIdAdj_counit_app (N : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsIdAdj R).counit.app N =
      (restrictScalarsIdMapDerivedCategoryIso R).hom.app N := by
  rw [derivedExtendScalarsIdAdj, Adjunction.ofNatIsoRight_counit]
  simp

/-- **Derived extension of scalars along the identity** is the identity functor. -/
def derivedExtendScalarsId :
    derivedExtendScalars.{u, w₁, w₁} (RingHom.id R) ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  (derivedExtendScalarsAdj (RingHom.id R)).leftAdjointUniq (derivedExtendScalarsIdAdj R)

/-- The unit along the identity of `R`, followed by the image of `derivedExtendScalarsId`, is the
unit of `derivedExtendScalarsIdAdj`. -/
@[reassoc (attr := simp)]
theorem unit_derivedExtendScalarsId_hom_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsAdj (RingHom.id R)).unit.app M ≫
        (ModuleCat.restrictScalars.{u} (RingHom.id R)).mapDerivedCategory.map
          ((derivedExtendScalarsId R).hom.app M) =
      (derivedExtendScalarsIdAdj R).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app ..

/-- The isomorphism `derivedExtendScalarsId`, followed by the comparison of restriction of scalars
along the identity with the identity, is the counit along the identity of `R`. -/
@[reassoc (attr := simp)]
theorem derivedExtendScalarsId_hom_app_counit (N : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtendScalarsId R).hom.app
          ((ModuleCat.restrictScalars.{u} (RingHom.id R)).mapDerivedCategory.obj N) ≫
        (restrictScalarsIdMapDerivedCategoryIso R).hom.app N =
      (derivedExtendScalarsAdj (RingHom.id R)).counit.app N := by
  rw [← derivedExtendScalarsIdAdj_counit_app]
  exact Adjunction.leftAdjointUniq_hom_app_counit ..

end Id

end TauCeti
