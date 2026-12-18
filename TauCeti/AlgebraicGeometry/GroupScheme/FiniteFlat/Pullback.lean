/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Iterated pullback of finite locally free commutative group schemes

The identity and composition isomorphisms for base change compare restrictions of a group
scheme to different charts of its base. On group objects they are induced by
`Over.pullbackId` and `Over.mapGrpPullbackComp`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {S T U : Scheme.{u}}

namespace AlgebraicGeometry.Scheme

/-- Pullback along the identity is naturally isomorphic to the identity functor. -/
noncomputable def baseChangeFunctorIdIso (S : Scheme.{u}) :
    baseChangeFunctor (𝟙 S) ≅ 𝟭 (FiniteFlatCommGroupScheme S) :=
  Functor.fullyFaithfulCancelRight (toGrp S) <|
    baseChangeFunctorCompToGrpIso (𝟙 S) ≪≫
      Functor.isoWhiskerLeft (toGrp S)
        (Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso)

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

/-- On group objects, the identity comparison is induced by the pullback identity. -/
@[simp]
theorem baseChangeFunctorIdIso_hom_app_hom (G : FiniteFlatCommGroupScheme S) :
    (S.baseChangeFunctorIdIso.hom.app G).hom =
      eqToHom (G.grpMk_baseChange (𝟙 S)) ≫
      (Functor.mapGrpNatIso Over.pullbackId).hom.app ((toGrp S).obj G) ≫
      Functor.mapGrpIdIso.hom.app ((toGrp S).obj G) := by
  simp [Scheme.baseChangeFunctorIdIso]

/-- On group objects, the inverse identity comparison is induced by the pullback identity. -/
@[simp]
theorem baseChangeFunctorIdIso_inv_app_hom (G : FiniteFlatCommGroupScheme S) :
    (S.baseChangeFunctorIdIso.inv.app G).hom =
      Functor.mapGrpIdIso.inv.app ((toGrp S).obj G) ≫
      (Functor.mapGrpNatIso Over.pullbackId).inv.app ((toGrp S).obj G) ≫
      eqToHom (G.grpMk_baseChange (𝟙 S)).symm := by
  simp [Scheme.baseChangeFunctorIdIso]

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

namespace AlgebraicGeometry.Scheme.Hom

/-- Pullback along a composite agrees naturally with successive pullbacks. -/
noncomputable def baseChangeFunctorCompIso (f : U ⟶ T) (g : T ⟶ S) :
    baseChangeFunctor (f ≫ g) ≅ baseChangeFunctor g ⋙ baseChangeFunctor f :=
  Functor.fullyFaithfulCancelRight (toGrp U) <|
    baseChangeFunctorCompToGrpIso (f ≫ g) ≪≫
      Functor.isoWhiskerLeft (toGrp S) (Over.mapGrpPullbackComp f g) ≪≫
      Functor.isoWhiskerRight (baseChangeFunctorCompToGrpIso g).symm (Over.pullback f).mapGrp ≪≫
      Functor.isoWhiskerLeft (baseChangeFunctor g) (baseChangeFunctorCompToGrpIso f).symm

/-- The composition comparison on group objects is induced by iterated pullback. -/
@[simp]
theorem baseChangeFunctorCompIso_hom_app_hom (f : U ⟶ T) (g : T ⟶ S)
    (G : FiniteFlatCommGroupScheme S) :
    ((baseChangeFunctorCompIso f g).hom.app G).hom =
      eqToHom (G.grpMk_baseChange (f ≫ g)) ≫
      (Over.mapGrpPullbackComp f g).hom.app ((toGrp S).obj G) ≫
      (Over.pullback f).mapGrp.map (eqToHom (G.grpMk_baseChange g).symm) ≫
      eqToHom (((baseChangeFunctor g).obj G).grpMk_baseChange f).symm := by
  simp [baseChangeFunctorCompIso]

/-- The inverse composition comparison on group objects is induced by iterated pullback. -/
@[simp]
theorem baseChangeFunctorCompIso_inv_app_hom (f : U ⟶ T) (g : T ⟶ S)
    (G : FiniteFlatCommGroupScheme S) :
    ((baseChangeFunctorCompIso f g).inv.app G).hom =
      eqToHom (((baseChangeFunctor g).obj G).grpMk_baseChange f) ≫
      (Over.pullback f).mapGrp.map (eqToHom (G.grpMk_baseChange g)) ≫
      (Over.mapGrpPullbackComp f g).inv.app ((toGrp S).obj G) ≫
      eqToHom (G.grpMk_baseChange (f ≫ g)).symm := by
  simp [baseChangeFunctorCompIso]

end AlgebraicGeometry.Scheme.Hom
