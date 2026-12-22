/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Hom
import TauCeti.CategoryTheory.Sites.Descent.Stackification.Prestackification

/-!
# Checks for sheafification on the big étale and fppf sites

On the slices of the big étale and fppf sites `Over S` of a scheme `S : Scheme.{u}`, presheaves with
values in `Type u` have a sheafification that inverts exactly the locally bijective morphisms.
Therefore the Hom-sheafification of a pseudofunctor on `Over S` with values in `Cat.{u, u + 1}`, and
the extended Hom torsors for the change of band of a gerbe, exist without further hypotheses.
-/

open CategoryTheory Bicategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.Examples

variable {S : Scheme.{u}} (U : Over S)

example : HasSheafify ((etaleTopology.over S).over U) (Type u) := inferInstance

example : ((etaleTopology.over S).over U).WEqualsLocallyBijective (Type u) := inferInstance

example : HasSheafify ((fppfTopology.over S).over U) (Type u) := inferInstance

example : ((fppfTopology.over S).over U).WEqualsLocallyBijective (Type u) := inferInstance

variable (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})

-- The Hom-sheafification of a pseudofunctor on the big étale or fppf site.
noncomputable example : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.Prestackification.prestackification (etaleTopology.over S) F

noncomputable example : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.Prestackification.prestackification (fppfTopology.over S) F

-- The extended Hom torsors for the change of band of a gerbe on the big étale or fppf site.
noncomputable example [F.IsGerbe (etaleTopology.over S)]
    {A B : Sheaf (etaleTopology.over S) AddCommGrpCat.{u}}
    (b : F.AbelianBanding (etaleTopology.over S) A) (φ : A ⟶ B) :
    (F.obj (.mk (op U)))ᵒᵖ × F.obj (.mk (op U)) ⥤
      Sheaf.Torsor ((abelianSheafToGrpSheaf ((etaleTopology.over S).over U)).obj
        (((etaleTopology.over S).overPullback AddCommGrpCat.{u} U).obj B)) :=
  b.changeBandHomFunctor φ U

noncomputable example [F.IsGerbe (fppfTopology.over S)]
    {A B : Sheaf (fppfTopology.over S) AddCommGrpCat.{u}}
    (b : F.AbelianBanding (fppfTopology.over S) A) (φ : A ⟶ B) :
    (F.obj (.mk (op U)))ᵒᵖ × F.obj (.mk (op U)) ⥤
      Sheaf.Torsor ((abelianSheafToGrpSheaf ((fppfTopology.over S).over U)).obj
        (((fppfTopology.over S).overPullback AddCommGrpCat.{u} U).obj B)) :=
  b.changeBandHomFunctor φ U

end TauCeti.Examples
