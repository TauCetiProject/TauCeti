/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Limits.Cones

/-!
# Stage functors of a pseudofunctor

A diagram `D : I ⥤ B` and a category-valued pseudofunctor on `LocallyDiscrete B` give a
category at each stage `i` and a transition functor along each arrow of `I`, with the unit and
composition comparisons of the pseudofunctor. A cocone over `D` adds the base change from each
stage to the cone point, and its comparison with a transition followed by base change.

These are the functors on the stage categories themselves. The presheaf-domain functors used for
stage recovery are their opposites.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

namespace CategoryTheory.Pseudofunctor

universe v u

variable {I B : Type*} [Category I] [Category B]
variable (F : LocallyDiscrete B ⥤ᵖ Cat.{v, u})

section Stage

variable (D : I ⥤ B)

/-- The category-valued transition along an arrow of the index category. -/
abbrev stageFunctor {i j : I} (a : i ⟶ j) :
    F.obj (.mk (D.obj i)) ⥤ F.obj (.mk (D.obj j)) :=
  (F.map (D.map a).toLoc).toFunctor

/-- The unit comparison for the category-valued transition. -/
abbrev stageFunctorId (i : I) : F.stageFunctor D (𝟙 i) ≅ 𝟭 (F.obj (.mk (D.obj i))) :=
  Cat.Hom.toNatIso (F.mapId' (D.map (𝟙 i)).toLoc (congrArg Quiver.Hom.toLoc (D.map_id i)))

/-- The pseudofunctor's comparison from a composite transition to its factors. -/
abbrev stageFunctorComp {i j k : I} (a : i ⟶ j) (b : j ⟶ k) :
    F.stageFunctor D (a ≫ b) ≅ F.stageFunctor D a ⋙ F.stageFunctor D b :=
  Cat.Hom.toNatIso (F.mapComp' (D.map a).toLoc (D.map b).toLoc (D.map (a ≫ b)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm))

/-- The pseudofunctor comparison for a specified factorization of a stage arrow. -/
abbrev stageFunctorFactorization {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (r : i ⟶ k) (hr : a ≫ b = r) :
    F.stageFunctor D r ≅ F.stageFunctor D a ⋙ F.stageFunctor D b :=
  Cat.Hom.toNatIso (F.mapComp' (D.map a).toLoc (D.map b).toLoc (D.map r).toLoc
    (congrArg Quiver.Hom.toLoc ((D.map_comp a b).symm.trans (congrArg D.map hr))))

end Stage

section Limit

variable {D : I ⥤ B} (c : Cocone D)

/-- The base change from a stage to the cone point. -/
abbrev stageLimitFunctor (i : I) :
    F.obj (.mk (D.obj i)) ⥤ F.obj (.mk c.pt) :=
  (F.map (c.ι.app i).toLoc).toFunctor

/-- The comparison from a stage transition followed by base change to the direct
base change to the cone point. -/
abbrev stageLimitFunctorIso {i j : I} (a : i ⟶ j) :
    F.stageFunctor D a ⋙ F.stageLimitFunctor c j ≅ F.stageLimitFunctor c i :=
  (Cat.Hom.toNatIso
    (F.mapComp' (D.map a).toLoc (c.ι.app j).toLoc (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (c.w a)))).symm

/-- Base change along an identity removes its unit comparison. -/
@[reassoc]
theorem stageLimitFunctorIso_id_hom (i : I) (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctorIso c (𝟙 i)).hom.app V =
      (F.stageLimitFunctor c i).map ((F.stageFunctorId D i).hom.app V) := by
  apply (cancel_epi ((F.stageLimitFunctorIso c (𝟙 i)).inv.app V)).mp
  rw [Iso.inv_hom_id_app]
  exact (F.mapComp'_hom_app_comp_map_mapId'_hom_app (D.map (𝟙 i)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id i)) (c.ι.app i).toLoc
    (congrArg Quiver.Hom.toLoc (c.w (𝟙 i))) V).symm

/-- Base-change comparisons compose along a pair of stage arrows. -/
@[reassoc]
theorem stageLimitFunctorIso_comp {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctor c k).map ((F.stageFunctorComp D a b).hom.app V) ≫
        (F.stageLimitFunctorIso c b).hom.app ((F.stageFunctor D a).obj V) ≫
        (F.stageLimitFunctorIso c a).hom.app V =
      (F.stageLimitFunctorIso c (a ≫ b)).hom.app V := by
  have h : (F.stageLimitFunctorIso c (a ≫ b)).inv.app V ≫
        (F.stageLimitFunctor c k).map ((F.stageFunctorComp D a b).hom.app V) =
      (F.stageLimitFunctorIso c a).inv.app V ≫
        (F.stageLimitFunctorIso c b).inv.app ((F.stageFunctor D a).obj V) :=
    F.mapComp'_hom_app_comp_map_mapComp'_hom_app
      (D.map a).toLoc (D.map b).toLoc (c.ι.app k).toLoc (D.map (a ≫ b)).toLoc
      (c.ι.app j).toLoc (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm)
      (congrArg Quiver.Hom.toLoc (c.w b))
      (congrArg Quiver.Hom.toLoc (c.w (a ≫ b)))
      (congrArg Quiver.Hom.toLoc (c.w a)) V
  apply (cancel_epi ((F.stageLimitFunctorIso c (a ≫ b)).inv.app V)).mp
  simp only [reassoc_of% h, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]

/-- Base-change comparisons compose along a specified factorization of a stage arrow. -/
@[reassoc]
theorem stageLimitFunctorIso_factor {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (r : i ⟶ k) (hr : a ≫ b = r) (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctor c k).map ((F.stageFunctorFactorization D a b r hr).hom.app V) ≫
        (F.stageLimitFunctorIso c b).hom.app ((F.stageFunctor D a).obj V) ≫
        (F.stageLimitFunctorIso c a).hom.app V =
      (F.stageLimitFunctorIso c r).hom.app V := by
  subst r
  exact F.stageLimitFunctorIso_comp c a b V

end Limit

end CategoryTheory.Pseudofunctor
