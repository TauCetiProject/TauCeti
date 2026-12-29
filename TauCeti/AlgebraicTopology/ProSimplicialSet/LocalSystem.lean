/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import TauCeti.AlgebraicTopology.ProSimplicialSet.Pointed
public import TauCeti.CategoryTheory.Pro.TwoColimit

/-!
# Local systems on pro-simplicial sets

A local system with values in a category `D` on a simplicial set `T` is a functor from the
fundamental groupoid of its geometric realization `|T|` to `D`; local systems pull back along maps
of simplicial sets by precomposition (`TauCeti.ProSSet.levelLocalSystems`). For `D = ModuleCat R`
these are the local coefficient systems `TauCeti.LocalCoefficientSystem R |T|`, and for `D` the
category of groups or of abelian groups they are the coefficients carried by homotopy groups.

A local system on a pro-simplicial set `X = (X_i)` is a local system on one level `X_i`, modulo
pullback to later levels, and its morphisms are given at a common later level, modulo pullback
to still later levels (Isaksen). This is the filtered 2-colimit `TauCeti.Pro.TwoColimit` of the
categories of local systems on the levels, formed on the chosen presentation of `X`
(`TauCeti.ProSSet.LocalSystem`). By the presentation-independence of the 2-colimit, every
presentation `F` of `X` gives an equivalent category (`TauCeti.ProSSet.LocalSystem.mkEquiv`).

Local systems pull back along every morphism of pro-simplicial sets, not only along levelwise
maps (`TauCeti.ProSSet.LocalSystem.pullback`), compatibly with identities and composition up to
natural isomorphism. On a constant pro-simplicial set they are the local systems on the
simplicial set (`TauCeti.ProSSet.LocalSystem.constEquiv`).

## References

* D. C. Isaksen, *A model structure on the category of pro-simplicial sets*, Trans. Amer. Math.
  Soc. 353 (2001), §§4–6.
-/

public section

noncomputable section

open CategoryTheory Opposite
open TauCeti.CategoryTheory.FilteredTwoColimit (IsCanonical)

universe w' w u

namespace TauCeti.ProSSet

variable (D : Type w) [Category.{w'} D]

/-- Local systems with values in `D` on simplicial sets: a local system on `T` is a functor from the
fundamental groupoid of the geometric realization `|T|` to `D`, and a map of simplicial sets acts by
precomposition with the induced functor of fundamental groupoids. -/
-- Exposed: the objects of `levelLocalSystems D` are used as functors out of fundamental groupoids.
@[expose]
def levelLocalSystems : SSet.{u}ᵒᵖ ⥤ Cat.{max u w', max u w w'} where
  obj T := Cat.of (FundamentalGroupoid (SSet.toTop.obj T.unop) ⥤ D)
  map f := ((Functor.whiskeringLeft _ _ D).obj
    (FundamentalGroupoid.map (SSet.toTop.map f.unop).hom)).toCatHom
  map_id T := Cat.Hom.ext (by
    rw [unop_id, SSet.toTop.map_id, TopCat.hom_id, FundamentalGroupoid.map_id,
      Functor.toCatHom_toFunctor, Functor.whiskeringLeft_obj_id, Cat.Hom.id_toFunctor]
    -- The goal is `𝟭 C = 𝟭 (Cat.of C)`. The carrier of `Cat.of C` is `C` by definition
    -- (`Cat.of_α`), but rewriting it is not type-correct because the category instance of `𝟭`
    -- depends on it.
    rfl)
  map_comp f g := Cat.Hom.ext (by
    rw [unop_comp, SSet.toTop.map_comp, TopCat.hom_comp, FundamentalGroupoid.map_comp,
      Functor.toCatHom_toFunctor, Functor.whiskeringLeft_obj_comp, Cat.Hom.comp_toFunctor,
      Functor.toCatHom_toFunctor, Functor.toCatHom_toFunctor])

/-- The local systems on `T` are the functors from the fundamental groupoid of `|T|`. -/
@[simp]
theorem levelLocalSystems_obj (T : SSet.{u}ᵒᵖ) :
    (levelLocalSystems D).obj T = Cat.of (FundamentalGroupoid (SSet.toTop.obj T.unop) ⥤ D) :=
  (rfl)

/-- Pullback of local systems along a map of simplicial sets is precomposition with the induced
functor of fundamental groupoids. -/
@[simp]
theorem levelLocalSystems_map_toFunctor {S T : SSet.{u}ᵒᵖ} (f : S ⟶ T) :
    ((levelLocalSystems D).map f).toFunctor =
      (Functor.whiskeringLeft _ _ D).obj (FundamentalGroupoid.map (SSet.toTop.map f.unop).hom) :=
  (rfl)

/-- The category of local systems with values in `D` on a pro-simplicial set `X`: the filtered
2-colimit of the categories of local systems on the levels of the chosen presentation of `X`, along
pullback. -/
abbrev LocalSystem (X : ProSSet.{u}) : Type _ :=
  Pro.TwoColimit (levelLocalSystems.{w', w, u} D) X.diagram

namespace LocalSystem

variable {D}

/-- **Local systems for a presentation.** The local systems on the pro-simplicial set presented
by a diagram `F` are the filtered 2-colimit of the local systems on the levels `F i`. -/
def mkEquiv {I : Type u} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SSet.{u}) :
    Pro.TwoColimit (levelLocalSystems.{w', w, u} D) F ≌ LocalSystem D (Pro.mk F) :=
  Pro.TwoColimit.equivOfIso _ (Pro.mkDiagramIso (Pro.mk F))

/-- The functor of `TauCeti.ProSSet.LocalSystem.mkEquiv` is pullback along the comparison of the
presentation `F` with the chosen presentation of `Pro.mk F`. -/
@[simp]
theorem mkEquiv_functor {I : Type u} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SSet.{u}) :
    (mkEquiv (D := D) F).functor =
      Pro.TwoColimit.pullback _ (Pro.mkDiagramIso (Pro.mk F)).hom :=
  Pro.TwoColimit.equivOfIso_functor _

/-- The inverse of `TauCeti.ProSSet.LocalSystem.mkEquiv` is pullback along the inverse comparison
of the presentation `F` with the chosen presentation of `Pro.mk F`. -/
@[simp]
theorem mkEquiv_inverse {I : Type u} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SSet.{u}) :
    (mkEquiv (D := D) F).inverse =
      Pro.TwoColimit.pullback _ (Pro.mkDiagramIso (Pro.mk F)).inv :=
  Pro.TwoColimit.equivOfIso_inverse _

/-- Pullback of local systems along a morphism of pro-simplicial sets. -/
def pullback {X Y : ProSSet.{u}} (f : X ⟶ Y) : LocalSystem D Y ⥤ LocalSystem D X :=
  Pro.TwoColimit.pullback _ (X.mkDiagramIso.hom ≫ f ≫ Y.mkDiagramIso.inv)

/-- Pullback of local systems along `f` is pullback, in the sense of
`TauCeti.Pro.TwoColimit.pullback`, along the morphism of the chosen presentations given by `f`. -/
theorem pullback_eq {X Y : ProSSet.{u}} (f : X ⟶ Y) :
    pullback (D := D) f =
      Pro.TwoColimit.pullback _ (X.mkDiagramIso.hom ≫ f ≫ Y.mkDiagramIso.inv) :=
  (rfl)

variable (D) in
/-- Pullback of local systems along the identity is the identity functor. -/
def pullbackId (X : ProSSet.{u}) : pullback (D := D) (𝟙 X) ≅ 𝟭 (LocalSystem D X) :=
  Pro.TwoColimit.pullbackCongr (by rw [Category.id_comp, Iso.hom_inv_id]) ≪≫
    Pro.TwoColimit.pullbackId _ _

/-- The components of `TauCeti.ProSSet.LocalSystem.pullbackId` are canonical. -/
@[simp, grind ←]
theorem isCanonical_pullbackId_hom_app (X : ProSSet.{u}) (A : LocalSystem D X) :
    IsCanonical ((pullbackId D X).hom.app A) :=
  (Pro.TwoColimit.isCanonical_pullbackCongr_hom_app _ A).comp
    (Pro.TwoColimit.isCanonical_pullbackId_hom_app _)

/-- Pullback of local systems along a composite is the composite of the pullbacks. -/
def pullbackComp {X Y Z : ProSSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (D := D) (f ≫ g) ≅ pullback g ⋙ pullback f :=
  Pro.TwoColimit.pullbackCongr (by simp) ≪≫ Pro.TwoColimit.pullbackComp _ _

/-- The components of `TauCeti.ProSSet.LocalSystem.pullbackComp` are canonical. -/
@[simp, grind ←]
theorem isCanonical_pullbackComp_hom_app {X Y Z : ProSSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : LocalSystem D Z) : IsCanonical ((pullbackComp f g).hom.app A) :=
  (Pro.TwoColimit.isCanonical_pullbackCongr_hom_app _ A).comp
    (Pro.TwoColimit.isCanonical_pullbackComp_hom_app _ _ _)

/-- Pullback along an isomorphism of pro-simplicial sets is an equivalence of the categories of
local systems. -/
instance isEquivalence_pullback {X Y : ProSSet.{u}} (f : X ⟶ Y) [IsIso f] :
    (pullback (D := D) f).IsEquivalence :=
  inferInstanceAs (Pro.TwoColimit.pullback _ _).IsEquivalence

variable (D) in
/-- **Local systems on a constant pro-simplicial set.** The local systems on the constant
pro-object on a simplicial set `T` are the local systems on `T`. -/
def constEquiv (T : SSet.{u}) :
    LocalSystem D (Pro.const.obj T) ≌ (FundamentalGroupoid (SSet.toTop.obj T) ⥤ D) :=
  (Pro.TwoColimit.equivOfIso _ (Pro.mkDiagramIso _ ≪≫
    (Pro.mkConstIso (I := (Discrete PUnit.{u + 1})ᵒᵖ) T).symm)).symm.trans
      (Pro.TwoColimit.constEquiv (levelLocalSystems.{w', w, u} D) T)

/-- The functor of `TauCeti.ProSSet.LocalSystem.constEquiv`: pullback to the constant presentation
of `Pro.const.obj T`, followed by `TauCeti.Pro.TwoColimit.constEquiv`. -/
theorem constEquiv_functor (T : SSet.{u}) :
    (constEquiv D T).functor =
      Pro.TwoColimit.pullback _ (Pro.mkDiagramIso _ ≪≫
        (Pro.mkConstIso (I := (Discrete PUnit.{u + 1})ᵒᵖ) T).symm).inv ⋙
        (Pro.TwoColimit.constEquiv (levelLocalSystems.{w', w, u} D) T).functor :=
  -- The functor of `e.symm.trans e'` is `e.inverse ⋙ e'.functor` by definition.
  congrArg (· ⋙ _) (Pro.TwoColimit.equivOfIso_inverse _)

/-- The inverse of `TauCeti.ProSSet.LocalSystem.constEquiv`: the inverse of
`TauCeti.Pro.TwoColimit.constEquiv`, which is realized by every stage functor
(`TauCeti.Pro.TwoColimit.ιIsoConstEquivInverse`), followed by pullback from the constant
presentation of `Pro.const.obj T`. -/
theorem constEquiv_inverse (T : SSet.{u}) :
    (constEquiv D T).inverse =
      (Pro.TwoColimit.constEquiv (levelLocalSystems.{w', w, u} D) T).inverse ⋙
        Pro.TwoColimit.pullback _ (Pro.mkDiagramIso _ ≪≫
          (Pro.mkConstIso (I := (Discrete PUnit.{u + 1})ᵒᵖ) T).symm).hom :=
  -- The inverse of `e.symm.trans e'` is `e'.inverse ⋙ e.functor` by definition.
  congrArg (_ ⋙ ·) (Pro.TwoColimit.equivOfIso_functor _)

end LocalSystem

end TauCeti.ProSSet
