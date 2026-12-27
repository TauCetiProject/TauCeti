/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper

/-!
# The stalk and skyscraper adjunction for modules

For a sheaf of commutative rings `R` on a topological space `X` and a point `x` of `X`,
`TauCeti.SheafOfModules.skyscraperFunctor` sends modules over `R_x` to sheaves of `R`-modules.
The adjunction `TauCeti.SheafOfModules.stalkSkyscraperAdjunction` makes taking stalks a left
adjoint, so it preserves coproducts, including those in the degrees of a total tensor complex.

## References

* [Scholze, *Étale cohomology of diamonds*], §17, Lemma 17.7, for the tensor comparison.
* `TauCeti.SheafOfModules.skyscraperHomEquiv` and `skyscraperStalkEquiv` for the module maps.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti.SheafOfModules

noncomputable section

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)


-- This is the map formula for the specific construction of skyscraperFunctor below.
/-- A morphism of skyscrapers induced by a linear map acts on the value at the point. -/
private lemma map_apply
    {T V : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)}
    (f : T ⟶ V) (U : (Opens X)ᵒᵖ)
    (s : (skyscraper R x T).val.obj U) (p : PLift (x ∈ U.unop)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      skyscraper_val]
    ((skyscraperHomEquiv x V (skyscraper R x T)
      (f.hom.comp (skyscraperStalkEquiv R x T).toLinearMap)).val.app U s p = f (s p)) := by
  exact (skyscraperHomEquiv_apply_val_app_apply x V (skyscraper R x T)
    (f.hom.comp (skyscraperStalkEquiv R x T).toLinearMap) U s p).trans
    (congrArg f (skyscraperStalkEquiv_germ (R := R) x T U.unop p.down s))

/-- The skyscraper functor at `x` sends an `R_x`-module to the corresponding skyscraper sheaf. -/
-- Expose the object and map to compute their sections over opens.
@[expose] def skyscraperFunctor :
    ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x) ⥤
    _root_.SheafOfModules.{u} (ringCatSheaf R) where
  obj T := skyscraper R x T
  map {T V} f := skyscraperHomEquiv x V (skyscraper R x T)
    (f.hom.comp (skyscraperStalkEquiv R x T).toLinearMap)
  map_id T := by
    apply _root_.SheafOfModules.Hom.ext
    apply _root_.PresheafOfModules.Hom.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext p
    exact map_apply R x (𝟙 T) U s p
  map_comp f g := by
    apply _root_.SheafOfModules.Hom.ext
    apply _root_.PresheafOfModules.Hom.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext p
    refine (map_apply R x (f ≫ g) U s p).trans ?_
    exact ((map_apply R x g U _ p).trans (congrArg g (map_apply R x f U s p))).symm

/-- The object of the skyscraper functor at a module is the skyscraper with that value. -/
@[simp] lemma skyscraperFunctor_obj
    (T : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)) :
    (skyscraperFunctor R x).obj T = skyscraper R x T := (rfl)

/-- On an open containing `x`, the induced map applies the module morphism to the value at `x`. -/
@[simp] lemma skyscraperFunctor_map_val_app_apply
    {T V : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)}
    (f : T ⟶ V)
    (U : (Opens X)ᵒᵖ) (s : (skyscraper R x T).val.obj U) (p : PLift (x ∈ U.unop)) :
    dsimp% only [skyscraperFunctor_obj, sheafCompose_obj_obj, Functor.comp_obj,
      CommRingCat.forgetToRingCat_obj, skyscraper_val]
    (((skyscraperFunctor R x).map f).val.app U s p = f (s p)) :=
  map_apply R x f U s p

variable {R x}

/-- Postcomposition with a module morphism corresponds to postcomposition with its skyscraper. -/
lemma skyscraperHomEquiv_naturality_right
    {T V : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)}
    (M : _root_.SheafOfModules.{u} (ringCatSheaf R))
    (g : (_root_.SheafOfModules.stalkFunctor R x).obj M ⟶ T) (f : T ⟶ V) :
    skyscraperHomEquiv x V M (g ≫ f).hom =
      skyscraperHomEquiv x T M g.hom ≫ (skyscraperFunctor R x).map f := by
  apply _root_.SheafOfModules.Hom.ext
  apply _root_.PresheafOfModules.Hom.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  funext p
  exact (skyscraperHomEquiv_apply_val_app_apply x V M (g ≫ f).hom U s p).trans
    ((skyscraperFunctor_map_val_app_apply R x f U _ p).trans
      (congrArg f (skyscraperHomEquiv_apply_val_app_apply x T M g.hom U s p))).symm

variable (R x)

/-- Taking the stalk at `x` is left adjoint to the skyscraper functor at `x`. -/
def stalkSkyscraperAdjunction :
    _root_.SheafOfModules.stalkFunctor R x ⊣ skyscraperFunctor R x :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun M T ↦ ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M)
    homEquiv_naturality_left_symm := by
      intro M N T β α
      let e : ((_root_.SheafOfModules.stalkFunctor R x).obj M ⟶ T) ≃
          (M ⟶ skyscraper R x T) := ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M)
      symm
      refine e.eq_symm_apply.mpr ?_
      exact (skyscraperHomEquiv_naturality_left x T N β
        ((skyscraperHomEquiv x T N).symm α)).trans
        (congrArg (β ≫ ·) ((skyscraperHomEquiv x T N).apply_symm_apply α))
    homEquiv_naturality_right := fun {M} {_} {_} g f ↦
      skyscraperHomEquiv_naturality_right (R := R) (x := x) M g f }

/-- The adjunction sends a stalk morphism to the skyscraper morphism of its linear map. -/
lemma stalkSkyscraperAdjunction_homEquiv_apply
    (M : _root_.SheafOfModules.{u} (ringCatSheaf R))
    (T : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x))
    (g : (_root_.SheafOfModules.stalkFunctor R x).obj M ⟶ T) :
    (stalkSkyscraperAdjunction R x).homEquiv M T g = skyscraperHomEquiv x T M g.hom := by
  rw [stalkSkyscraperAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The stalk functor is a left adjoint and hence preserves all small colimits. -/
instance isLeftAdjoint_stalkFunctor : (_root_.SheafOfModules.stalkFunctor R x).IsLeftAdjoint :=
  (stalkSkyscraperAdjunction R x).isLeftAdjoint

end

end TauCeti.SheafOfModules

