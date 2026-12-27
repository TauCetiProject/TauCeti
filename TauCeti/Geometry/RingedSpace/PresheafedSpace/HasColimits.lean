/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.PresheafedSpace.HasColimits
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

/-!
# Sections of colimits of presheafed spaces

The structure presheaf of a colimit `X` of a diagram `F` of presheafed spaces is the limit of the
pushforwards to `X` of the structure presheaves of the `F j`
(`AlgebraicGeometry.PresheafedSpace.colimitCocone`). Pushforwards and limits of sheaves are
sheaves, so if every `F j` has a sheaf structure presheaf, so does every colimit of `F`. This is
the statement behind Mathlib's instance that the forgetful functor from sheafed spaces to
presheafed spaces creates colimits, phrased for an arbitrary colimit cocone of presheafed spaces,
so that it applies to colimits constructed in other categories and transported to presheafed
spaces, such as glued spaces.

For a coequalizer `q : Y ⟶ Z` of two morphisms `f g : X ⟶ Y`, the sections of `𝒪_Z` over `U` are the
equalizer of the two maps `Γ(Y, q⁻¹ U) ⟶ Γ(X, f⁻¹ q⁻¹ U)` given by `f` and `g`. This is Mathlib's
`AlgebraicGeometry.PresheafedSpace.colimitPresheafObjIsoComponentwiseLimit` for a parallel pair,
again for an arbitrary colimit cocone. In particular `q` is a monomorphism on sections.

## Main definitions

* `AlgebraicGeometry.PresheafedSpace.isLimitSectionsForkOfIsColimitCofork`: the sections of a
  coequalizer of presheafed spaces are an equalizer.

## Main results

* `AlgebraicGeometry.PresheafedSpace.mono_c_app_of_isColimit_cofork`: the projection onto a
  coequalizer of presheafed spaces is a monomorphism on sections.
* `AlgebraicGeometry.PresheafedSpace.isSheaf_of_isColimit`: the structure presheaf of a colimit of
  presheafed spaces whose structure presheaves are sheaves is a sheaf.
-/

public section

open CategoryTheory Limits Opposite TopCat TopologicalSpace

namespace AlgebraicGeometry.PresheafedSpace

universe w w' v u

section Sheaf

variable {C : Type u} [Category.{v} C] {J : Type w} [Category.{w'} J]
  [HasColimitsOfShape J TopCat.{v}] [HasLimitsOfShape Jᵒᵖ C]

/-- **A colimit of sheafed spaces, computed among presheafed spaces, is a sheafed space.** If every
object of a diagram `F` of presheafed spaces has a sheaf structure presheaf, then so does the cocone
point of every colimit cocone of `F`: the structure presheaf of the colimit is a limit of
pushforwards of sheaves. -/
theorem isSheaf_of_isColimit (F : J ⥤ PresheafedSpace.{_, _, v} C)
    (hF : ∀ j, (F.obj j).presheaf.IsSheaf) {c : Cocone F} (hc : IsColimit c) :
    c.pt.presheaf.IsSheaf :=
  let e := hc.coconePointUniqueUpToIso (colimitCoconeIsColimit F)
  Presheaf.isSheaf_of_iso (asIso e.inv.c).symm (Sheaf.pushforward_sheaf_of_sheaf _
    (limit_isSheaf _ fun j ↦ Sheaf.pushforward_sheaf_of_sheaf _ (hF (unop j))))

end Sheaf

/-! ### Sections of a coequalizer -/

section Coequalizer

variable {C : Type u} [Category.{v} C] {X Y Z : PresheafedSpace.{_, _, v} C} {f g : X ⟶ Y}
  {q : Y ⟶ Z}

/-- If `f ≫ q = g ≫ q`, the preimage of an open under `f ≫ q` is contained in its preimage under
`g ≫ q`. -/
theorem map_base_obj_le_map_base_obj_of_comp_eq (w : f ≫ q = g ≫ q) (U : Opens Z) :
    (Opens.map f.base).obj ((Opens.map q.base).obj U) ≤
      (Opens.map g.base).obj ((Opens.map q.base).obj U) :=
  fun x hx ↦ (congr($(congrArg Hom.base w) x) ▸ hx : q.base (g.base x) ∈ U)

/-- If `f ≫ q = g ≫ q`, then `f` and `g` agree on the sections pulled back along `q`. -/
theorem c_app_comp_appLE_eq_of_comp_eq (w : f ≫ q = g ≫ q) (U : Opens Z) :
    q.c.app (op U) ≫ f.appLE _ _ le_rfl =
      q.c.app (op U) ≫ g.appLE _ _ (map_base_obj_le_map_base_obj_of_comp_eq w U) := by
  rw [Hom.app_eq_appLE, Hom.appLE_comp_appLE, Hom.appLE_comp_appLE]
  exact Hom.congr_appLE w _ _

/-- The sections of Mathlib's `coequalizer f g` over `U` are an equalizer. The preimages `V` of `U`
and `W` of `V` are arguments, so that the equalizer diagram can be stated for equal opens. -/
private noncomputable def isLimitCoequalizerSectionsFork
    [HasLimitsOfShape WalkingParallelPairᵒᵖ C] (U : Opens (coequalizer f g).carrier)
    {V : Opens Y} {W : Opens X} (hV : V = (Opens.map (coequalizer.π f g).base).obj U)
    (hf : W = (Opens.map f.base).obj V) (hg : W ≤ (Opens.map g.base).obj V) :
    IsLimit (Fork.ofι (f := f.appLE V W hf.le) (g := g.appLE V W hg)
      ((coequalizer.π f g).appLE U V hV.le) (by
        rw [Hom.appLE_comp_appLE, Hom.appLE_comp_appLE]
        exact Hom.congr_appLE (coequalizer.condition f g) _ _)) := by
  subst hV
  let D := componentwiseDiagram (parallelPair f g) U
  have hU : (Opens.map (colimit.ι (parallelPair f g) .zero).base).obj U = W := by
    rw [hf, ← colimit.w (parallelPair f g) WalkingParallelPairHom.left, comp_base,
      Opens.map_comp_obj]
    -- the maps of `parallelPair f g` are `f` and `g` by definition
    rfl
  -- the maps of `D` are those on sections of `f` and `g`, restricted along an equality of opens
  let α : walkingParallelPairOpEquiv.functor ⋙ D ≅ parallelPair (f.appLE _ _ hf.le)
      (g.appLE _ _ hg) :=
    parallelPair.ext (Iso.refl _) (X.presheaf.mapIso (eqToIso (congrArg op hU)))
      ((congrArg (· ≫ _) (Hom.appLE_def f _ _ (hU.trans hf).le).symm).trans
        ((Hom.appLE_map _ _ _).trans (Category.id_comp _).symm))
      ((congrArg (· ≫ _) (Hom.appLE_def g _ _ (hU.le.trans hg)).symm).trans
        ((Hom.appLE_map _ _ _).trans (Category.id_comp _).symm))
  refine IsLimit.equivOfNatIsoOfIso α _ _ ?_
    ((limit.isLimit D).whiskerEquivalence walkingParallelPairOpEquiv)
  refine Fork.ext (colimitPresheafObjIsoComponentwiseLimit _ U).symm ?_
  exact (congrArg (_ ≫ ·) (Hom.appLE_eq_app _ _)).trans
    ((colimitPresheafObjIsoComponentwiseLimit_inv_ι_app _ U .one).trans (Category.comp_id _).symm)

variable [HasEqualizers C] {w : f ≫ q = g ≫ q} (hq : IsColimit (Cofork.ofπ q w))
include hq

private theorem nonempty_isLimit_sectionsFork (U : Opens Z) :
    Nonempty (IsLimit (Fork.ofι (q.c.app (op U)) (c_app_comp_appLE_eq_of_comp_eq w U))) := by
  have := hasLimitsOfShape_of_equivalence (C := C) walkingParallelPairOpEquiv
  obtain ⟨i, rfl⟩ : ∃ i : coequalizer f g ≅ Z, coequalizer.π _ _ ≫ i.hom = q :=
    ⟨colimit.isoColimitCocone ⟨_, hq⟩, colimit.isoColimitCocone_ι_hom ⟨_, hq⟩ .one⟩
  have hU : (Opens.map (coequalizer.π f g ≫ i.hom).base).obj U =
      (Opens.map (coequalizer.π f g).base).obj ((Opens.map i.hom.base).obj U) := by
    rw [comp_base, Opens.map_comp_obj]
  exact ⟨(isLimitCoequalizerSectionsFork _ hU rfl
    (map_base_obj_le_map_base_obj_of_comp_eq w U)).ofIsoLimit
      (Fork.ext (asIso (i.hom.c.app (op U)))
        ((Hom.comp_appLE _ _ _ _ _).symm.trans (Hom.appLE_eq_app _ _))).symm⟩

/-- **The sections of a coequalizer are an equalizer**: if `q : Y ⟶ Z` is a coequalizer of
`f g : X ⟶ Y` in presheafed spaces, the sections of `𝒪_Z` over an open `U` are the equalizer of the
maps given by `f` and `g` on the sections of `𝒪_Y` over the preimage of `U`. -/
noncomputable def isLimitSectionsForkOfIsColimitCofork (U : Opens Z) :
    IsLimit (Fork.ofι (q.c.app (op U)) (c_app_comp_appLE_eq_of_comp_eq w U)) :=
  (nonempty_isLimit_sectionsFork hq U).some

/-- The projection onto a coequalizer of presheafed spaces is a monomorphism on sections. -/
theorem mono_c_app_of_isColimit_cofork (U : Opens Z) : Mono (q.c.app (op U)) :=
  Fork.IsLimit.mono (isLimitSectionsForkOfIsColimitCofork hq U)

end Coequalizer

end AlgebraicGeometry.PresheafedSpace
