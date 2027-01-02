/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.PresheafedSpace.HasColimits
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import TauCeti.Geometry.RingedSpace.PresheafedSpace.MapPresheaf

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

Conversely, `q` is a coequalizer as soon as it is one on points and its sections are these
equalizers. Hence, when `C` has equalizers, a functor `C ⥤ D` that preserves them, such as the one
that forgets the topology of a topological ring, carries coequalizers of presheafed spaces with
values in `C` to coequalizers of presheafed spaces with values in `D`.

## Main definitions

* `AlgebraicGeometry.PresheafedSpace.isLimitSectionsForkOfIsColimitCofork`: the sections of a
  coequalizer of presheafed spaces are an equalizer.
* `AlgebraicGeometry.PresheafedSpace.isColimitCoforkOfIsLimitSectionsFork`: a cofork which is a
  coequalizer on points and an equalizer on sections is a coequalizer.
* `AlgebraicGeometry.PresheafedSpace.isColimitCoforkMapPresheaf`: when `C` has equalizers, changing
  coefficients along a functor `C ⥤ D` that preserves them preserves coequalizers of presheafed
  spaces.

## Main results

* `AlgebraicGeometry.PresheafedSpace.preservesColimitsOfShape_walkingParallelPair_forget`: the
  points of a coequalizer of presheafed spaces are the coequalizer of the points.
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

/-! ### Recognizing a coequalizer -/

section Recognition

variable {C : Type u} [Category.{v} C] {X Y Z : PresheafedSpace.{v, u, w} C} {f g : X ⟶ Y}
  {q : Y ⟶ Z} {w : f ≫ q = g ≫ q}
  (hbase : IsColimit (Cofork.ofπ (f := f.base) (g := g.base) q.base (congrArg Hom.base w)))
  (hsections : ∀ U : Opens Z,
    IsLimit (Fork.ofι (q.c.app (op U)) (c_app_comp_appLE_eq_of_comp_eq w U)))

/-- The morphism out of `Z` induced by a morphism `k` out of `Y` that coequalizes `f` and `g`. -/
private noncomputable def descOfIsLimitSectionsFork {T : PresheafedSpace.{v, u, w} C}
    (k : Y ⟶ T) (hk : f ≫ k = g ≫ k) : Z ⟶ T :=
  let d := Cofork.IsColimit.desc hbase k.base (congrArg Hom.base hk)
  have hd : q.base ≫ d = k.base := Cofork.IsColimit.π_desc' hbase _ _
  have hle (U : Opens T) :
      (Opens.map q.base).obj ((Opens.map d).obj U) ≤ (Opens.map k.base).obj U :=
    fun y hy ↦ (congr($hd y) ▸ hy : k.base y ∈ U)
  have hcond (U : Opens T) := (Hom.appLE_comp_appLE f k U _ _ (hle U) le_rfl).trans <|
    (Hom.congr_appLE hk _ _).trans (Hom.appLE_comp_appLE g k U _ _ (hle U)
      (Opens.map_obj_map_obj_eq_of_comp_eq (congrArg Hom.base w) _).le).symm
  { base := d
    c :=
      { app U := Fork.IsLimit.lift (hsections ((Opens.map d).obj U.unop))
          (k.appLE U.unop _ (hle U.unop)) (hcond U.unop)
        -- After the monomorphism `q.c`, both sides are the map `k.appLE U _ _` on sections. The
        -- sections of the direct image along `d` are by definition those of `𝒪_Z` over preimages,
        -- so the factorization and naturality are applied as terms: `rw` does not see through this.
        naturality U V i := by
          refine Fork.IsLimit.hom_ext (hsections ((Opens.map d).obj V.unop)) ?_
          refine (Category.assoc _ _ _).trans <| ((congrArg _ (Fork.IsLimit.lift_ι' ..)).trans
            (Hom.map_appLE ..)).trans ?_
          refine ((Hom.appLE_map k (hle U.unop) ((Opens.map q.base).map
            ((Opens.map d).map i.unop)).op).symm.trans ?_).trans (Category.assoc _ _ _).symm
          refine (congrArg (· ≫ _) (Fork.IsLimit.lift_ι' (hsections ((Opens.map d).obj U.unop))
            _ (hcond U.unop)).symm).trans ((Category.assoc _ _ _).trans ?_)
          exact congrArg _ (q.c.naturality ((Opens.map d).map i.unop).op).symm } }

/-- The morphism `descOfIsLimitSectionsFork` is a factorization of `k` through `q`. -/
private theorem comp_descOfIsLimitSectionsFork {T : PresheafedSpace.{v, u, w} C}
    (k : Y ⟶ T) (hk : f ≫ k = g ≫ k) :
    q ≫ descOfIsLimitSectionsFork (w := w) hbase hsections k hk = k := by
  refine ext_of_app (Cofork.IsColimit.π_desc' hbase _ _) fun U ↦ ?_
  -- on sections, the composite is by definition the map induced by `k`, followed by `q.c` and the
  -- restriction along the equality of opens given by the first argument of `ext_of_app`
  refine (congrArg (· ≫ _) (Fork.IsLimit.lift_ι' (hsections _) _ _)).trans ?_
  exact (Hom.appLE_map ..).trans (Hom.appLE_eq_app ..)

/-- **Recognizing a coequalizer.** A morphism `q : Y ⟶ Z` of presheafed spaces with `f ≫ q = g ≫ q`
is a coequalizer of `f` and `g` when it is one on points and, over every open `U` of `Z`, the
sections of `𝒪_Z` are the equalizer of the maps given by `f` and `g` on the sections of `𝒪_Y` over
the preimage of `U`. -/
noncomputable def isColimitCoforkOfIsLimitSectionsFork : IsColimit (Cofork.ofπ q w) :=
  have : Epi q := epi_of_base_surjective_of_c_app_mono q
    ((TopCat.epi_iff_surjective q.base).mp (Cofork.IsColimit.epi hbase))
    fun U ↦ Fork.IsLimit.mono (hsections U.unop)
  Cofork.IsColimit.mk' _ fun s ↦
    have h := comp_descOfIsLimitSectionsFork (w := w) hbase hsections s.π s.condition
    ⟨descOfIsLimitSectionsFork (w := w) hbase hsections s.π s.condition, h,
      fun hm ↦ (cancel_epi q).mp (hm.trans h.symm)⟩

end Recognition

/-! ### Sections of a coequalizer -/

section Coequalizer

variable {C : Type u} [Category.{v} C] {X Y Z : PresheafedSpace.{_, _, v} C} {f g : X ⟶ Y}
  {q : Y ⟶ Z}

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

/-- If `C` has equalizers, the points of a coequalizer of presheafed spaces are the coequalizer of
the points. -/
instance preservesColimitsOfShape_walkingParallelPair_forget [HasEqualizers C] :
    PreservesColimitsOfShape WalkingParallelPair (forget.{v, u, v} C) :=
  have := hasLimitsOfShape_of_equivalence (C := C) walkingParallelPairOpEquiv
  inferInstance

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
    (Opens.map_obj_map_obj_eq_of_comp_eq (congrArg Hom.base w) U).le).ofIsoLimit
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

variable {D : Type*} [Category* D] (F : C ⥤ D)
  [PreservesLimitsOfShape WalkingParallelPair F]

/-- **Changing coefficients preserves coequalizers** of presheafed spaces, when `C` has equalizers:
if `q` is a coequalizer of `f` and `g` and `F : C ⥤ D` preserves equalizers, then
`F.mapPresheaf.map q` is a coequalizer of `F.mapPresheaf.map f` and `F.mapPresheaf.map g`. For
instance `F` can forget a topology on the sections. -/
noncomputable def isColimitCoforkMapPresheaf :
    IsColimit (Cofork.ofπ (f := F.mapPresheaf.map f) (g := F.mapPresheaf.map g)
      (F.mapPresheaf.map q) (by rw [← Functor.map_comp, w, Functor.map_comp])) :=
  -- `F.mapPresheaf` does not change the maps on points, by definition (`mapPresheaf_map_f`)
  isColimitCoforkOfIsLimitSectionsFork (isColimitCoforkMapOfIsColimit (forget C) w hq) fun U ↦ by
    refine IsLimit.equivOfNatIsoOfIso (parallelPair.eqOfHomEq
      (F.mapPresheaf_map_appLE f _).symm (F.mapPresheaf_map_appLE g _).symm) _ _ ?_
      (isLimitForkMapOfIsLimit F _ (isLimitSectionsForkOfIsColimitCofork hq U))
    -- on sections `F.mapPresheaf.map q` is by definition `F.map` of `q` (`mapPresheaf_map_c`)
    exact Fork.ext (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)

end Coequalizer

end AlgebraicGeometry.PresheafedSpace
