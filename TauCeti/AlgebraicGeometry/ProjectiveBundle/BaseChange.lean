/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SymmetricPower
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.TwistingSheaf.Iso
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Functoriality

/-!
# Base change of projective bundles

For a morphism of schemes `g : X ⟶ Y` and a quasi-coherent module `E` on `Y`, the projective bundle
`P(g^* E) = Proj_X (Sym g^* E)` is the base change of `P(E) = Proj_Y (Sym E)` along `g`: the square

`P(g^* E) ⟶ P(E)`, `X ⟶ Y`

formed by the structure morphisms is cartesian (`ProjectiveBundles.projectiveBundle.isPullback`).

The morphism `P(g^* E) ⟶ P(E)` is the composite of the isomorphism of relative `Proj`s induced by
the isomorphism of graded algebras `g^* (Sym E) ≅ Sym (g^* E)`
(`TauCeti.AlgebraicGeometry.pullbackGradedSymmetricAlgebraIso`) with the projection
`Proj_X (g^* Sym E) ⟶ Proj_Y (Sym E)` of the base change of relative `Proj`
(`GradedQuasicoherentAlgebra.relativeProjPullbackHom`), which is cartesian over `g` by
`GradedQuasicoherentAlgebra.isPullback_relativeProjMapIso_hom_comp_relativeProjPullbackHom`.
For an invertible sheaf `L` on `Y`, the inverse of the isomorphism `P(L) ≅ Y` commutes with this
base change (`ProjectiveBundles.projectiveBundle.comp_rankOne_inv`), because the structure
morphisms do.

The morphism `P(g^* F) ⟶ P(F)` pulls every twisting sheaf `𝒪(m)` of `P(F)` back to the twisting
sheaf `𝒪(m)` of `P(g^* F)` (`ProjectiveBundles.projectiveBundle.pullbackHomTwistingSheafIso`), and
it pulls the tautological quotient `π^* F ⟶ 𝒪(1)` of `P(F)` back to the tautological quotient
`π^* g^* F ⟶ 𝒪(1)` of `P(g^* F)`
(`ProjectiveBundles.projectiveBundle.pullbackHom_pullback_universalQuotient`).
The comparison of twisting sheaves is that of the base change of relative `Proj`
(`GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom`), transported along
`g^* (Sym F) ≅ Sym (g^* F)`. The compatibility with the tautological quotients is checked on
pullbacks of sections `s` of `F` over affine opens `U` of `Y`, restricted to the preimages of the
affine opens `V ≤ g⁻¹ U` of `X`, where both sides are the section `g^* s / 1`
(`projectiveBundle.pullbackHomTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf`).

## Main declarations

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHom g F`: the morphism
  `P(g^* F) ⟶ P(F)` over `g`, characterized by `relativeProjPullbackIso_inv_pullbackHom`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isPullback`: formation of the
  projective bundle commutes with arbitrary base change.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.comp_rankOne_inv`: the inverse of
  `P(L) ≅ Y` for an invertible sheaf `L` commutes with base change.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomTwistingSheafIso g F m`:
  the isomorphism `(P(g^* F) ⟶ P(F))^* 𝒪(m) ≅ 𝒪(m)`.
* `projectiveBundle.pullbackHom_pullback_universalQuotient`: the base change preserves the
  tautological quotient.
* `projectiveBundle.quotientOfMap_comp_pullbackHom`: the same on points: the invertible quotient
  attached to `a : T ⟶ P(g^* F)` followed by `P(g^* F) ⟶ P(F)` is the one attached to `a`.

## References

* [The Stacks Project, Lemma 27.16.10](https://stacks.math.columbia.edu/tag/01O3), for base change
  of relative `Proj`.
* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

open CategoryTheory Limits

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (F : QuasicoherentSheaf Y)

/-- The projective bundle of the pullback `g^* F` is the relative `Proj` of the pullback of the
graded symmetric algebra of `F`: the isomorphism of relative `Proj`s induced by
`g^* (Sym F) ≅ Sym (g^* F)`. -/
def relativeProjPullbackIso :
    projectiveBundle X ((QuasicoherentSheaf.pullback g).obj F).obj ≅
      ((GradedQuasicoherentAlgebra.pullback g).obj
        ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProj :=
  CommMon.relativeProjMapIso
    ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F))

/-- The isomorphism `relativeProjPullbackIso` is the morphism of relative `Proj`s induced by the
isomorphism of graded algebras `g^* (Sym F) ≅ Sym (g^* F)`. -/
theorem relativeProjPullbackIso_hom :
    (relativeProjPullbackIso g F).hom =
      CommMon.relativeProjMap
        (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
        (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
        ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) :=
  CommMon.relativeProjMapIso_hom _

/-- The isomorphism `relativeProjPullbackIso` lies over `X`. -/
@[reassoc (attr := simp)]
theorem relativeProjPullbackIso_hom_relativeProjToBase :
    (relativeProjPullbackIso g F).hom ≫
        ((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase =
      projection X ((QuasicoherentSheaf.pullback g).obj F).obj :=
  CommMon.relativeProjMapIso_hom_relativeProjToBase _

/-- The morphism `P(g^* F) ⟶ P(F)` of projective bundles over `g : X ⟶ Y`: the identification of
`P(g^* F)` with the relative `Proj` of `g^* (Sym F)`, followed by the projection of the base
change of relative `Proj`. -/
def pullbackHom :
    projectiveBundle X ((QuasicoherentSheaf.pullback g).obj F).obj ⟶ projectiveBundle Y F.obj :=
  (relativeProjPullbackIso g F).hom ≫ relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g

/-- The morphism `pullbackHom` is the identification `relativeProjPullbackIso` followed by the
projection `Proj_X (g^* Sym F) ⟶ Proj_Y (Sym F)` of the base change of relative `Proj`. -/
theorem pullbackHom_def :
    pullbackHom g F =
      (relativeProjPullbackIso g F).hom ≫
        relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g :=
  (rfl)

/-- Through the identification `relativeProjPullbackIso`, the morphism `pullbackHom` is the
projection `Proj_X (g^* Sym F) ⟶ Proj_Y (Sym F)` of the base change of relative `Proj`. -/
@[reassoc (attr := simp)]
theorem relativeProjPullbackIso_inv_pullbackHom :
    (relativeProjPullbackIso g F).inv ≫ pullbackHom g F =
      relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g :=
  Iso.inv_hom_id_assoc _ _

/-- **Formation of the projective bundle commutes with arbitrary base change.** For a morphism of
schemes `g : X ⟶ Y` and a quasi-coherent module `F` on `Y`, the square formed by
`P(g^* F) ⟶ P(F)`, the structure morphisms and `g` is cartesian. -/
theorem isPullback :
    IsPullback (projection X ((QuasicoherentSheaf.pullback g).obj F).obj) (pullbackHom g F) g
      (projection Y F.obj) :=
  isPullback_relativeProjMapIso_hom_comp_relativeProjPullbackHom g _
    (B := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
    ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F))

/-- The morphism `P(g^* F) ⟶ P(F)` lies over `g : X ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem pullbackHom_projection :
    pullbackHom g F ≫ projection Y F.obj =
      projection X ((QuasicoherentSheaf.pullback g).obj F).obj ≫ g :=
  (isPullback g F).w.symm

open InvertibleSheaf (pullbackGradedSymmetricAlgebraToQuasicoherentIso toQuasicoherent) in
/-- **The inverse of the rank-one comparison commutes with base change.** For an invertible sheaf
`L` on `Y`, the inverse of the projection `Proj_Y(Sym L) ⟶ Y`, after `g`, is the inverse of the
projection `Proj_X(Sym (g^* L)) ⟶ X`, followed by the identification with `Proj_X(g^* Sym L)` and by
the projection `Proj_X(g^* Sym L) ⟶ Proj_Y(Sym L)`. -/
theorem comp_rankOne_inv (L : InvertibleSheaf Y) :
    g ≫ (rankOne L).inv =
      (rankOne ((InvertibleSheaf.pullback g).obj L)).inv ≫
        CommMon.relativeProjMap (pullbackGradedSymmetricAlgebraToQuasicoherentIso g L).hom.hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso
            (pullbackGradedSymmetricAlgebraToQuasicoherentIso g L).hom.hom U) ≫
        relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj ((toQuasicoherent Y).obj L)) g := by
  refine (cancel_mono (rankOne L).hom).mp ?_
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, rankOne_hom]
  -- `projectiveBundle Y L.obj` is `Proj_Y(Sym L)` and `projection Y L.obj` its structure morphism
  -- only after unfolding `toQuasicoherent`; restate the goal in the relative `Proj` form.
  change g = _ ≫ _ ≫ _ ≫
    ((gradedSymmetricAlgebra Y).obj ((toQuasicoherent Y).obj L)).obj.relativeProjToBase
  rw [relativeProjPullbackHom_relativeProjToBase]
  -- The source of `relativeProjMap` is the codomain of `(rankOne (g^* L)).inv`, which contains
  -- `((InvertibleSheaf.pullback g).obj L).obj : X.Modules` where `SheafOfModules X.ringCatSheaf`
  -- is expected; the two agree only after unfolding `Scheme.Modules`, so `rw` rejects the motive.
  erw [CommMon.relativeProjMap_relativeProjToBase_assoc]
  exact (rankOne_inv_projection_assoc _ g).symm

section TwistingSheaf

/-- The comparison `pullbackHom g F ^* 𝒪(m) ⟶ 𝒪(m)` of the twisting sheaves of `P(F)` and
`P(g^* F)`: the comparison of twisting sheaves along the base change
`Proj_X (g^* Sym F) ⟶ Proj_Y (Sym F)` of relative `Proj`, pulled back along the identification
of `P(g^* F)` with `Proj_X (g^* Sym F)`, followed by the comparison of twisting sheaves along this
identification. -/
def pullbackHomTwistingSheafHom (m : ℤ) :
    (Scheme.Modules.pullback (pullbackHom g F)).obj (twistingSheaf Y F.obj m).obj ⟶
      (twistingSheaf X ((QuasicoherentSheaf.pullback g).obj F).obj m).obj :=
  (Scheme.Modules.pullbackComp (relativeProjPullbackIso g F).hom
      (relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g)).inv.app _ ≫
    (Scheme.Modules.pullback (relativeProjPullbackIso g F).hom).map
      (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g m) ≫
    (Scheme.Modules.pullbackCongr (relativeProjPullbackIso_hom g F)).hom.app _ ≫
    CommMon.relativeProjTwistingSheafMap
      (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
      (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
      ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
      (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) m

/-- The comparison `pullbackHomTwistingSheafHom` is the comparison of twisting sheaves along the
base change `Proj_X (g^* Sym F) ⟶ Proj_Y (Sym F)` of relative `Proj`, pulled back along the
identification `relativeProjPullbackIso`, followed by the comparison of twisting sheaves along this
identification; `pullbackHom_def` transports the source. -/
theorem pullbackHomTwistingSheafHom_def (m : ℤ) :
    pullbackHomTwistingSheafHom g F m =
      (Scheme.Modules.pullbackCongr (pullbackHom_def g F)).hom.app _ ≫
      (Scheme.Modules.pullbackComp (relativeProjPullbackIso g F).hom
          (relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g)).inv.app _ ≫
        (Scheme.Modules.pullback (relativeProjPullbackIso g F).hom).map
          (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g m) ≫
        (Scheme.Modules.pullbackCongr (relativeProjPullbackIso_hom g F)).hom.app _ ≫
        CommMon.relativeProjTwistingSheafMap
          (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
          (B := ((GradedQuasicoherentAlgebra.pullback g).obj
            ((gradedSymmetricAlgebra Y).obj F)).obj)
          ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) m := by
  rw [pullbackHomTwistingSheafHom]
  exact (Category.id_comp _).symm

/-- The comparison of twisting sheaves along `P(g^* F) ⟶ P(F)` is an isomorphism. -/
instance isIso_pullbackHomTwistingSheafHom (m : ℤ) :
    IsIso (pullbackHomTwistingSheafHom g F m) := by
  have e₁ : IsIso (((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom.hom.hom
      1) :=
    inferInstanceAs (IsIso ((pullbackGradedSymmetricAlgebraIso g F).hom.hom.hom.hom 1))
  have e₂ : IsIso (CommMon.relativeProjTwistingSheafMap
      (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
      (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
      ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
      (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) m) :=
    CommMon.isIso_relativeProjTwistingSheafMap_of_epi_one _ _ m
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra _)
  have e₃ : IsIso ((Scheme.Modules.pullback (relativeProjPullbackIso g F).hom).map
      (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g m)) :=
    Functor.map_isIso _ _
  rw [pullbackHomTwistingSheafHom_def]
  exact IsIso.comp_isIso' ((Scheme.Modules.pullbackCongr (pullbackHom_def g F)).app _).isIso_hom
    (IsIso.comp_isIso' ((Scheme.Modules.pullbackComp _ _).app _).isIso_inv
      (IsIso.comp_isIso' e₃
        (IsIso.comp_isIso' ((Scheme.Modules.pullbackCongr _).app _).isIso_hom e₂)))

/-- The canonical isomorphism `pullbackHom g F ^* 𝒪(m) ≅ 𝒪(m)` of the twisting sheaves of `P(F)`
and `P(g^* F)`. -/
def pullbackHomTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (pullbackHom g F)).obj (twistingSheaf Y F.obj m).obj ≅
      (twistingSheaf X ((QuasicoherentSheaf.pullback g).obj F).obj m).obj :=
  asIso (pullbackHomTwistingSheafHom g F m)

/-- The forward map of `pullbackHomTwistingSheafIso` is the comparison of twisting sheaves. -/
@[simp]
theorem pullbackHomTwistingSheafIso_hom (m : ℤ) :
    (pullbackHomTwistingSheafIso g F m).hom = pullbackHomTwistingSheafHom g F m :=
  (rfl)

/-- Through the identification of `P(g^* F)` with `Proj_X (g^* Sym F)`, the comparison of twisting
sheaves sends the pullback of the section `b / 1` attached to `b ∈ Γ((g^* Sym F)₁, V)` to the
section attached to its image in `Sym¹ (g^* F)`. -/
private theorem relativeProjTwistingSheafMap_app_pullbackSectionsLE (V : X.AffineZariskiSite)
    (b : Γ(((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj.X 1,
      V.toOpens))
    (hW : projection X ((QuasicoherentSheaf.pullback g).obj F).obj ⁻¹ᵁ V.toOpens ≤
      (relativeProjPullbackIso g F).hom ⁻¹ᵁ
        ((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase ⁻¹ᵁ V.toOpens) :
    ((Scheme.Modules.pullbackCongr (relativeProjPullbackIso_hom g F)).hom.app
        (((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjTwistingSheaf 1) ≫
      CommMon.relativeProjTwistingSheafMap
        (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
        (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
        ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) 1).app _
      ((relativeProjPullbackIso g F).hom.pullbackSectionsLE
        (((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjTwistingSheaf 1)
        (((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase ⁻¹ᵁ V.toOpens) _ hW
        ((((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToTwistingSheaf Nat.cast_one).app
            V.toOpens b)) =
      ((((gradedSymmetricAlgebra X).obj
          ((QuasicoherentSheaf.pullback g).obj F)).obj.relativeProjToTwistingSheaf Nat.cast_one).app
        V.toOpens
        ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom.hom.hom 1).app
          V.toOpens b) :
        Γ((twistingSheaf X ((QuasicoherentSheaf.pullback g).obj F).obj 1).obj,
          projection X ((QuasicoherentSheaf.pullback g).obj F).obj ⁻¹ᵁ V.toOpens)) := by
  -- move the pullback along the identification `P(g^* F) ≅ Proj_X (g^* Sym F)` to the morphism of
  -- relative `Proj`s it is, and write it as a restriction of the pullback over the full preimage
  refine (congrArg _ ((Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ hW
    (relativeProjPullbackIso_hom g F) _).trans
      (Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ _))).trans
        ((Scheme.Modules.Hom.naturality_apply _ _ _).trans ?_)
  refine (congrArg _
    (CommMon.relativeProjTwistingSheafMap_app_pullbackSections_relativeProjToTwistingSheaf
      _ _ 1 Nat.cast_one V b)).trans ((Functor.map_comp_apply _ _ _ _).symm.trans ?_)
  -- what remains is a restriction from the preimage of `V` to itself, which is the identity as
  -- the morphisms of opens are proofs of inclusions
  exact ConcreteCategory.congr_hom ((((gradedSymmetricAlgebra X).obj
    ((QuasicoherentSheaf.pullback g).obj F)).obj.relativeProjTwistingSheaf 1).presheaf.map_id _) _

/-- The tautological quotient of `P(g^* F)` sends the pullback of a section `s` of `F` along
`P(g^* F) ⟶ X ⟶ Y`, over the preimage of an open `V ≤ g⁻¹ U`, to the section `g^* s / 1` of
`𝒪(1)`. -/
private theorem universalQuotient_app_pullbackSectionsLE_comp {U : Y.Opens} {V : X.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    ((Scheme.Modules.pullbackComp (projection X _) g).inv.app F.obj ≫
      (Scheme.Modules.pullback (projection X _)).map
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) ≫
      universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj).app _
        ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU) s) =
      (((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj
          F)).obj.relativeProjToTwistingSheaf Nat.cast_one).app V
        ((gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
          (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
            (g.pullbackSectionsLE F.obj U V hVU s))) := by
  rw [← Category.assoc, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg _ (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE g F.obj U
    (projection X ((QuasicoherentSheaf.pullback g).obj F).obj) V hVU
    (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) le_rfl s)).trans ?_
  refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_self _ _ _ _)).trans ?_
  exact universalQuotient_app_pullbackSections X _ V _

/-- The preimage in `P(g^* F)` of an open `V ≤ g⁻¹ U` of `X` lies in the preimage under
`P(g^* F) ⟶ P(F)` of the preimage of `U` in `P(F)`. -/
theorem projection_preimage_le_pullbackHom_preimage {U : Y.Opens} {V : X.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) :
    projection X ((QuasicoherentSheaf.pullback g).obj F).obj ⁻¹ᵁ V ≤
      pullbackHom g F ⁻¹ᵁ projection Y F.obj ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, pullbackHom_projection, Scheme.Hom.comp_preimage]
  exact (projection X _).preimage_mono hVU

/-- **The comparison of twisting sheaves sends the pullback of `s / 1` to `g^* s / 1`.** For
affine opens `U` of `Y` and `V ≤ g⁻¹ U` of `X` and a section `s` of `F` over `U`, the comparison
`pullbackHomTwistingSheafHom g F 1` sends the pullback along `P(g^* F) ⟶ P(F)` of the section
`s / 1` of `𝒪(1)` on `P(F)` to the section `g^* s / 1` of `𝒪(1)` on `P(g^* F)`, over the preimage
of `V`. -/
theorem pullbackHomTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (s : Γ(F.obj, U)) :
    (pullbackHomTwistingSheafHom g F 1).app _
      ((pullbackHom g F).pullbackSectionsLE _ (projection Y F.obj ⁻¹ᵁ U) _
        (projection_preimage_le_pullbackHom_preimage g F hVU)
        ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
          ((gradedSymmetricAlgebraXOneIso F).inv.app U s))) =
      (((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj
          F)).obj.relativeProjToTwistingSheaf Nat.cast_one).app V
        ((gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
          (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
            (g.pullbackSectionsLE F.obj U V hVU s))) := by
  have hW : projection X ((QuasicoherentSheaf.pullback g).obj F).obj ⁻¹ᵁ V ≤
      (relativeProjPullbackIso g F).hom ⁻¹ᵁ
        ((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, relativeProjPullbackIso_hom_relativeProjToBase]
  -- `pullbackHom g F` is the identification `P(g^* F) ≅ Proj_X (g^* Sym F)` followed by the base
  -- change of relative `Proj`, along which the comparison sends `s / 1` to `g^* s / 1`
  have hx : (pullbackHom g F).pullbackSectionsLE (twistingSheaf Y F.obj 1).obj
      (projection Y F.obj ⁻¹ᵁ U) _ (projection_preimage_le_pullbackHom_preimage g F hVU)
      ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
        ((gradedSymmetricAlgebraXOneIso F).inv.app U s)) =
      ((relativeProjPullbackIso g F).hom ≫
        relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g).pullbackSectionsLE
          (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjTwistingSheaf 1)
          (projection Y F.obj ⁻¹ᵁ U) _
          (hW.trans (Scheme.Hom.preimage_mono _
            (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage _ g hVU)))
      ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
        ((gradedSymmetricAlgebraXOneIso F).inv.app U s)) :=
    Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ (pullbackHom_def g F) _
  have hP := (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE
    (relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g)
    (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjTwistingSheaf 1)
    (projection Y F.obj ⁻¹ᵁ U) (relativeProjPullbackIso g F).hom _
    (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage _ g hVU)
    (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g 1) hW
    ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
      ((gradedSymmetricAlgebraXOneIso F).inv.app U s))).trans (congrArg _
    (relativeProjPullbackTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf _ g
      1 Nat.cast_one (V := ⟨V, hV⟩) (U := ⟨U, hU⟩) hVU
      ((gradedSymmetricAlgebraXOneIso F).inv.app U s)))
  rw [pullbackHomTwistingSheafHom_def, hx]
  refine (congrArg (fun z ↦
    ((Scheme.Modules.pullbackCongr (relativeProjPullbackIso_hom g F)).hom.app
      (((GradedQuasicoherentAlgebra.pullback g).obj
        ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjTwistingSheaf 1) ≫
    CommMon.relativeProjTwistingSheafMap
      (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
      (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
      ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
      (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) 1).app _ z) hP).trans ?_
  -- along the identification, `g^* s / 1` is carried to the section attached to the image of
  -- `g^* s` in `Sym¹ (g^* F)`
  refine (relativeProjTwistingSheafMap_app_pullbackSectionsLE g F ⟨V, hV⟩ _ hW).trans ?_
  exact congrArg _ (pullbackGradedSymmetricAlgebraIso_hom_app_pullbackSectionsLE g F hVU s)

/-- The two quotient maps in `pullbackHom_pullback_universalQuotient` agree on the pullback
of a section `s` of `F` over an affine open `U` of `Y`, restricted to the preimage of an affine open
`V ≤ g⁻¹ U` of `X`: both are the section `g^* s / 1` of `𝒪(1)`. -/
private theorem pullbackHom_pullback_universalQuotient_app {U : Y.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    (quotientOfMap F (pullbackHom_projection g F) ≫ pullbackHomTwistingSheafHom g F 1).app _
        ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU) s) =
      ((Scheme.Modules.pullbackComp (projection X _) g).inv.app F.obj ≫
        (Scheme.Modules.pullback (projection X _)).map
          (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) ≫
        universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj).app _
          ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU)
            s) := by
  refine Eq.trans ?_ (universalQuotient_app_pullbackSectionsLE_comp g F hVU s).symm
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have h := quotientOfMap_app_pullbackSectionsLE F (pullbackHom_projection g F) U
    ((projection X _).preimage_mono hVU) s
  have he := congrArg (fun x ↦ (pullbackHom g F).pullbackSectionsLE _ _ _
    (projection_preimage_le_pullbackHom_preimage g F hVU) x)
    (universalQuotient_app_pullbackSections Y F.obj U s)
  exact (congrArg (fun x ↦ (pullbackHomTwistingSheafHom g F 1).app _ x) (h.trans he)).trans
    (pullbackHomTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf g F hU hV hVU s)

/-- **The base change `P(g^* F) ⟶ P(F)` pulls the tautological quotient back to the tautological
quotient.** Through the identifications of pullbacks along `P(g^* F) ⟶ P(F) ⟶ Y` and
`P(g^* F) ⟶ X ⟶ Y`, the pullback of `π^* F ⟶ 𝒪(1)` followed by the comparison of twists
`pullbackHomTwistingSheafHom g F 1` is the tautological quotient `π^* g^* F ⟶ 𝒪(1)` of `P(g^* F)`.
-/
@[reassoc]
theorem pullbackHom_pullback_universalQuotient :
    quotientOfMap F (pullbackHom_projection g F) ≫ pullbackHomTwistingSheafHom g F 1 =
      (Scheme.Modules.pullbackComp (projection X _) g).inv.app F.obj ≫
        (Scheme.Modules.pullback (projection X _)).map
          ((QuasicoherentSheaf.pullbackCompιIso g).inv.app F) ≫
          universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj := by
  rw [QuasicoherentSheaf.pullbackCompιIso_inv_app]
  exact Scheme.Modules.pullback_comp_hom_ext_of_isAffineOpen (projection X _) g
    fun U hU V hV hVU s ↦ pullbackHom_pullback_universalQuotient_app g F hU hV hVU s

/-- The universal quotient commutes with base change under the canonical source and twist
comparisons. -/
@[reassoc]
theorem pullbackHom_pullback_universalQuotient_comp_pullbackHomTwistingSheafIso_hom :
    let π := projection Y F.obj
    let π' := projection X ((QuasicoherentSheaf.pullback g).obj F).obj
    let m := pullbackHom g F
    (Scheme.Modules.pullback m).map (universalQuotient Y F.obj) ≫
        (pullbackHomTwistingSheafIso g F 1).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq
          (⟨pullbackHom_projection g F⟩ : CommSq m π' π g)).hom.app F.obj ≫
        (Scheme.Modules.pullback π').map (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) ≫
        universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj := by
  intro π π' m
  have h := pullbackHom_pullback_universalQuotient g F
  rw [quotientOfMap_def, QuasicoherentSheaf.pullbackCompιIso_inv_app] at h
  have hc := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app
    (⟨pullbackHom_projection g F⟩ : CommSq m π' π g) F.obj
  rw [pullbackHomTwistingSheafIso_hom]
  refine Eq.trans ?_ (congrArg (· ≫ _) hc).symm
  simp only [Category.assoc] at h ⊢
  exact (Iso.inv_comp_eq ((Scheme.Modules.pullbackComp m π).app F.obj)).mp
    ((Iso.inv_comp_eq ((Scheme.Modules.pullbackCongr (pullbackHom_projection g F)).app F.obj)).mp h)

/-- **The invertible quotient attached to a point, read in `P(F)`.** Let `a : T ⟶ P(g^* F)` lie over
`t : T ⟶ X`. The invertible quotient of `(t ≫ g)^* F` attached to `a` followed by
`P(g^* F) ⟶ P(F)`, read in `a^* 𝒪(1)` through the comparison of twisting sheaves, is the invertible
quotient of `t^* g^* F` attached to `a`, read through `(t ≫ g)^* F ≅ t^* g^* F`. This is the form
of `pullbackHom_pullback_universalQuotient` on `T`-points. -/
@[reassoc]
theorem quotientOfMap_comp_pullbackHom {T : Scheme.{u}} {t : T ⟶ X}
    (a : T ⟶ projectiveBundle X ((QuasicoherentSheaf.pullback g).obj F).obj)
    (ha : a ≫ projection X ((QuasicoherentSheaf.pullback g).obj F).obj = t) :
    quotientOfMap F (((Category.assoc _ _ _).trans
        (congrArg (a ≫ ·) (pullbackHom_projection g F))).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) ha)))) ≫
        (Scheme.Modules.pullbackComp a (pullbackHom g F)).inv.app _ ≫
          (Scheme.Modules.pullback a).map (pullbackHomTwistingSheafHom g F 1) =
      (Scheme.Modules.pullbackComp t g).inv.app F.obj ≫
        (Scheme.Modules.pullback t).map ((QuasicoherentSheaf.pullbackCompιIso g).inv.app F) ≫
          quotientOfMap ((QuasicoherentSheaf.pullback g).obj F) ha := by
  subst ha
  -- Change the base of the quotient attached to `a ≫ (P(g^* F) ⟶ P(F))` to
  -- `a ≫ (P(g^* F) ⟶ X ⟶ Y)`, over which `quotientOfMap_comp` computes it from the quotient
  -- attached to `P(g^* F) ⟶ P(F)`.
  have hc := quotientOfMap_congr F (rfl : a ≫ pullbackHom g F = _)
    (((Category.assoc _ _ _).trans
        (congrArg (a ≫ ·) (pullbackHom_projection g F))).trans (Category.assoc _ _ _).symm)
    ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (pullbackHom_projection g F)))
  simp only [Scheme.Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id] at hc
  simp only [hc, Category.assoc]
  rw [reassoc_of% (quotientOfMap_comp F a (pullbackHom_projection g F)), ← Functor.map_comp,
    -- `P(g^* F) ⟶ P(F)` pulls the tautological quotient of `P(F)` back to that of `P(g^* F)`.
    pullbackHom_pullback_universalQuotient, Functor.map_comp, Functor.map_comp, quotientOfMap_refl]
  -- What is left is the associativity and naturality of the pullback comparisons.
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc a
    (projection X ((QuasicoherentSheaf.pullback g).obj F).obj) g F.obj]
  -- The naturality square of `a^* p^* ≅ (a ≫ p)^*`, stated with the objects and maps as they occur
  -- in the goal rather than through `Functor.comp`, so that it can be rewritten with.
  have hn : (Scheme.Modules.pullback (a ≫ projection X _)).map
        ((QuasicoherentSheaf.pullbackCompιIso g).inv.app F) ≫
      (Scheme.Modules.pullbackComp a (projection X _)).inv.app
        ((QuasicoherentSheaf.pullback g).obj F).obj =
      (Scheme.Modules.pullbackComp a (projection X _)).inv.app
        ((Scheme.Modules.pullback g).obj F.obj) ≫
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback (projection X _)).map
        ((QuasicoherentSheaf.pullbackCompιIso g).inv.app F)) :=
    (Scheme.Modules.pullbackComp a (projection X _)).inv.naturality _
  rw [reassoc_of% hn, Scheme.Modules.pullbackCongr_inv_app_comp_eqToHom_assoc _ F.obj]

end TwistingSheaf

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
