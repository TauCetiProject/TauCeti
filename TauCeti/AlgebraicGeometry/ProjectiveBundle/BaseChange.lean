/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.TwistingSheaf.Iso
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback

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
`GradedQuasicoherentAlgebra.isPullback_relativeProjPullbackHom`.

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
(`ProjectiveBundles.projectiveBundle.pullbackHomTwistingSheafHom_app_pullbackSectionsLE`).

## Main declarations

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHom g F`: the morphism
  `P(g^* F) ⟶ P(F)` over `g`, characterized by `relativeProjPullbackIso_inv_pullbackHom`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isPullback`: formation of the
  projective bundle commutes with arbitrary base change.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomTwistingSheafIso g F m`:
  the isomorphism `(P(g^* F) ⟶ P(F))^* 𝒪(m) ≅ 𝒪(m)`.
* `projectiveBundle.pullbackHom_pullback_universalQuotient`: the base change preserves the
  tautological quotient.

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
      (projection Y F.obj) := by
  have h := (isPullback_relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g).flip
  have h₀ : IsPullback (relativeProjPullbackIso g F).hom
      (projection X ((QuasicoherentSheaf.pullback g).obj F).obj)
      ((GradedQuasicoherentAlgebra.pullback g).obj
        ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h' := (h₀.paste_horiz h).flip
  rw [Category.id_comp] at h'
  exact h'

/-- The morphism `P(g^* F) ⟶ P(F)` lies over `g : X ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem pullbackHom_projection :
    pullbackHom g F ≫ projection Y F.obj =
      projection X ((QuasicoherentSheaf.pullback g).obj F).obj ≫ g :=
  (isPullback g F).w.symm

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

/-- The comparison of twisting sheaves along `P(g^* F) ⟶ P(F)` is an isomorphism. -/
instance isIso_pullbackHomTwistingSheafHom (m : ℤ) :
    IsIso (pullbackHomTwistingSheafHom g F m) := by
  have e₁ : IsIso (((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom.hom.hom
      1) :=
    ⟨((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).inv.hom.hom 1,
      congrArg (fun φ ↦ φ.hom.hom 1)
        ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom_inv_id,
      congrArg (fun φ ↦ φ.hom.hom 1)
        ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).inv_hom_id⟩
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
  rw [pullbackHomTwistingSheafHom]
  exact IsIso.comp_isIso' ((Scheme.Modules.pullbackComp _ _).app _).isIso_inv
    (IsIso.comp_isIso' e₃ (IsIso.comp_isIso' ((Scheme.Modules.pullbackCongr _).app _).isIso_hom e₂))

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

/-- In degree one, the isomorphism `g^* (Sym F) ≅ Sym (g^* F)` sends the pullback of the image of a
section `s` of `F` in `Sym¹ F` to the image of the pullback of `s` in `Sym¹ (g^* F)`. -/
private theorem pullbackGradedSymmetricAlgebraIso_hom_app_pullbackSectionsLE {V : X.Opens}
    {U : Y.Opens} (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    (((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom.hom.hom 1).app V
      (Scheme.Modules.Hom.app
        (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g
          ((gradedSymmetricAlgebra Y).obj F) 1).symm) V
        (g.pullbackSectionsLE _ U V hVU ((gradedSymmetricAlgebraXOneIso F).inv.app U s))) =
      (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
        (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
          (g.pullbackSectionsLE F.obj U V hVU s)) := by
  -- the inverse `Sym (g^* F) ⟶ g^* (Sym F)` sends the right-hand side to the section the
  -- left-hand side is applied to
  have hm := congrArg (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm ≫ ·)
    (gradedSymmetricAlgebraXOneIso_inv_symmetricAlgebraPullbackToPullback g F)
  -- `hm` mixes the categories `X.Modules` and `SheafOfModules X.ringCatSheaf`, so the transports
  -- are cancelled for abstract modules
  have key {P Q R S : X.Modules} (a : P = Q) (b : Q = P) (m : P ⟶ R) (c : R = S) :
      eqToHom a ≫ eqToHom b ≫ m ≫ eqToHom c = m ≫ eqToHom c := by
    subst a
    simp
  replace hm := hm.trans (key _ _ _ _)
  have hs := (congr(Scheme.Modules.Hom.app $hm V (g.pullbackSectionsLE F.obj U V hVU s))).trans
    (congrArg (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g
      ((gradedSymmetricAlgebra Y).obj F) 1).symm) V)
      (Scheme.Hom.pullbackSectionsLE_naturality g F.obj U V hVU _ s))
  refine (congrArg _ hs.symm).trans ?_
  -- and the composite `Sym (g^* F) ⟶ g^* (Sym F) ⟶ Sym (g^* F)` is the identity
  have hinv := congrArg (fun φ ↦ Scheme.Modules.Hom.app (φ.hom.hom.hom 1) V
    ((gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
      (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
        (g.pullbackSectionsLE F.obj U V hVU s))))
    (pullbackGradedSymmetricAlgebraIso g F).inv_hom_id
  rw [pullbackGradedSymmetricAlgebraIso_inv] at hinv
  exact hinv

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

/-- Pulling a section `s` of `F` back along `P(g^* F) ⟶ X ⟶ Y`, moving it to
`P(g^* F) ⟶ P(F) ⟶ Y` and applying the tautological quotient of `P(F)` gives the pullback along
`P(g^* F) ⟶ P(F)` of the section `s / 1` of `𝒪(1)`. -/
private theorem universalQuotient_app_pullbackSectionsLE_pullbackHom {U : Y.Opens} {V : X.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    (((Scheme.Modules.pullbackCongr (pullbackHom_projection g F)).app F.obj).inv ≫
      (Scheme.Modules.pullbackComp (pullbackHom g F) (projection Y F.obj)).inv.app F.obj ≫
        (Scheme.Modules.pullback (pullbackHom g F)).map (universalQuotient Y F.obj)).app _
        ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU) s) =
      (pullbackHom g F).pullbackSectionsLE _ (projection Y F.obj ⁻¹ᵁ U) _
        (projection_preimage_le_pullbackHom_preimage g F hVU)
        ((((gradedSymmetricAlgebra Y).obj ⟨F.obj, inferInstance⟩).obj.relativeProjToTwistingSheaf
          Nat.cast_one).app U
            ((gradedSymmetricAlgebraXOneIso ⟨F.obj, inferInstance⟩).inv.app U s)) := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_congr _ F.obj U _
    ((projection X _).preimage_mono hVU) (pullbackHom_projection g F).symm s)).trans ?_
  refine (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE (projection Y F.obj)
    F.obj U (pullbackHom g F) _ le_rfl (universalQuotient Y F.obj)
    (projection_preimage_le_pullbackHom_preimage g F hVU) s).trans ?_
  refine congrArg _ ((congrArg _ (Scheme.Hom.pullbackSectionsLE_self _ _ _ _)).trans ?_)
  exact universalQuotient_app_pullbackSections Y F.obj U s

/-- **The comparison of twisting sheaves sends the pullback of `s / 1` to `g^* s / 1`.** For
affine opens `U` of `Y` and `V ≤ g⁻¹ U` of `X` and a section `s` of `F` over `U`, the comparison
`pullbackHomTwistingSheafHom g F 1` sends the pullback along `P(g^* F) ⟶ P(F)` of the section
`s / 1` of `𝒪(1)` on `P(F)` to the section `g^* s / 1` of `𝒪(1)` on `P(g^* F)`, over the preimage
of `V`. -/
theorem pullbackHomTwistingSheafHom_app_pullbackSectionsLE {U : Y.Opens}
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
    (rfl)
  have hP := (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE
    (relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g)
    (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjTwistingSheaf 1)
    (projection Y F.obj ⁻¹ᵁ U) (relativeProjPullbackIso g F).hom _
    (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage _ g hVU)
    (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g 1) hW
    ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
      ((gradedSymmetricAlgebraXOneIso F).inv.app U s))).trans (congrArg _
    (relativeProjPullbackTwistingSheafHom_app_relativeProjToTwistingSheaf _ g 1 Nat.cast_one
      (V := ⟨V, hV⟩) (U := ⟨U, hU⟩) hVU ((gradedSymmetricAlgebraXOneIso F).inv.app U s)))
  rw [pullbackHomTwistingSheafHom, hx]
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

/-- The two sides of `pullbackHom_pullback_universalQuotient`, precomposed with the identification
of the pullbacks of `F` along `P(g^* F) ⟶ X ⟶ Y` and `P(g^* F) ⟶ P(F) ⟶ Y`, agree on the pullback
of a section `s` of `F` over an affine open `U` of `Y`, restricted to the preimage of an affine open
`V ≤ g⁻¹ U` of `X`: both are the section `g^* s / 1` of `𝒪(1)`. -/
private theorem pullbackHom_pullback_universalQuotient_app {U : Y.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    (((Scheme.Modules.pullbackCongr (pullbackHom_projection g F)).app F.obj).inv ≫
      (Scheme.Modules.pullbackComp (pullbackHom g F) (projection Y F.obj)).inv.app F.obj ≫
        (Scheme.Modules.pullback (pullbackHom g F)).map (universalQuotient Y F.obj) ≫
          pullbackHomTwistingSheafHom g F 1).app _
        ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU) s) =
      ((Scheme.Modules.pullbackComp (projection X _) g).inv.app F.obj ≫
        (Scheme.Modules.pullback (projection X _)).map
          (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) ≫
        universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj).app _
          ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU)
            s) := by
  refine Eq.trans ?_ (universalQuotient_app_pullbackSectionsLE_comp g F hVU s).symm
  rw [← Category.assoc, ← Category.assoc, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Category.assoc, universalQuotient_app_pullbackSectionsLE_pullbackHom g F hVU s]
  exact pullbackHomTwistingSheafHom_app_pullbackSectionsLE g F hU hV hVU s

/-- **The base change `P(g^* F) ⟶ P(F)` pulls the tautological quotient back to the tautological
quotient.** Through the identifications of pullbacks along `P(g^* F) ⟶ P(F) ⟶ Y` and
`P(g^* F) ⟶ X ⟶ Y`, the pullback of `π^* F ⟶ 𝒪(1)` followed by the comparison of twists
`pullbackHomTwistingSheafHom g F 1` is the tautological quotient `π^* g^* F ⟶ 𝒪(1)` of `P(g^* F)`.
-/
theorem pullbackHom_pullback_universalQuotient :
    (Scheme.Modules.pullbackComp (pullbackHom g F) (projection Y F.obj)).inv.app F.obj ≫
        (Scheme.Modules.pullback (pullbackHom g F)).map (universalQuotient Y F.obj) ≫
          pullbackHomTwistingSheafHom g F 1 =
      (Scheme.Modules.pullbackCongr (pullbackHom_projection g F)).hom.app F.obj ≫
        (Scheme.Modules.pullbackComp (projection X _) g).inv.app F.obj ≫
          (Scheme.Modules.pullback (projection X _)).map
            (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) ≫
            universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj := by
  -- both sides are compared on pullbacks of sections `s` of `F` over affine opens `U` of `Y`, whose
  -- values are determined by their restrictions to the preimages of affine opens `V ≤ g⁻¹ U`
  refine (Iso.inv_comp_eq ((Scheme.Modules.pullbackCongr (pullbackHom_projection g F)).app
    F.obj)).mp ?_
  have ext {P : Scheme.{u}} (p : P ⟶ X) {N : P.Modules}
      {φ ψ : (Scheme.Modules.pullback (p ≫ g)).obj F.obj ⟶ N}
      (h : ∀ U : Y.Opens, IsAffineOpen U → ∀ V : X.Opens, IsAffineOpen V → ∀ (hVU : V ≤ g ⁻¹ᵁ U)
        (s : Γ(F.obj, U)),
        φ.app (p ⁻¹ᵁ V) ((p ≫ g).pullbackSectionsLE F.obj U (p ⁻¹ᵁ V) (p.preimage_mono hVU) s) =
          ψ.app (p ⁻¹ᵁ V) ((p ≫ g).pullbackSectionsLE F.obj U (p ⁻¹ᵁ V) (p.preimage_mono hVU) s)) :
      φ = ψ := by
    refine Scheme.Modules.pullback_hom_ext_of_isAffineOpen fun U hU s ↦
      Scheme.Modules.sections_ext_of_isAffineOpen (M := (Scheme.Modules.pushforward p).obj N)
        (V := g ⁻¹ᵁ U) fun V hV hVU ↦ ?_
    -- restricting the value on the pullback of `s` is evaluating on the restricted pullback
    have hφ := φ.naturality_apply (homOfLE (p.preimage_mono hVU))
      ((p ≫ g).pullbackSections F.obj U s)
    have hψ := ψ.naturality_apply (homOfLE (p.preimage_mono hVU))
      ((p ≫ g).pullbackSections F.obj U s)
    have hs := (congrArg _ (Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ s).symm).trans
      ((h U hU V hV hVU s).trans (congrArg _ (Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ s)))
    exact hφ.symm.trans (hs.trans hψ)
  exact ext (projection X _) fun U hU V hV hVU s ↦
    pullbackHom_pullback_universalQuotient_app g F hU hV hVU s

end TwistingSheaf

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
