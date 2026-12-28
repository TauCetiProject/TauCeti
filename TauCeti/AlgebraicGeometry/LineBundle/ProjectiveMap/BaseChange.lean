/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.SectionAlgebra
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Functoriality

/-!
# Flat base change of the morphism to the relative `Proj` of the section algebra

Let `g' ≫ f = f' ≫ g` be a cartesian square of schemes, with `g : S' ⟶ S` flat and `f : X ⟶ S`,
`f' : X' ⟶ S'` quasi-compact and quasi-separated, and let `L` be an invertible sheaf on `X`. Flat
base change identifies the section algebra `A' = ⨁ₙ f'_* Symⁿ (g'^* L)` of the pulled-back sheaf
with the pullback `g^* A` of the section algebra `A = ⨁ₙ f_* Symⁿ L`
(`InvertibleSheaf.sectionAlgebraBaseChangeIso`), so `Proj_{S'}(A')` is the base change of
`Proj_S(A)` along `g` (`InvertibleSheaf.isPullback_relativeProjSectionAlgebraPullbackHom`), through
the morphism `InvertibleSheaf.relativeProjSectionAlgebraPullbackHom : Proj_{S'}(A') ⟶ Proj_S(A)`.

When `L` and `g'^* L` are relatively globally generated, the canonical morphisms
`X ⟶ Proj_S(A)` and `X' ⟶ Proj_{S'}(A')` (`InvertibleSheaf.toRelativeProjSectionAlgebra`) commute
with this base change
(`InvertibleSheaf.toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom`), and the
resulting square is cartesian (`InvertibleSheaf.isPullback_toRelativeProjSectionAlgebra`): `X'` is
the preimage of `X` in `Proj_{S'}(A')`. This is the base-change coherence of the recovery of a
polarised scheme from its section algebra, along which SGA 1, Exposé VIII, §7 descends polarised
schemes: a descent datum on `X` over `S'` induces one on `A'`, and the open subscheme `X'` of
`Proj_{S'}(A')` is then stable under the induced descent datum on `Proj_{S'}(A')`.

The proof follows the three factors of `toRelativeProjSectionAlgebra`. The inverse of the
projection `Proj_X(Sym L) ⟶ X` commutes with base change because the projection does. The flat base
change isomorphism of section algebras is the mate of the comparison `f'^* g^* ≅ g'^* f^*`, so it
intertwines the counits `f^* A ⟶ Sym L` and `f'^* A' ⟶ Sym (g'^* L)`
(`GradedQuasicoherentAlgebra.pullback_map_pushforwardBaseChange_app_comp_counit`). The projections
of the base change of relative `Proj` are natural in the graded algebra and compatible with the
commutative square (`TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Functoriality`).

## Main declarations

* `InvertibleSheaf.relativeProjSectionAlgebraPullbackHom`: the morphism
  `Proj_{S'}(⨁ₙ f'_* Symⁿ (g'^* L)) ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`, cartesian over `g`
  (`isPullback_relativeProjSectionAlgebraPullbackHom`).
* `InvertibleSheaf.toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom`: the
  morphism to the relative `Proj` of the section algebra commutes with flat base change.
* `InvertibleSheaf.isPullback_toRelativeProjSectionAlgebra`: the square it forms with `g'` is
  cartesian.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* [The Stacks Project, Lemma 27.16.10](https://stacks.math.columbia.edu/tag/01O3), for base change
  of relative `Proj`.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry ProjectiveBundles GradedQuasicoherentAlgebra

universe u

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']

/-- The comparison `g'^* Sym L ≅ Sym (g'^* L)` of graded symmetric algebras with pullback. -/
private def pullbackSymIso (g' : X' ⟶ X) (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullback g').obj
        ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)) ≅
      (gradedSymmetricAlgebra X').obj ((toQuasicoherent X').obj ((pullback g').obj L)) :=
  pullbackGradedSymmetricAlgebraIso g' _ ≪≫
    (gradedSymmetricAlgebra X').mapIso ((pullbackToQuasicoherentIso g').app L).symm

/-- The flat base change of section algebras is compatible with the counits: pulled back along
`f'`, followed by the counit `f'^* f'_* Sym (g'^* L) ⟶ Sym (g'^* L)`, it is the comparison
`f'^* g^* ≅ g'^* f^*` followed by the pullback along `g'` of the counit `f^* f_* Sym L ⟶ Sym L`
and by `g'^* Sym L ≅ Sym (g'^* L)`. -/
private theorem pullback_map_sectionAlgebraBaseChangeIso_hom_comp_sectionAlgebraCounit
    (H : IsPullback g' f' f g) [Flat g] (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullback f').map (sectionAlgebraBaseChangeIso H L).hom ≫
        sectionAlgebraCounit ((pullback g').obj L) f' =
      (pullbackCompIsoOfCommSq H.toCommSq).inv.app ((sectionAlgebra f).obj L) ≫
        (GradedQuasicoherentAlgebra.pullback g').map (sectionAlgebraCounit L f) ≫
          (pullbackSymIso g' L).hom := by
  have e : (sectionAlgebraBaseChangeIso H L).hom =
      (pushforwardBaseChange H.toCommSq).app _ ≫
        (pushforward f').map (pullbackSymIso g' L).hom := by
    rw [sectionAlgebraBaseChangeIso_hom]
    rfl
  rw [e, sectionAlgebraCounit_def, sectionAlgebraCounit_def]
  -- The section algebra is the pushforward of `Sym L` only after unfolding `sectionAlgebra`, so
  -- the factors are rewritten up to that unfolding.
  erw [Functor.map_comp, Category.assoc, Adjunction.counit_naturality,
    pullback_map_pushforwardBaseChange_app_comp_counit_assoc]
  rfl

/-- The inverse of the projection `Proj_X(Sym L) ⟶ X` commutes with base change along `g'`: on
`X' ≅ Proj_{X'}(Sym (g'^* L))` it is followed by the identification with `Proj_{X'}(g'^* Sym L)`
and by the projection `Proj_{X'}(g'^* Sym L) ⟶ Proj_X(Sym L)`. -/
private theorem comp_rankOne_inv (g' : X' ⟶ X) (L : InvertibleSheaf X) :
    g' ≫ (projectiveBundle.rankOne L).inv =
      (projectiveBundle.rankOne ((pullback g').obj L)).inv ≫
        CommMon.relativeProjMap (pullbackSymIso g' L).hom.hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso (pullbackSymIso g' L).hom.hom U) ≫
        relativeProjPullbackHom ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L))
          g' := by
  refine (cancel_mono (projectiveBundle.rankOne L).hom).mp ?_
  have h₁ := relativeProjPullbackHom_relativeProjToBase
    ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)) g'
  have h₂ := CommMon.relativeProjMap_relativeProjToBase (pullbackSymIso g' L).hom.hom
    (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso (pullbackSymIso g' L).hom.hom U)
  have h₃ := projectiveBundle.rankOne_inv_projection ((pullback g').obj L)
  have h₄ := projectiveBundle.rankOne_inv_projection L
  rw [projectiveBundle.rankOne_hom]
  -- `Proj_X(Sym L)` is `projectiveBundle X L.obj` and its structure morphism is the projection
  -- only after unfolding, so the equations are chained as terms.
  refine ((Category.assoc _ _ _).trans
    ((congrArg (g' ≫ ·) h₄).trans (Category.comp_id g'))).trans
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ g') h₂)))))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ g') h₃).trans (Category.id_comp g')))).symm

variable (H : IsPullback g' f' f g) [Flat g] (L : InvertibleSheaf X)
  (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)
  (hL' : (LineBundleClass.mk ((pullback g').obj L)).IsRelativelyGloballyGenerated f')

/-- The last two factors of `toRelativeProjSectionAlgebra` commute with flat base change. -/
private theorem relativeProjMap_sectionAlgebraCounit_comp_baseChange :
    CommMon.relativeProjMap (sectionAlgebraCounit ((pullback g').obj L) f').hom
        (irrelevant_le_map_sectionAlgebraCounit _ f' hL') ≫
      relativeProjPullbackHom ((sectionAlgebra f').obj ((pullback g').obj L)) f' ≫
        CommMon.relativeProjMap (sectionAlgebraBaseChangeIso H L).hom.hom
          (fun U _ ↦
            CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U) ≫
        relativeProjPullbackHom ((sectionAlgebra f).obj L) g =
      CommMon.relativeProjMap (pullbackSymIso g' L).hom.hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso (pullbackSymIso g' L).hom.hom U) ≫
        relativeProjPullbackHom ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)) g' ≫
          CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
            (irrelevant_le_map_sectionAlgebraCounit L f hL) ≫
          relativeProjPullbackHom ((sectionAlgebra f).obj L) f := by
  have hc := irrelevant_le_map_sectionAlgebraCounit L f hL
  have hc' := irrelevant_le_map_sectionAlgebraCounit _ f' hL'
  have hE (U : X'.Opens) (_ : IsAffineOpen U) := CommMon.irrelevant_le_map_of_isIso
    ((GradedQuasicoherentAlgebra.pullback f').map (sectionAlgebraBaseChangeIso H L).hom).hom U
  have hκ' (U : X'.Opens) (_ : IsAffineOpen U) := CommMon.irrelevant_le_map_of_isIso
    ((pullbackCompIsoOfCommSq H.toCommSq).hom.app ((sectionAlgebra f).obj L)).hom U
  have hσ (U : X'.Opens) (_ : IsAffineOpen U) :=
    CommMon.irrelevant_le_map_of_isIso (pullbackSymIso g' L).hom.hom U
  have hσ' (U : X'.Opens) (_ : IsAffineOpen U) :=
    CommMon.irrelevant_le_map_of_isIso (pullbackSymIso g' L).inv.hom U
  -- the counits and the flat base change of section algebras
  have hK := pullback_map_sectionAlgebraBaseChangeIso_hom_comp_sectionAlgebraCounit H L
  have hgc : (GradedQuasicoherentAlgebra.pullback g').map (sectionAlgebraCounit L f) =
      (pullbackCompIsoOfCommSq H.toCommSq).hom.app ((sectionAlgebra f).obj L) ≫
        ((GradedQuasicoherentAlgebra.pullback f').map (sectionAlgebraBaseChangeIso H L).hom ≫
          sectionAlgebraCounit ((pullback g').obj L) f') ≫ (pullbackSymIso g' L).inv := by
    rw [hK]
    simp
  have hgc' : ∀ U : X'.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (((GradedQuasicoherentAlgebra.pullback g').obj
        ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L))).obj.gradedSectionsGrading
          U) ≤
        (HomogeneousIdeal.irrelevant (((GradedQuasicoherentAlgebra.pullback g').obj
          ((GradedQuasicoherentAlgebra.pullback f).obj
            ((sectionAlgebra f).obj L))).obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom
            ((GradedQuasicoherentAlgebra.pullback g').map (sectionAlgebraCounit L f)).hom U) := by
    rw [hgc]
    simp only [ObjectProperty.FullSubcategory.comp_hom]
    exact CommMon.irrelevant_le_map_comp _ _ hκ'
      (CommMon.irrelevant_le_map_comp _ _ (CommMon.irrelevant_le_map_comp _ _ hE hc') hσ')
  have h₁ := relativeProjMap_pullback_map_comp_relativeProjPullbackHom_assoc f'
    (sectionAlgebraBaseChangeIso H L).hom
    (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U) hE
    (relativeProjPullbackHom ((sectionAlgebra f).obj L) g)
  have h₂ := relativeProjMap_pullbackCompIsoOfCommSq_hom_comp_relativeProjPullbackHom H.toCommSq
    ((sectionAlgebra f).obj L)
  have h₃ := relativeProjMap_pullback_map_comp_relativeProjPullbackHom_assoc g'
    (sectionAlgebraCounit L f) hc hgc' (relativeProjPullbackHom ((sectionAlgebra f).obj L) f)
  rw [← h₁, ← h₂, ← h₃]
  -- compose the induced morphisms of relative `Proj`s into the morphism induced by one composite
  have hEc := CommMon.irrelevant_le_map_comp _ _ hE hc'
  rw [← Category.assoc, ← CommMon.relativeProjMap_comp _ _ hE hc' hEc, ← Category.assoc,
    ← CommMon.relativeProjMap_comp _ _ hκ' hEc (CommMon.irrelevant_le_map_comp _ _ hκ' hEc)]
  conv_rhs => rw [← Category.assoc, ← CommMon.relativeProjMap_comp _ _ hgc' hσ
    (CommMon.irrelevant_le_map_comp _ _ hgc' hσ)]
  congr 1
  refine CommMon.relativeProjMap_congr ?_ _ _
  rw [hgc]
  simp

/-- **The base change morphism of relative `Proj`s of section algebras.** For a cartesian square
`g' ≫ f = f' ≫ g` with `g` flat, the morphism
`Proj_{S'}(⨁ₙ f'_* Symⁿ (g'^* L)) ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`: the identification with the
relative `Proj` of the pulled-back section algebra (`InvertibleSheaf.sectionAlgebraBaseChangeIso`),
followed by the projection of the base change of relative `Proj`. -/
def relativeProjSectionAlgebraPullbackHom :
    ((sectionAlgebra f').obj ((pullback g').obj L)).obj.relativeProj ⟶
      ((sectionAlgebra f).obj L).obj.relativeProj :=
  CommMon.relativeProjMap (sectionAlgebraBaseChangeIso H L).hom.hom
      (fun U _ ↦
        CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U) ≫
    relativeProjPullbackHom ((sectionAlgebra f).obj L) g

/-- The defining equation of `relativeProjSectionAlgebraPullbackHom`. -/
theorem relativeProjSectionAlgebraPullbackHom_def :
    relativeProjSectionAlgebraPullbackHom H L =
      CommMon.relativeProjMap (sectionAlgebraBaseChangeIso H L).hom.hom
          (fun U _ ↦
            CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U) ≫
        relativeProjPullbackHom ((sectionAlgebra f).obj L) g :=
  (rfl)

/-- **The relative `Proj` of the section algebra commutes with flat base change.** The square
formed by `relativeProjSectionAlgebraPullbackHom`, the structure morphisms and `g` is cartesian. -/
theorem isPullback_relativeProjSectionAlgebraPullbackHom :
    IsPullback ((sectionAlgebra f').obj ((pullback g').obj L)).obj.relativeProjToBase
      (relativeProjSectionAlgebraPullbackHom H L) g
      ((sectionAlgebra f).obj L).obj.relativeProjToBase := by
  have h := (isPullback_relativeProjPullbackHom ((sectionAlgebra f).obj L) g).flip
  have h₀ : IsPullback
      (CommMon.relativeProjMap (sectionAlgebraBaseChangeIso H L).hom.hom
        (fun U _ ↦
          CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U))
      ((sectionAlgebra f').obj ((pullback g').obj L)).obj.relativeProjToBase
      ((GradedQuasicoherentAlgebra.pullback g).obj
        ((sectionAlgebra f).obj L)).obj.relativeProjToBase
      (𝟙 S') := by
    have := (CommMon.relativeProjMapIso
      (A := ((sectionAlgebra f').obj ((pullback g').obj L)).obj)
      (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((sectionAlgebra f).obj L)).obj)
      ((ObjectProperty.ι _).mapIso (sectionAlgebraBaseChangeIso H L))).isIso_hom
    rw [CommMon.relativeProjMapIso_hom] at this
    -- `ObjectProperty.ι` sends a morphism `φ` of graded quasicoherent algebras to `φ.hom`
    have : IsIso (CommMon.relativeProjMap (sectionAlgebraBaseChangeIso H L).hom.hom
        (fun U _ ↦
          CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U)) :=
      this
    exact IsPullback.of_horiz_isIso ⟨(CommMon.relativeProjMap_relativeProjToBase _ _).trans
      (Category.comp_id _).symm⟩
  have h' := (h₀.paste_horiz h).flip
  rw [Category.id_comp] at h'
  exact h'

/-- The base change morphism of relative `Proj`s of section algebras lies over `g`. -/
@[reassoc (attr := simp)]
theorem relativeProjSectionAlgebraPullbackHom_relativeProjToBase :
    relativeProjSectionAlgebraPullbackHom H L ≫ ((sectionAlgebra f).obj L).obj.relativeProjToBase =
      ((sectionAlgebra f').obj ((pullback g').obj L)).obj.relativeProjToBase ≫ g :=
  (isPullback_relativeProjSectionAlgebraPullbackHom H L).w.symm

/-- **The morphism to the relative `Proj` of the section algebra commutes with flat base change.**
For a cartesian square `g' ≫ f = f' ≫ g` with `g` flat and `f`, `f'` quasi-compact and
quasi-separated, and a relatively globally generated invertible sheaf `L` on `X` whose pullback
`g'^* L` is relatively globally generated for `f'`, the morphism
`X' ⟶ Proj_{S'}(⨁ₙ f'_* Symⁿ (g'^* L))` followed by the base change morphism to
`Proj_S(⨁ₙ f_* Symⁿ L)` is `g'` followed by the morphism `X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`. -/
@[reassoc]
theorem toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom :
    toRelativeProjSectionAlgebra ((pullback g').obj L) f' hL' ≫
        relativeProjSectionAlgebraPullbackHom H L =
      g' ≫ toRelativeProjSectionAlgebra L f hL := by
  rw [relativeProjSectionAlgebraPullbackHom_def, toRelativeProjSectionAlgebra_def,
    toRelativeProjSectionAlgebra_def]
  -- `Proj_X(Sym L)` is `projectiveBundle X L.obj` only after unfolding, so the equations are
  -- chained as terms.
  have hV := congrArg (· ≫ CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
      (irrelevant_le_map_sectionAlgebraCounit L f hL) ≫
    relativeProjPullbackHom ((sectionAlgebra f).obj L) f) (comp_rankOne_inv g' L)
  refine (Category.assoc _ _ _).trans
    ((congrArg ((projectiveBundle.rankOne ((pullback g').obj L)).inv ≫ ·)
      ((Category.assoc _ _ _).trans
        (relativeProjMap_sectionAlgebraCounit_comp_baseChange H L hL hL'))).trans ?_)
  exact (congrArg ((projectiveBundle.rankOne ((pullback g').obj L)).inv ≫ ·)
    (Category.assoc _ _ _).symm).trans
      (((Category.assoc _ _ _).symm.trans hV.symm).trans (Category.assoc _ _ _))

/-- **The morphism to the relative `Proj` of the section algebra is a base change.** For a
cartesian square `g' ≫ f = f' ≫ g` with `g` flat, the square formed by the morphisms
`X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)` and `X' ⟶ Proj_{S'}(⨁ₙ f'_* Symⁿ (g'^* L))`, by `g'` and by the
base change morphism
`relativeProjSectionAlgebraPullbackHom` is cartesian: `X'` is the preimage of `X` in
`Proj_{S'}(⨁ₙ f'_* Symⁿ (g'^* L))`. -/
theorem isPullback_toRelativeProjSectionAlgebra :
    IsPullback g' (toRelativeProjSectionAlgebra ((pullback g').obj L) f' hL')
      (toRelativeProjSectionAlgebra L f hL) (relativeProjSectionAlgebraPullbackHom H L) := by
  refine IsPullback.of_bot ?_
    (toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom H L hL hL').symm
    (isPullback_relativeProjSectionAlgebraPullbackHom H L).flip
  rw [toRelativeProjSectionAlgebra_relativeProjToBase,
    toRelativeProjSectionAlgebra_relativeProjToBase]
  exact H

end TauCeti.AlgebraicGeometry.InvertibleSheaf
