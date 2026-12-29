/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.SectionAlgebra
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Functoriality
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Flat base change of the morphism to the relative `Proj` of the section algebra

Let `g' ≫ f = f' ≫ g` be a cartesian square of schemes, with `g : S' ⟶ S` flat and `f : X ⟶ S`,
`f' : X' ⟶ S'` quasi-compact and quasi-separated, and let `L` be an invertible sheaf on `X`. Flat
base change identifies the section algebra `A' = ⨁ₙ f'_* Symⁿ (g'^* L)` of the pulled-back sheaf
with the pullback `g^* A` of the section algebra `A = ⨁ₙ f_* Symⁿ L`
(`InvertibleSheaf.sectionAlgebraBaseChangeIso`). The statements below allow an isomorphism
`e : g'^* L ≅ M` of invertible sheaves on `X'`, as when `M` is a polarisation descended along `g`;
the plain flat base change is `e = Iso.refl _`. Composing with the section algebra of `e`,
`Proj_{S'}(⨁ₙ f'_* Symⁿ M)` is the base change of `Proj_S(A)` along `g`
(`InvertibleSheaf.isPullback_relativeProjSectionAlgebraPullbackHom`), through the morphism
`InvertibleSheaf.relativeProjSectionAlgebraPullbackHom : Proj_{S'}(⨁ₙ f'_* Symⁿ M) ⟶ Proj_S(A)`.

When `L` and `M` are relatively globally generated, the canonical morphisms `X ⟶ Proj_S(A)` and
`X' ⟶ Proj_{S'}(⨁ₙ f'_* Symⁿ M)` (`InvertibleSheaf.toRelativeProjSectionAlgebra`) commute with
this base change
(`InvertibleSheaf.toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom`). The
resulting square is cartesian (`InvertibleSheaf.isPullback_toRelativeProjSectionAlgebra`): `X'` is
the fibre product `X ×_{Proj_S(A)} Proj_{S'}(⨁ₙ f'_* Symⁿ M)`. So the image of `X'` is the
preimage of the image of `X` (`InvertibleSheaf.preimage_range_toRelativeProjSectionAlgebra`), and
when `g'` is surjective the image of `X` is the image of the image of `X'`
(`InvertibleSheaf.range_toRelativeProjSectionAlgebra`). This is the base-change coherence of the
recovery of a polarised scheme from its section algebra (SGA 1, Exposé VIII, §7).

The proof follows the three factors of `toRelativeProjSectionAlgebra`; the isomorphism `e` is
absorbed by the naturality of `toRelativeProjSectionAlgebra` in the invertible sheaf
(`InvertibleSheaf.toRelativeProjSectionAlgebra_comp_relativeProjMap_sectionAlgebra_map`). The
inverse of the projection `Proj_X(Sym L) ⟶ X` commutes with base change because the projection does
(`ProjectiveBundles.projectiveBundle.comp_rankOne_inv`). The flat base change isomorphism of
section algebras is the mate of the comparison `f'^* g^* ≅ g'^* f^*`, so it intertwines the counits
`f^* A ⟶ Sym L` and `f'^* A' ⟶ Sym (g'^* L)`
(`GradedQuasicoherentAlgebra.pullback_map_pushforwardBaseChange_app_comp_counit`,
`InvertibleSheaf.pullback_map_sectionAlgebraBaseChangeIso_hom_comp_sectionAlgebraCounit`). The
projections of the base change of relative `Proj` are natural in the graded algebra and compatible
with the commutative square (`TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Functoriality`),
and the base change square of relative `Proj`s is that of
`GradedQuasicoherentAlgebra.isPullback_relativeProjMapIso_hom_comp_relativeProjPullbackHom`.

## Main declarations

* `InvertibleSheaf.relativeProjSectionAlgebraPullbackHom`: the morphism
  `Proj_{S'}(⨁ₙ f'_* Symⁿ M) ⟶ Proj_S(⨁ₙ f_* Symⁿ L)` for `e : g'^* L ≅ M`, cartesian over `g`
  (`isPullback_relativeProjSectionAlgebraPullbackHom`).
* `InvertibleSheaf.toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom`: the
  morphism to the relative `Proj` of the section algebra commutes with flat base change.
* `InvertibleSheaf.isPullback_toRelativeProjSectionAlgebra`: the square it forms with `g'` is
  cartesian.
* `InvertibleSheaf.preimage_range_toRelativeProjSectionAlgebra` and
  `InvertibleSheaf.range_toRelativeProjSectionAlgebra`: the images of `X'` and `X` in the relative
  `Proj`s determine each other, the second when `g'` is surjective.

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

/-- The flat base change of section algebras is compatible with the counits: pulled back along
`f'`, followed by the counit `f'^* f'_* Sym (g'^* L) ⟶ Sym (g'^* L)`, it is the comparison
`f'^* g^* ≅ g'^* f^*` followed by the pullback along `g'` of the counit `f^* f_* Sym L ⟶ Sym L`
and by `g'^* Sym L ≅ Sym (g'^* L)`. -/
@[reassoc]
theorem pullback_map_sectionAlgebraBaseChangeIso_hom_comp_sectionAlgebraCounit
    (H : IsPullback g' f' f g) [Flat g] (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullback f').map (sectionAlgebraBaseChangeIso H L).hom ≫
        sectionAlgebraCounit ((pullback g').obj L) f' =
      (pullbackCompIsoOfCommSq H.toCommSq).inv.app ((sectionAlgebra f).obj L) ≫
        (GradedQuasicoherentAlgebra.pullback g').map (sectionAlgebraCounit L f) ≫
          (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom := by
  rw [sectionAlgebraBaseChangeIso_hom, sectionAlgebraCounit_def, sectionAlgebraCounit_def]
  -- The section algebra is the pushforward of `Sym L` only after unfolding `sectionAlgebra`, so
  -- the factors are rewritten up to that unfolding.
  erw [Functor.map_comp, Category.assoc, Adjunction.counit_naturality,
    pullback_map_pushforwardBaseChange_app_comp_counit_assoc]
  -- The two sides differ only in the object `(sectionAlgebra f).obj L` at which the comparison
  -- `f'^* g^* ≅ g'^* f^*` is taken, which is `(pushforward f).obj (Sym L)` by definition
  -- (`sectionAlgebra_obj`).
  rfl

variable (H : IsPullback g' f' f g) [Flat g] (L : InvertibleSheaf X)
  (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)
  (hL' : (LineBundleClass.mk ((pullback g').obj L)).IsRelativelyGloballyGenerated f')

/-- The last two factors of `toRelativeProjSectionAlgebra` commute with flat base change. -/
private theorem relativeProjMap_sectionAlgebraCounit_comp_baseChange :
    (CommMon.relativeProjMap (sectionAlgebraCounit ((pullback g').obj L) f').hom
        (irrelevant_le_map_sectionAlgebraCounit _ f' hL') ≫
      relativeProjPullbackHom ((sectionAlgebra f').obj ((pullback g').obj L)) f') ≫
        CommMon.relativeProjMap (sectionAlgebraBaseChangeIso H L).hom.hom
          (fun U _ ↦
            CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U) ≫
        relativeProjPullbackHom ((sectionAlgebra f).obj L) g =
      (CommMon.relativeProjMap (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom.hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso
            (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom.hom U) ≫
        relativeProjPullbackHom ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)) g') ≫
          CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
            (irrelevant_le_map_sectionAlgebraCounit L f hL) ≫
          relativeProjPullbackHom ((sectionAlgebra f).obj L) f := by
  simp only [Category.assoc]
  have hc := irrelevant_le_map_sectionAlgebraCounit L f hL
  have hc' := irrelevant_le_map_sectionAlgebraCounit _ f' hL'
  have hE (U : X'.Opens) (_ : IsAffineOpen U) := CommMon.irrelevant_le_map_of_isIso
    ((GradedQuasicoherentAlgebra.pullback f').map (sectionAlgebraBaseChangeIso H L).hom).hom U
  have hκ' (U : X'.Opens) (_ : IsAffineOpen U) := CommMon.irrelevant_le_map_of_isIso
    ((pullbackCompIsoOfCommSq H.toCommSq).hom.app ((sectionAlgebra f).obj L)).hom U
  have hσ (U : X'.Opens) (_ : IsAffineOpen U) := CommMon.irrelevant_le_map_of_isIso
    (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom.hom U
  have hσ' (U : X'.Opens) (_ : IsAffineOpen U) := CommMon.irrelevant_le_map_of_isIso
    (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).inv.hom U
  -- the counits and the flat base change of section algebras
  have hgc := (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).eq_comp_inv.mpr
    (((pullbackCompIsoOfCommSq H.toCommSq).app _).eq_inv_comp.mp
      (pullback_map_sectionAlgebraBaseChangeIso_hom_comp_sectionAlgebraCounit H L)).symm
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
    exact CommMon.irrelevant_le_map_comp _ _
      (CommMon.irrelevant_le_map_comp _ _ hκ' (CommMon.irrelevant_le_map_comp _ _ hE hc')) hσ'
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

/-- The morphism `X' ⟶ Proj_{S'}(⨁ₙ f'_* Symⁿ (g'^* L))`, followed by the identification with the
relative `Proj` of the pulled-back section algebra and by the projection of the base change of
relative `Proj`, is `g'` followed by the morphism `X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`. -/
private theorem toRelativeProjSectionAlgebra_comp_relativeProjMap_sectionAlgebraBaseChangeIso :
    toRelativeProjSectionAlgebra ((pullback g').obj L) f' hL' ≫
        CommMon.relativeProjMap (sectionAlgebraBaseChangeIso H L).hom.hom
          (fun U _ ↦
            CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U) ≫
        relativeProjPullbackHom ((sectionAlgebra f).obj L) g =
      g' ≫ toRelativeProjSectionAlgebra L f hL := by
  rw [toRelativeProjSectionAlgebra_def, toRelativeProjSectionAlgebra_def,
    reassoc_of% projectiveBundle.comp_rankOne_inv, Category.assoc]
  -- Both sides are composites out of `projectiveBundle X' (g'^* L).obj`, which is
  -- `Proj_{X'}(Sym (g'^* L))` only by definition, so `rw` cannot apply the helper after
  -- `(rankOne (g'^* L)).inv` or reassociate the right side, and both steps are terms.
  exact (congrArg ((projectiveBundle.rankOne ((pullback g').obj L)).inv ≫ ·)
    (relativeProjMap_sectionAlgebraCounit_comp_baseChange H L hL hL')).trans
      (Category.assoc _ _ _).symm

variable {M : InvertibleSheaf X'} (e : (pullback g').obj L ≅ M)
  (hM : (LineBundleClass.mk M).IsRelativelyGloballyGenerated f')

/-- **The base change morphism of relative `Proj`s of section algebras.** For a cartesian square
`g' ≫ f = f' ≫ g` with `g` flat and an isomorphism `e : g'^* L ≅ M` of invertible sheaves on `X'`,
the morphism `Proj_{S'}(⨁ₙ f'_* Symⁿ M) ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`: the identification with the
relative `Proj` of the pulled-back section algebra (`InvertibleSheaf.sectionAlgebraBaseChangeIso`,
followed by the section algebra of `e`), followed by the projection of the base change of
relative `Proj`. The plain flat base change is the case `e = Iso.refl _`. -/
def relativeProjSectionAlgebraPullbackHom :
    ((sectionAlgebra f').obj M).obj.relativeProj ⟶ ((sectionAlgebra f).obj L).obj.relativeProj :=
  (CommMon.relativeProjMapIso (A := ((sectionAlgebra f').obj M).obj)
      (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((sectionAlgebra f).obj L)).obj)
      ((ObjectProperty.ι _).mapIso
        (sectionAlgebraBaseChangeIso H L ≪≫ (sectionAlgebra f').mapIso e))).hom ≫
    relativeProjPullbackHom ((sectionAlgebra f).obj L) g

/-- The defining equation of `relativeProjSectionAlgebraPullbackHom`: the morphism of relative
`Proj`s induced by the section algebra of `e`, followed by that induced by flat base change of
section algebras and by the projection of the base change of relative `Proj`. -/
theorem relativeProjSectionAlgebraPullbackHom_def :
    relativeProjSectionAlgebraPullbackHom H L e =
      CommMon.relativeProjMap ((sectionAlgebra f').map e.hom).hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso ((sectionAlgebra f').mapIso e).hom.hom U) ≫
        CommMon.relativeProjMap (sectionAlgebraBaseChangeIso H L).hom.hom
          (fun U _ ↦
            CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U) ≫
        relativeProjPullbackHom ((sectionAlgebra f).obj L) g := by
  have hb (U : S'.Opens) (_ : IsAffineOpen U) :=
    CommMon.irrelevant_le_map_of_isIso (sectionAlgebraBaseChangeIso H L).hom.hom U
  have he (U : S'.Opens) (_ : IsAffineOpen U) :=
    CommMon.irrelevant_le_map_of_isIso ((sectionAlgebra f').mapIso e).hom.hom U
  rw [relativeProjSectionAlgebraPullbackHom, CommMon.relativeProjMapIso_hom]
  exact (congrArg (· ≫ _) ((CommMon.relativeProjMap_congr
    (ObjectProperty.FullSubcategory.comp_hom _ _ _) _
      (CommMon.irrelevant_le_map_comp _ _ hb he)).trans
        (CommMon.relativeProjMap_comp _ _ hb he _))).trans (Category.assoc _ _ _)

/-- **The relative `Proj` of the section algebra commutes with flat base change.** The square
formed by `relativeProjSectionAlgebraPullbackHom`, the structure morphisms and `g` is cartesian. -/
theorem isPullback_relativeProjSectionAlgebraPullbackHom :
    IsPullback ((sectionAlgebra f').obj M).obj.relativeProjToBase
      (relativeProjSectionAlgebraPullbackHom H L e) g
      ((sectionAlgebra f).obj L).obj.relativeProjToBase :=
  isPullback_relativeProjMapIso_hom_comp_relativeProjPullbackHom g _ _

/-- The base change morphism of relative `Proj`s of section algebras lies over `g`. -/
@[reassoc (attr := simp)]
theorem relativeProjSectionAlgebraPullbackHom_relativeProjToBase :
    relativeProjSectionAlgebraPullbackHom H L e ≫
        ((sectionAlgebra f).obj L).obj.relativeProjToBase =
      ((sectionAlgebra f').obj M).obj.relativeProjToBase ≫ g :=
  (isPullback_relativeProjSectionAlgebraPullbackHom H L e).w.symm

/-- **The morphism to the relative `Proj` of the section algebra commutes with flat base change.**
For a cartesian square `g' ≫ f = f' ≫ g` with `g` flat and `f`, `f'` quasi-compact and
quasi-separated, a relatively globally generated invertible sheaf `L` on `X` and an isomorphism
`e : g'^* L ≅ M` with `M` relatively globally generated for `f'`, the morphism
`X' ⟶ Proj_{S'}(⨁ₙ f'_* Symⁿ M)` followed by the base change morphism to
`Proj_S(⨁ₙ f_* Symⁿ L)` is `g'` followed by the morphism `X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`. -/
@[reassoc]
theorem toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom :
    toRelativeProjSectionAlgebra M f' hM ≫ relativeProjSectionAlgebraPullbackHom H L e =
      g' ≫ toRelativeProjSectionAlgebra L f hL := by
  have hL' : (LineBundleClass.mk ((pullback g').obj L)).IsRelativelyGloballyGenerated f' :=
    LineBundleClass.pullback_mk g' L ▸ hL.pullback_of_commSq H.toCommSq
  rw [relativeProjSectionAlgebraPullbackHom_def,
    toRelativeProjSectionAlgebra_comp_relativeProjMap_sectionAlgebra_map_assoc _ _ e hL' hM]
  exact toRelativeProjSectionAlgebra_comp_relativeProjMap_sectionAlgebraBaseChangeIso H L hL hL'

/-- **The morphism to the relative `Proj` of the section algebra is a base change.** For a
cartesian square `g' ≫ f = f' ≫ g` with `g` flat and an isomorphism `e : g'^* L ≅ M`, the square
formed by the morphisms `X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)` and `X' ⟶ Proj_{S'}(⨁ₙ f'_* Symⁿ M)`, by `g'`
and by the base change morphism `relativeProjSectionAlgebraPullbackHom` is cartesian: `X'` is the
fibre product of `X` and `Proj_{S'}(⨁ₙ f'_* Symⁿ M)` over `Proj_S(⨁ₙ f_* Symⁿ L)`. -/
theorem isPullback_toRelativeProjSectionAlgebra :
    IsPullback g' (toRelativeProjSectionAlgebra M f' hM) (toRelativeProjSectionAlgebra L f hL)
      (relativeProjSectionAlgebraPullbackHom H L e) := by
  refine IsPullback.of_bot ?_
    (toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom H L hL e hM).symm
    (isPullback_relativeProjSectionAlgebraPullbackHom H L e).flip
  rw [toRelativeProjSectionAlgebra_relativeProjToBase,
    toRelativeProjSectionAlgebra_relativeProjToBase]
  exact H

/-- The image of `X'` in `Proj_{S'}(⨁ₙ f'_* Symⁿ M)` is the preimage under the base change
morphism `relativeProjSectionAlgebraPullbackHom` of the image of `X` in `Proj_S(⨁ₙ f_* Symⁿ L)`. -/
theorem preimage_range_toRelativeProjSectionAlgebra :
    relativeProjSectionAlgebraPullbackHom H L e ⁻¹'
        Set.range (toRelativeProjSectionAlgebra L f hL) =
      Set.range (toRelativeProjSectionAlgebra M f' hM) :=
  (Scheme.Pullback.range_snd_of_isPullback
    (isPullback_toRelativeProjSectionAlgebra H L hL e hM)).symm

/-- **The image of `X` in the relative `Proj` of its section algebra.** If `g'` is surjective, the
image of `X` in `Proj_S(⨁ₙ f_* Symⁿ L)` is the image under the base change morphism
`relativeProjSectionAlgebraPullbackHom` of the image of `X'` in `Proj_{S'}(⨁ₙ f'_* Symⁿ M)`. -/
theorem range_toRelativeProjSectionAlgebra [Surjective g'] :
    Set.range (toRelativeProjSectionAlgebra L f hL) =
      relativeProjSectionAlgebraPullbackHom H L e ''
        Set.range (toRelativeProjSectionAlgebra M f' hM) := by
  have h := congrArg (fun φ : X' ⟶ _ ↦ ⇑φ.base)
    (toRelativeProjSectionAlgebra_comp_relativeProjSectionAlgebraPullbackHom H L hL e hM)
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp] at h
  rw [← Set.range_comp, h, (Surjective.surj (f := g')).range_comp]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
