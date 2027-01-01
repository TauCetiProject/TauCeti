/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.SectionAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.Map
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Map
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Away
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Evaluation
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Factorization
import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.BasicOpen
import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Functoriality
import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.TwistingSheaf.Iso
import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback

/-!
# The morphism to the relative `Proj` of the section algebra

Let `f : X ⟶ S` be quasi-compact and quasi-separated and let `L` be an invertible sheaf on `X`
which is relatively globally generated, so that evaluation `f^* f_* L ⟶ L` is an epimorphism.
This file constructs the canonical morphism

`X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`

over `S` to the relative `Proj` of the section algebra of `L`
(`InvertibleSheaf.toRelativeProjSectionAlgebra`), and shows that it pulls each twisting sheaf
`𝒪(n)` back to `L^{⊗ n}` (`InvertibleSheaf.toRelativeProjSectionAlgebraTwistIso`).

The morphism is the composite of three morphisms.
1. The inverse of the projection `Proj_X(Sym L) ⟶ X`, an isomorphism because `L` is invertible
   (`ProjectiveBundles.projectiveBundle.rankOne`).
2. The morphism `Proj_X(Sym L) ⟶ Proj_X(f^* ⨁ₙ f_* Symⁿ L)` induced by the counit
   `f^* f_* Sym L ⟶ Sym L` of the graded pullback–pushforward adjunction
   (`InvertibleSheaf.sectionAlgebraCounit`). In degree one this counit is evaluation
   `f^* f_* L ⟶ L` (`InvertibleSheaf.sectionAlgebraCounit_hom_hom_hom_one`), an epimorphism
   (`InvertibleSheaf.epi_sectionAlgebraCounit_one`), and `Sym L` is generated in
   degree one, so it induces a morphism of relative `Proj`s.
3. The projection `Proj_X(f^* A) ⟶ Proj_S(A)` of the base change of relative `Proj`
   (`GradedQuasicoherentAlgebra.relativeProjPullbackHom`).

Each of the three morphisms pulls the twisting sheaves back to the twisting sheaves, and on
`Proj_X(Sym L) ≅ X` the twisting sheaf `𝒪(n)` is `L^{⊗ n}`.

This is the morphism along which SGA 1, Exposé VIII, §7 recovers a scheme with a relatively ample
invertible sheaf from its graded section algebra, the route of effective descent for polarised
schemes. Over a quasi-compact base, a relatively ample invertible sheaf `L` has relatively globally
generated powers `L^{⊗ n}` for all sufficiently large `n`
(`LineBundleClass.IsRelativelyAmple.eventually_isRelativelyGloballyGenerated_mul_pow`), to which
the construction applies.

The morphism is computed on standard opens: for a section `t` of `L^{⊗ n}` over `f⁻¹ U`, read as
a section `s` of the section algebra, it pulls the standard open `D₊(s)` of the relative `Proj`
back to the nonvanishing locus `X_t` of `t`
(`InvertibleSheaf.toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen`). Along the three
factors, `D₊(s)` pulls back to the standard open of the pullback of `s` to `Proj_X(f^* A)`, then to
the standard open of its image under the counit in `Proj_X(Sym L)`, which is the preimage of `X_t`
under `Proj_X(Sym L) ≅ X`.

When `L` is moreover relatively ample, the morphism is an open immersion
(`InvertibleSheaf.isOpenImmersion_toRelativeProjSectionAlgebra`). Over an affine open `U` of `S`,
for a section `t` of `L^{⊗ n}` with `n > 0`, the functions on `D₊(s)` are the fractions `c / sᵏ`,
which the morphism sends to the fractions `c / tᵏ` on `X_t`
(`InvertibleSheaf.toRelativeProjSectionAlgebra_appLE_smul`); these are all the functions on `X_t`,
without repetition (Hartshorne II.5.14), so the morphism is an isomorphism `X_t ≅ D₊(s)` when
`X_t` is affine (`InvertibleSheaf.isIso_resLE_toRelativeProjSectionAlgebra`).
Relative ampleness provides enough such affine `X_t` to cover `X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraCounit`: the counit
  `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L`, with its components `sectionAlgebraCounit_hom_hom_hom`, and in
  degree one evaluation `f^* f_* L ⟶ L` (`sectionAlgebraCounit_hom_hom_hom_one`).
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.epi_sectionAlgebraCounit_one`: in degree one it is an
  epimorphism when `L` is relatively globally generated.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toRelativeProjSectionAlgebra`: the morphism
  `X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toRelativeProjSectionAlgebra_relativeProjToBase`: it
  lies over `S`.
* `InvertibleSheaf.toRelativeProjSectionAlgebra_comp_relativeProjMap_sectionAlgebra_map`: it is
  natural in `L` along isomorphisms, by the naturality of the counit
  (`InvertibleSheaf.pullback_map_sectionAlgebra_map_comp_sectionAlgebraCounit`).
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toRelativeProjSectionAlgebraTwistIso`: it pulls
  `𝒪(n)` back to `L^{⊗ n}`, for every `n ∈ ℤ`, with its forward map as an explicit composite
  (`toRelativeProjSectionAlgebraTwistIso_hom`).
* `InvertibleSheaf.toRelativeProjSectionAlgebraTwistIso_one_hom_app_pullbackSections`:
  in degree one it sends the pullback of the section `s / 1` of `𝒪(1)` attached to a section `s`
  of `f_* L` back to `s`, so the morphism pulls the tautological map `p^* A₁ ⟶ 𝒪(1)` back to
  evaluation `f^* f_* L ⟶ L`.
* `InvertibleSheaf.toRelativeProjSectionAlgebraTwistIso_natCast_hom_app_pullbackSections`: in
  every degree `n ∈ ℕ` it sends the pullback of the section `s / 1` of `𝒪(n)` attached to the image
  `s` in `f_* Symⁿ L` of a section `t` of `f_* L^{⊗ n}` back to `t`.
* `InvertibleSheaf.toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen`: it pulls the
  standard open `D₊(s)` back to the nonvanishing locus `X_t`.
* `InvertibleSheaf.bijective_appLE_toRelativeProjSectionAlgebra`: for `n > 0` it induces a bijection
  from the functions on `D₊(s)` to the functions on `X_t`, and an isomorphism `X_t ≅ D₊(s)` when
  `X_t` is affine (`InvertibleSheaf.isIso_resLE_toRelativeProjSectionAlgebra`).
* `InvertibleSheaf.isOpenImmersion_toRelativeProjSectionAlgebra`: for a relatively ample `L` the
  morphism is an open immersion.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §3.7 and §4.6.
* R. Hartshorne, *Algebraic Geometry*, Lemma II.5.14.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* The Stacks Project, Chapter *Constructions*, Section *Invertible sheaves and morphisms into
  relative Proj*.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry ProjectiveBundles

universe u

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- The counit `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L` of the pullback–pushforward adjunction of graded
quasicoherent algebras at the graded symmetric algebra of `L`. -/
def sectionAlgebraCounit :
    (GradedQuasicoherentAlgebra.pullback f).obj ((sectionAlgebra f).obj L) ⟶
      (gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L) :=
  (GradedQuasicoherentAlgebra.pullbackPushforwardAdjunction f).counit.app _

/-- The counit `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L` is the counit of the pullback–pushforward
adjunction of graded quasicoherent algebras at `Sym L`. -/
theorem sectionAlgebraCounit_def :
    sectionAlgebraCounit L f =
      (GradedQuasicoherentAlgebra.pullbackPushforwardAdjunction f).counit.app
        ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)) :=
  (rfl)

/-- In degree `n`, the counit `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L` is the counit `f^* f_* Symⁿ L ⟶ Symⁿ L`
of the pullback–pushforward adjunction of modules, up to the identification of the degree-`n`
component of `f^* f_* Sym L`. -/
@[simp]
theorem sectionAlgebraCounit_hom_hom_hom (n : ℕ) :
    (sectionAlgebraCounit L f).hom.hom.hom n =
      eqToHom ((GradedQuasicoherentAlgebra.pullback_obj_obj_X f _ n).trans
          (congrArg _ (GradedQuasicoherentAlgebra.pushforward_obj_obj_X f _ n))) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app
          (((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)).obj.X n) :=
  GradedQuasicoherentAlgebra.pullbackPushforwardAdjunction_counit_app_hom_hom_hom f _ n

/-- In degree one, the counit `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L` is evaluation `f^* f_* L ⟶ L`, the
counit of the pullback–pushforward adjunction of modules at `L`, transported along
`Sym¹ L ≅ L` (`gradedSymmetricAlgebraXOneIso`). -/
theorem sectionAlgebraCounit_hom_hom_hom_one :
    (sectionAlgebraCounit L f).hom.hom.hom 1 =
      eqToHom ((GradedQuasicoherentAlgebra.pullback_obj_obj_X f _ 1).trans
          (congrArg _ (GradedQuasicoherentAlgebra.pushforward_obj_obj_X f _ 1))) ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pushforward f).map
          (gradedSymmetricAlgebraXOneIso ((toQuasicoherent X).obj L)).hom) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app L.obj ≫
        (gradedSymmetricAlgebraXOneIso ((toQuasicoherent X).obj L)).inv := by
  -- The counit of the module adjunction is natural, so its component at `Sym¹ L` is its
  -- component at `L` up to `Sym¹ L ≅ L`.
  rw [sectionAlgebraCounit_hom_hom_hom, Adjunction.counit_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **The counit `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L` is an epimorphism in degree one** when `L` is
relatively globally generated: under `Sym¹ L ≅ L` it is evaluation `f^* f_* L ⟶ L`
(`sectionAlgebraCounit_hom_hom_hom_one`). -/
theorem epi_sectionAlgebraCounit_one
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    Epi ((sectionAlgebraCounit L f).hom.hom.hom 1) := by
  let e := gradedSymmetricAlgebraXOneIso ((toQuasicoherent X).obj L)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have hc : Epi (adj.counit.app L.obj) := hL.epi_counit
  rw [sectionAlgebraCounit_hom_hom_hom_one]
  have : Epi (C := X.Modules) (adj.counit.app L.obj ≫ e.inv) := epi_comp (C := X.Modules) _ _
  have : Epi (C := X.Modules)
      ((Scheme.Modules.pullback f).map ((Scheme.Modules.pushforward f).map e.hom) ≫
        adj.counit.app L.obj ≫ e.inv) := epi_comp (C := X.Modules) _ _
  -- The transport between the degree-one components is typed in a different presentation of the
  -- category of modules, so instance search does not see it as an isomorphism.
  have key : ∀ {A B C : X.Modules} (h : A = B) (k : B ⟶ C), Epi k → Epi (eqToHom h ≫ k) := by
    rintro _ _ _ rfl k hk
    simpa using hk
  exact key _ _ this

/-- The counit `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L` of a relatively globally generated `L` satisfies the
irrelevant-ideal containment needed to induce a morphism of relative `Proj`s. -/
theorem irrelevant_le_map_sectionAlgebraCounit
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant
          (((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)).obj.gradedSectionsGrading
            U) ≤
        (HomogeneousIdeal.irrelevant (((GradedQuasicoherentAlgebra.pullback f).obj
          ((sectionAlgebra f).obj L)).obj.gradedSectionsGrading U)).map
            (CommMon.gradedSectionsGradedHom (sectionAlgebraCounit L f).hom U) :=
  have := epi_sectionAlgebraCounit_one L f hL
  CommMon.irrelevant_le_map_of_epi_one _ (isGeneratedInDegreeOne_gradedSymmetricAlgebra _)

/-- **The morphism to the relative `Proj` of the section algebra.** For a quasi-compact
quasi-separated `f : X ⟶ S` and a relatively globally generated invertible sheaf `L` on `X`, the
canonical morphism `X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)`. It is the inverse of the isomorphism
`Proj_X(Sym L) ⟶ X`, followed by the morphism of relative `Proj`s induced by the counit
`f^* f_* Sym L ⟶ Sym L` and by the base change projection `Proj_X(f^* A) ⟶ Proj_S(A)`. -/
def toRelativeProjSectionAlgebra (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    X ⟶ ((sectionAlgebra f).obj L).obj.relativeProj :=
  (projectiveBundle.rankOne L).inv ≫
    CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
      (irrelevant_le_map_sectionAlgebraCounit L f hL) ≫
    GradedQuasicoherentAlgebra.relativeProjPullbackHom ((sectionAlgebra f).obj L) f

/-- The defining equation of `toRelativeProjSectionAlgebra`. -/
theorem toRelativeProjSectionAlgebra_def
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    toRelativeProjSectionAlgebra L f hL =
      (projectiveBundle.rankOne L).inv ≫
        CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
          (irrelevant_le_map_sectionAlgebraCounit L f hL) ≫
        GradedQuasicoherentAlgebra.relativeProjPullbackHom ((sectionAlgebra f).obj L) f :=
  (rfl)

/-- The morphism to the relative `Proj` of the section algebra lies over `S`. -/
@[reassoc (attr := simp)]
theorem toRelativeProjSectionAlgebra_relativeProjToBase
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    toRelativeProjSectionAlgebra L f hL ≫ ((sectionAlgebra f).obj L).obj.relativeProjToBase =
      f := by
  have h₁ := GradedQuasicoherentAlgebra.relativeProjPullbackHom_relativeProjToBase
    ((sectionAlgebra f).obj L) f
  have h₂ := CommMon.relativeProjMap_relativeProjToBase (sectionAlgebraCounit L f).hom
    (irrelevant_le_map_sectionAlgebraCounit L f hL)
  rw [toRelativeProjSectionAlgebra_def]
  -- The target `projectiveBundle X L.obj` of `(rankOne L).inv` is the relative `Proj` of the
  -- symmetric algebra of `L.obj` read as a quasi-coherent sheaf, which is the source of the
  -- `relativeProjMap` factor only after unfolding `toQuasicoherent`. So `rw` cannot match the
  -- composites and `erw` is used for the associativity steps.
  erw [Category.assoc, Category.assoc, h₁, reassoc_of% h₂]
  exact projectiveBundle.rankOne_inv_projection_assoc L f

/-- **The counit `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L` is natural in `L`.** For a morphism `e : L ⟶ M` of
invertible sheaves, the pullback along `f` of the morphism of section algebras induced by `e`,
followed by the counit of `M`, is the counit of `L` followed by `Sym e`. -/
@[reassoc]
theorem pullback_map_sectionAlgebra_map_comp_sectionAlgebraCounit {M : InvertibleSheaf X}
    (e : L ⟶ M) :
    (GradedQuasicoherentAlgebra.pullback f).map ((sectionAlgebra f).map e) ≫
        sectionAlgebraCounit M f =
      sectionAlgebraCounit L f ≫ (gradedSymmetricAlgebra X).map ((toQuasicoherent X).map e) := by
  rw [sectionAlgebraCounit_def, sectionAlgebraCounit_def, sectionAlgebra_map]
  exact (GradedQuasicoherentAlgebra.pullbackPushforwardAdjunction f).counit_naturality _

/-- **The morphism to the relative `Proj` of the section algebra is natural in `L`.** An
isomorphism `e : L ≅ M` of relatively globally generated invertible sheaves induces the
isomorphism `Proj_S(⨁ₙ f_* Symⁿ M) ⟶ Proj_S(⨁ₙ f_* Symⁿ L)` of relative `Proj`s, which carries
the morphism `X ⟶ Proj_S(⨁ₙ f_* Symⁿ M)` of `M` to that of `L`. -/
@[reassoc]
theorem toRelativeProjSectionAlgebra_comp_relativeProjMap_sectionAlgebra_map
    {M : InvertibleSheaf X} (e : L ≅ M)
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)
    (hM : (LineBundleClass.mk M).IsRelativelyGloballyGenerated f) :
    toRelativeProjSectionAlgebra M f hM ≫
        CommMon.relativeProjMap ((sectionAlgebra f).map e.hom).hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso ((sectionAlgebra f).mapIso e).hom.hom U) =
      toRelativeProjSectionAlgebra L f hL := by
  have hA (U : S.Opens) (_ : IsAffineOpen U) :=
    CommMon.irrelevant_le_map_of_isIso ((sectionAlgebra f).mapIso e).hom.hom U
  have hfA (U : X.Opens) (_ : IsAffineOpen U) := CommMon.irrelevant_le_map_of_isIso
    ((GradedQuasicoherentAlgebra.pullback f).mapIso ((sectionAlgebra f).mapIso e)).hom.hom U
  have hσ (U : X.Opens) (_ : IsAffineOpen U) := CommMon.irrelevant_le_map_of_isIso
    ((gradedSymmetricAlgebra X).mapIso ((toQuasicoherent X).mapIso e)).hom.hom U
  have hcL := irrelevant_le_map_sectionAlgebraCounit L f hL
  have hcM := irrelevant_le_map_sectionAlgebraCounit M f hM
  -- the last two factors: the base change projection is natural in the graded algebra, and the
  -- counit is natural in `L`
  have key : (CommMon.relativeProjMap (sectionAlgebraCounit M f).hom hcM ≫
        GradedQuasicoherentAlgebra.relativeProjPullbackHom ((sectionAlgebra f).obj M) f) ≫
        CommMon.relativeProjMap ((sectionAlgebra f).mapIso e).hom.hom hA =
      CommMon.relativeProjMap
          ((gradedSymmetricAlgebra X).mapIso ((toQuasicoherent X).mapIso e)).hom.hom hσ ≫
        CommMon.relativeProjMap (sectionAlgebraCounit L f).hom hcL ≫
        GradedQuasicoherentAlgebra.relativeProjPullbackHom ((sectionAlgebra f).obj L) f := by
    rw [Category.assoc,
      ← GradedQuasicoherentAlgebra.relativeProjMap_pullback_map_comp_relativeProjPullbackHom f
        ((sectionAlgebra f).mapIso e).hom hA hfA, ← Category.assoc,
      ← CommMon.relativeProjMap_comp
        ((GradedQuasicoherentAlgebra.pullback f).map ((sectionAlgebra f).mapIso e).hom).hom _ hfA
        hcM (CommMon.irrelevant_le_map_comp _ _ hfA hcM),
      ← Category.assoc,
      ← CommMon.relativeProjMap_comp _ _ hcL hσ (CommMon.irrelevant_le_map_comp _ _ hcL hσ)]
    congr 1
    refine CommMon.relativeProjMap_congr ?_ _ _
    exact congrArg (·.hom) (pullback_map_sectionAlgebra_map_comp_sectionAlgebraCounit L f e.hom)
  -- the first factor of the right side is the morphism of projective bundles induced by `e`
  rw [show CommMon.relativeProjMap _ hσ =
    projectiveBundle.mapOfEpi ((toQuasicoherent X).map e.hom).hom from
      ((projectiveBundle.mapOfEpi_def _).trans
        (CommMon.relativeProjMap_congr (by simp [Functor.mapIso_hom]) _ _)).symm] at key
  rw [toRelativeProjSectionAlgebra_def, toRelativeProjSectionAlgebra_def]
  -- As in `toRelativeProjSectionAlgebra_relativeProjToBase`, the composites out of
  -- `projectiveBundle X M.obj` cannot be reassociated by `rw`, so the steps are terms.
  exact (Category.assoc _ _ _).trans ((congrArg ((projectiveBundle.rankOne M).inv ≫ ·) key).trans
    (projectiveBundle.rankOne_inv_comp_mapOfEpi_assoc e _))

/-- **The morphism to the relative `Proj` of the section algebra pulls `𝒪(n)` back to
`L^{⊗ n}`**, for every `n ∈ ℤ`. Along the three factors of `toRelativeProjSectionAlgebra`, the
twisting sheaf `𝒪(n)` of `Proj_S(A)` pulls back to the twisting sheaf of `Proj_X(f^* A)` (base
change of twisting sheaves), then to the twisting sheaf of `Proj_X(Sym L)` (the counit is an
epimorphism in degree one onto an algebra generated in degree one), which is the pullback of
`L^{⊗ n}` along the projection `Proj_X(Sym L) ≅ X`. It is assembled with
`Scheme.Modules.pullbackObjIsoOfEqComp` along `toRelativeProjSectionAlgebra_def`. -/
def toRelativeProjSectionAlgebraTwistIso
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (n : ℤ) :
    (Scheme.Modules.pullback (toRelativeProjSectionAlgebra L f hL)).obj
        (((sectionAlgebra f).obj L).obj.relativeProjTwistingSheaf n) ≅ (L.tensorZPow n).obj :=
  have := epi_sectionAlgebraCounit_one L f hL
  have hiso := CommMon.isIso_relativeProjTwistingSheafMap_of_epi_one (sectionAlgebraCounit L f).hom
    (irrelevant_le_map_sectionAlgebraCounit L f hL) n
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra _)
  Scheme.Modules.pullbackObjIsoOfEqComp (toRelativeProjSectionAlgebra_def L f hL)
    (((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
      (Scheme.Modules.pullback _).mapIso
        (asIso (GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom _ f n)) ≪≫
      -- Inside this chain the type of the factor is fixed by its neighbours, which are stated over
      -- `projectiveBundle X L.obj` rather than the relative `Proj` of `Sym` of
      -- `(toQuasicoherent X).obj L` (as at the `erw` above). Instance search does not unfold to
      -- identify the two, although it finds `hiso` for the factor elaborated on its own, so the
      -- instance is passed explicitly.
      @asIso _ _ _ _ (CommMon.relativeProjTwistingSheafMap (sectionAlgebraCounit L f).hom
        (irrelevant_le_map_sectionAlgebraCounit L f hL) n) hiso ≪≫
      (ObjectProperty.ι _).mapIso
        (projectiveBundle.pullbackTensorZPowIsoTwistingSheaf L n).symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _))
    ((Scheme.Modules.pullbackCompIsoId (projectiveBundle.rankOne_inv_projection L)).app _)

/-- The forward map of `toRelativeProjSectionAlgebraTwistIso`, as an explicit composite. After
`toRelativeProjSectionAlgebra_def` splits the morphism into its three factors, it consists of the
pullbacks of the base change comparison of twisting sheaves
(`GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom`), of the comparison of twisting
sheaves induced by the counit (`CommMon.relativeProjTwistingSheafMap`) and of the inverse of
`π^* (L^{⊗ n}) ≅ 𝒪(n)` (`projectiveBundle.pullbackTensorZPowIsoTwistingSheaf`), followed by the
identification of the pullback along `(rankOne L).inv ≫ π = 𝟙 X` with the identity
(`Scheme.Modules.pullbackCompIsoId`). It is `Scheme.Modules.pullbackObjIsoOfEqComp_hom` for the
factorization `toRelativeProjSectionAlgebra_def`. -/
theorem toRelativeProjSectionAlgebraTwistIso_hom
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (n : ℤ) :
    (toRelativeProjSectionAlgebraTwistIso L f hL n).hom =
      (Scheme.Modules.pullbackCongr (toRelativeProjSectionAlgebra_def L f hL)).hom.app
          (((sectionAlgebra f).obj L).obj.relativeProjTwistingSheaf n) ≫
        (Scheme.Modules.pullbackComp (projectiveBundle.rankOne L).inv
            (CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
                (irrelevant_le_map_sectionAlgebraCounit L f hL) ≫
              GradedQuasicoherentAlgebra.relativeProjPullbackHom ((sectionAlgebra f).obj L)
                f)).inv.app (((sectionAlgebra f).obj L).obj.relativeProjTwistingSheaf n) ≫
        (Scheme.Modules.pullback (projectiveBundle.rankOne L).inv).map
          (((Scheme.Modules.pullbackComp
              (CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
                (irrelevant_le_map_sectionAlgebraCounit L f hL))
              (GradedQuasicoherentAlgebra.relativeProjPullbackHom ((sectionAlgebra f).obj L) f)).app
              (((sectionAlgebra f).obj L).obj.relativeProjTwistingSheaf n)).inv ≫
            (Scheme.Modules.pullback (CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
                (irrelevant_le_map_sectionAlgebraCounit L f hL))).map
              (GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom
                ((sectionAlgebra f).obj L) f n) ≫
            CommMon.relativeProjTwistingSheafMap (sectionAlgebraCounit L f).hom
              (irrelevant_le_map_sectionAlgebraCounit L f hL) n ≫
            (ObjectProperty.ι _).map (projectiveBundle.pullbackTensorZPowIsoTwistingSheaf L n).inv ≫
            eqToHom (InvertibleSheaf.pullback_obj_obj _ _)) ≫
        (Scheme.Modules.pullbackCompIsoId (projectiveBundle.rankOne_inv_projection L)).hom.app _ :=
  Scheme.Modules.pullbackObjIsoOfEqComp_hom ..

/-- The composite `α ≪≫ β` of isomorphisms of modules sends a section `z` to `β` of its image
under `α`. -/
private theorem trans_hom_app_of_eq {Y : Scheme.{u}} {M N P : Y.Modules} (α : M ≅ N) (β : N ≅ P)
    (W : Y.Opens) {z : Γ(M, W)} {z' : Γ(N, W)} (hz : α.hom.app W z = z') :
    (α ≪≫ β).hom.app W z = β.hom.app W z' := by
  rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hz]

/-- The counit `g^* g_* N ⟶ N` sends the pullback of a section `z` of `g_* N` over `W`, restricted
to `V ≤ g⁻¹ W`, to the restriction of `z` to `V`. Here `g_* N` and `g^* g_* N` may be presented
through equal modules `P` and `Q`. -/
private theorem counit_app_pullbackSectionsLE_eqToHom {Y₁ Y₂ : Scheme.{u}} (g : Y₁ ⟶ Y₂)
    {N : Y₁.Modules} {P : Y₂.Modules} {Q : Y₁.Modules}
    (e : (Scheme.Modules.pushforward g).obj N = P) (e' : (Scheme.Modules.pullback g).obj P = Q)
    (e'' : Q = (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward g).obj N))
    (W : Y₂.Opens) (V : Y₁.Opens) (hV : V ≤ g ⁻¹ᵁ W) (z : Γ(N, g ⁻¹ᵁ W)) :
    (eqToHom e'' ≫ (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app N).app V
        ((eqToHom e').app V (g.pullbackSectionsLE P W V hV ((eqToHom e).app W z))) =
      N.presheaf.map (homOfLE hV).op z := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact Scheme.Modules.pullbackPushforwardAdjunction_counit_app_app_pullbackSectionsLE g N W V hV z

/-- The morphism to the relative `Proj` of the section algebra pulls the preimage of an open `U`
of `S` back to the preimage of `U` under `f`. -/
theorem toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (U : S.Opens) :
    toRelativeProjSectionAlgebra L f hL ⁻¹ᵁ
        (((sectionAlgebra f).obj L).obj.relativeProjToBase ⁻¹ᵁ U) = f ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, toRelativeProjSectionAlgebra_relativeProjToBase]

/-- The counit `f^* (⨁ₙ f_* Symⁿ L) ⟶ Sym L` in degree `n` sends the pullback to `V ≤ f⁻¹ U` of the
section of `f_* Symⁿ L` attached to the image `g t` of a section `t` of `M` over `f⁻¹ U`, for a
morphism `g : M ⟶ Symⁿ L`, to the image under `g` of the restriction of `t` to `V`. -/
private theorem sectionAlgebraCounit_app_pullbackSectionsLE_map (n : ℕ) {M : X.Modules}
    (g : M ⟶ ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)).obj.X n)
    (U : S.Opens) (V : X.Opens) (hVf : V ≤ f ⁻¹ᵁ U) (t : Γ(M, f ⁻¹ᵁ U)) :
    ((sectionAlgebraCounit L f).hom.hom.hom n).app V
      ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f _ n).symm).app V
        (f.pullbackSectionsLE (((sectionAlgebra f).obj L).obj.X n) U V hVf
          ((eqToHom (GradedQuasicoherentAlgebra.pushforward_obj_obj_X f _ n).symm).app U
            (((Scheme.Modules.pushforward f).map g).app U t)))) =
      g.app V (M.presheaf.map (homOfLE hVf).op t) := by
  rw [sectionAlgebraCounit_hom_hom_hom]
  exact (counit_app_pullbackSectionsLE_eqToHom f
    (N := ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)).obj.X n)
    _ _ _ _ _ hVf _).trans
    (Scheme.Modules.Hom.naturality_apply g (homOfLE hVf) t).symm

/-- The last two factors of `toRelativeProjSectionAlgebra` are the projection
`π : Proj_X(Sym L) ⟶ X` followed by the morphism itself, since `π ≫ (rankOne L).inv = 𝟙`. -/
private theorem relativeProjMap_comp_relativeProjPullbackHom
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
          (irrelevant_le_map_sectionAlgebraCounit L f hL) ≫
        GradedQuasicoherentAlgebra.relativeProjPullbackHom ((sectionAlgebra f).obj L) f =
      projectiveBundle.projection X L.obj ≫ toRelativeProjSectionAlgebra L f hL := by
  rw [toRelativeProjSectionAlgebra_def, ← projectiveBundle.rankOne_hom]
  exact (Iso.hom_inv_id_assoc _ _).symm

open MonoidalCategory GradedQuasicoherentAlgebra in
/-- `toRelativeProjSectionAlgebraTwistIso_hom_app_pullbackSections_map` over an affine open `U` of
`S`. -/
private theorem toRelativeProjSectionAlgebraTwistIso_hom_app_pullbackSections_map_of_isAffineOpen
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (n : ℕ) {M : X.Modules}
    (g : M ⟶ ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)).obj.X n)
    (k : M ⟶ (L.tensorZPow n).obj)
    (hgk : ∀ (V : X.Opens) (s : Γ(M, V)),
      ((ObjectProperty.ι _).mapIso (projectiveBundle.pullbackTensorZPowIsoTwistingSheaf L n).symm ≪≫
          eqToIso (InvertibleSheaf.pullback_obj_obj (projectiveBundle.projection X L.obj)
            (L.tensorZPow n))).hom.app (projectiveBundle.projection X L.obj ⁻¹ᵁ V)
        ((CommMon.relativeProjToTwistingSheaf
          ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)).obj (j := n) rfl).app V
            (g.app V s)) =
      Scheme.Hom.pullbackSections (projectiveBundle.projection X L.obj) _ V (k.app V s))
    (U : S.AffineZariskiSite) (t : Γ(M, f ⁻¹ᵁ U.toOpens)) :
    (toRelativeProjSectionAlgebraTwistIso L f hL n).hom.app _
        ((toRelativeProjSectionAlgebra L f hL).pullbackSections _
          (((sectionAlgebra f).obj L).obj.relativeProjToBase ⁻¹ᵁ U.toOpens)
          ((((sectionAlgebra f).obj L).obj.relativeProjToTwistingSheaf (j := n) rfl).app
            U.toOpens ((eqToHom (pushforward_obj_obj_X f _ n).symm).app U.toOpens
              (((Scheme.Modules.pushforward f).map g).app U.toOpens t)))) =
      (L.tensorZPow n).obj.presheaf.map
        (eqToHom (toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage L f hL
          U.toOpens)).op
        (k.app _ t) := by
  -- Compare restrictions to affine opens `V`, following the section through the factors. The goal
  -- mixes `projectiveBundle X L.obj` with `Proj_X(Sym L)` and `X.Modules` with `SheafOfModules`,
  -- which agree only after unfolding, so `rw` misses the factors and `Eq.trans` chains the steps.
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun V hV hVW ↦ ?_
  have hVf : V ≤ f ⁻¹ᵁ U.toOpens :=
    hVW.trans (toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage L f hL _).le
  refine (Scheme.Modules.Hom.naturality_apply _ _ _).symm.trans ?_
  refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ hVW _).symm).trans ?_
  dsimp only [toRelativeProjSectionAlgebraTwistIso]
  have hπ : projectiveBundle.projection X L.obj ⁻¹ᵁ V ≤
      (CommMon.relativeProjMap (sectionAlgebraCounit L f).hom
          (irrelevant_le_map_sectionAlgebraCounit L f hL) ≫
        relativeProjPullbackHom ((sectionAlgebra f).obj L) f) ⁻¹ᵁ
          (((sectionAlgebra f).obj L).obj.relativeProjToBase ⁻¹ᵁ U.toOpens) := by
    rw [relativeProjMap_comp_relativeProjPullbackHom L f hL]
    exact (projectiveBundle.projection X L.obj).preimage_mono hVW
  have hr : V ≤
      (projectiveBundle.rankOne L).inv ⁻¹ᵁ projectiveBundle.projection X L.obj ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, projectiveBundle.rankOne_inv_projection]
    exact le_rfl
  -- split off the first factor `(rankOne L).inv` and the final identification `r^* π^* ≅ 𝟭`
  refine (Scheme.Modules.pullbackObjIsoOfEqComp_hom_app_pullbackSectionsLE _ _ _ _
    (projectiveBundle.projection X L.obj ⁻¹ᵁ V) hπ V hr _).trans ?_
  refine (congrArg (fun y ↦ ((Scheme.Modules.pullbackCompIsoId
    (projectiveBundle.rankOne_inv_projection L)).hom.app _).app V
      ((projectiveBundle.rankOne L).inv.pullbackSectionsLE _ _ V hr y)) ?_).trans
    ((Scheme.Modules.pullbackCompIsoId_hom_app_pullbackSectionsLE _ (L.tensorZPow n).obj V
      (k.app V (M.presheaf.map (homOfLE hVf).op t))).trans ?_)
  swap
  · rw [Scheme.Modules.Hom.naturality_apply]
    exact ConcreteCategory.congr_hom ((L.tensorZPow n).obj.presheaf.map_comp _ _) _
  -- base change of twisting sheaves: `h^* (s / 1)` is `f^* s / 1`
  refine ((Scheme.Modules.pullbackComp_inv_app_comp_map_comp_app_pullbackSectionsLE _ _ _ _ _
    (((GradedQuasicoherentAlgebra.pullback f).obj
      ((sectionAlgebra f).obj L)).obj.relativeProjToBase ⁻¹ᵁ V)
    (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage _ f hVf) _
    (CommMon.relativeProjMap_preimage_relativeProjToBase_preimage _ _ V).ge _).trans
      (congrArg _ (congrArg _
        (relativeProjPullbackTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf
          _ f n rfl (V := ⟨V, hV⟩) (U := U) hVf _)))).trans ?_
  -- the counit sends `f^* s / 1` to `counit (f^* s) / 1`, and `counit (f^* s)` is `g` of the
  -- restriction of `t`
  refine (trans_hom_app_of_eq _ _ _
    (CommMon.relativeProjTwistingSheafMap_app_pullbackSectionsLE_relativeProjToTwistingSheaf
      _ _ n rfl V _)).trans ?_
  rw [sectionAlgebraCounit_app_pullbackSectionsLE_map]
  exact hgk V _

open MonoidalCategory GradedQuasicoherentAlgebra in
/-- **The twist isomorphism on tautological sections**, for a morphism `g : M ⟶ Symⁿ L` and a
morphism `k : M ⟶ L^{⊗ n}` such that `π^* (L^{⊗ n}) ≅ 𝒪(n)` sends the pullback of `k s` to the
section `g s / 1`, on the projective bundle `π : Proj_X(Sym L) ⟶ X`: the isomorphism
`φ^* 𝒪(n) ≅ L^{⊗ n}` sends the pullback along `φ = toRelativeProjSectionAlgebra L f hL` of the
section `g t / 1` of `𝒪(n)` to `k t`. -/
private theorem toRelativeProjSectionAlgebraTwistIso_hom_app_pullbackSections_map
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (n : ℕ) {M : X.Modules}
    (g : M ⟶ ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)).obj.X n)
    (k : M ⟶ (L.tensorZPow n).obj)
    (hgk : ∀ (V : X.Opens) (s : Γ(M, V)),
      ((ObjectProperty.ι _).mapIso (projectiveBundle.pullbackTensorZPowIsoTwistingSheaf L n).symm ≪≫
          eqToIso (InvertibleSheaf.pullback_obj_obj (projectiveBundle.projection X L.obj)
            (L.tensorZPow n))).hom.app (projectiveBundle.projection X L.obj ⁻¹ᵁ V)
        ((CommMon.relativeProjToTwistingSheaf
          ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)).obj (j := n) rfl).app V
            (g.app V s)) =
      Scheme.Hom.pullbackSections (projectiveBundle.projection X L.obj) _ V (k.app V s))
    (U : S.Opens) (t : Γ(M, f ⁻¹ᵁ U)) :
    (toRelativeProjSectionAlgebraTwistIso L f hL n).hom.app _
        ((toRelativeProjSectionAlgebra L f hL).pullbackSections _
          (((sectionAlgebra f).obj L).obj.relativeProjToBase ⁻¹ᵁ U)
          ((((sectionAlgebra f).obj L).obj.relativeProjToTwistingSheaf (j := n) rfl).app
            U ((eqToHom (pushforward_obj_obj_X f _ n).symm).app U
              (((Scheme.Modules.pushforward f).map g).app U t)))) =
      (L.tensorZPow n).obj.presheaf.map
        (eqToHom (toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage L f hL U)).op
        (k.app _ t) := by
  -- both sides are sections over the preimage of `U`, so compare them over affine opens `U' ≤ U`
  refine Scheme.Modules.sections_ext_of_isAffineOpen (M := (Scheme.Modules.pushforward
    (toRelativeProjSectionAlgebra L f hL ≫ ((sectionAlgebra f).obj L).obj.relativeProjToBase)).obj
      (L.tensorZPow n).obj) (V := U) fun U' hU' hU'U ↦ ?_
  refine Eq.trans ?_
    ((toRelativeProjSectionAlgebraTwistIso_hom_app_pullbackSections_map_of_isAffineOpen
      L f hL n g k hgk ⟨U', hU'⟩ (M.presheaf.map (homOfLE (f.preimage_mono hU'U)).op t)).trans ?_)
  · -- restriction from `U` to `U'` commutes with the isomorphism, the pullback of sections, the
    -- graded map, the identification of the degree-`n` component and `f_* g`
    refine (Scheme.Modules.Hom.naturality_apply _ _ _).symm.trans ?_
    refine (congrArg _ (Scheme.Hom.pullbackSections_restrict _ _ _
      (homOfLE (((sectionAlgebra f).obj L).obj.relativeProjToBase.preimage_mono hU'U)) _)).trans ?_
    refine (congrArg _ (congrArg _ (Scheme.Modules.Hom.naturality_apply
      (((sectionAlgebra f).obj L).obj.relativeProjToTwistingSheaf (j := n) (n := n) rfl)
      (homOfLE hU'U) _).symm)).trans ?_
    refine (congrArg _ (congrArg _ (congrArg _ (Scheme.Modules.Hom.naturality_apply
      (eqToHom (pushforward_obj_obj_X f ((gradedSymmetricAlgebra X).obj
        ((toQuasicoherent X).obj L)) n).symm) (homOfLE hU'U) _).symm))).trans ?_
    exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (Scheme.Modules.Hom.naturality_apply
      ((Scheme.Modules.pushforward f).map g) (homOfLE hU'U) t).symm)))
  · rw [Scheme.Modules.Hom.naturality_apply, Scheme.Modules.pushforward_obj_presheaf_map]
    generalize k.app (f ⁻¹ᵁ U) t = x
    rw [← Functor.map_comp_apply]
    refine Eq.trans ?_ (Functor.map_comp_apply (L.tensorZPow n).obj.presheaf
      (eqToHom (toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage L f hL U)).op _ x)
    -- two restrictions between the same opens
    exact congrArg (fun h ↦ ((L.tensorZPow n).obj.presheaf.map h) x) (Subsingleton.elim _ _)

open MonoidalCategory GradedQuasicoherentAlgebra in
/-- **In degree one, the twist isomorphism sends tautological sections to sections of `L`.** Let
`φ = toRelativeProjSectionAlgebra L f hL`, let `U` be an open of `S` and let `t` be a section
of `L` over `f⁻¹ U`, read as a section `s` of the degree-one component `f_* Sym¹ L` of the section
algebra through `Sym¹ L ≅ L` (`gradedSymmetricAlgebraXOneIso`). The isomorphism
`φ^* 𝒪(1) ≅ L^{⊗ 1}` sends the pullback along `φ` of the section `s / 1` of `𝒪(1)`
(`CategoryTheory.CommMon.relativeProjToTwistingSheaf`) to `t`, under the right unitor
`L ≅ L ⊗ 𝒪_X` and the identification of `φ⁻¹ (p⁻¹ U)` with `f⁻¹ U`
(`toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage`). So `φ` pulls the
tautological map `p^* A₁ ⟶ 𝒪(1)` back to evaluation `f^* f_* L ⟶ L`. -/
theorem toRelativeProjSectionAlgebraTwistIso_one_hom_app_pullbackSections
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)
    (U : S.Opens) (t : Γ(L.obj, f ⁻¹ᵁ U)) :
    (toRelativeProjSectionAlgebraTwistIso L f hL 1).hom.app _
        ((toRelativeProjSectionAlgebra L f hL).pullbackSections _
          (((sectionAlgebra f).obj L).obj.relativeProjToBase ⁻¹ᵁ U)
          ((((sectionAlgebra f).obj L).obj.relativeProjToTwistingSheaf Nat.cast_one).app
            U ((eqToHom (pushforward_obj_obj_X f _ 1).symm).app U
              (((Scheme.Modules.pushforward f).map
                (gradedSymmetricAlgebraXOneIso ((toQuasicoherent X).obj L)).inv).app U t)))) =
      (L.tensorZPow 1).obj.presheaf.map
        (eqToHom (toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage L f hL U)).op
        ((ρ_ L).inv.hom.app _ t) :=
  toRelativeProjSectionAlgebraTwistIso_hom_app_pullbackSections_map L f hL 1
    (gradedSymmetricAlgebraXOneIso ((toQuasicoherent X).obj L)).inv (ρ_ L).inv.hom
    (projectiveBundle.pullbackTensorZPowIsoTwistingSheaf_one_inv_app_relativeProjToTwistingSheaf
      L) U t

open MonoidalCategory GradedQuasicoherentAlgebra in
/-- **The twist isomorphism sends tautological sections to sections of `L^{⊗ n}`.** Let
`φ = toRelativeProjSectionAlgebra L f hL`, let `n ∈ ℕ`, let `U` be an open of `S` and let `t` be a
section of `L^{⊗ n}` over `f⁻¹ U`, read as a section `s` of the degree-`n` component `f_* Symⁿ L`
of the section algebra through `f_* L^{⊗ n} ≅ f_* Symⁿ L`
(`pushforwardTensorPowIsoSectionAlgebraObjX`), the direct image of the multiplication
`L^{⊗ n} ⟶ Symⁿ L`. The isomorphism `φ^* 𝒪(n) ≅ L^{⊗ n}` sends the
pullback along `φ` of the section `s / 1` of `𝒪(n)`
(`CategoryTheory.CommMon.relativeProjToTwistingSheaf`) to `t`, under the identification of
`φ⁻¹ (p⁻¹ U)` with `f⁻¹ U` (`toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage`).
-/
theorem toRelativeProjSectionAlgebraTwistIso_natCast_hom_app_pullbackSections
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (n : ℕ)
    (U : S.Opens) (t : Γ(TauCeti.tensorPow L.obj n, f ⁻¹ᵁ U)) :
    (toRelativeProjSectionAlgebraTwistIso L f hL n).hom.app _
        ((toRelativeProjSectionAlgebra L f hL).pullbackSections _
          (((sectionAlgebra f).obj L).obj.relativeProjToBase ⁻¹ᵁ U)
          ((((sectionAlgebra f).obj L).obj.relativeProjToTwistingSheaf (j := n) rfl).app
            U ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U t))) =
      (L.tensorZPow n).obj.presheaf.map
        (eqToHom (toRelativeProjSectionAlgebra_preimage_relativeProjToBase_preimage L f hL U)).op
        ((L.objTensorPowIso n).hom.hom.app _ t) := by
  rw [pushforwardTensorPowIsoSectionAlgebraObjX_hom_eq_map_tensorPowToGradedSymmetricAlgebra]
  -- the composite applied to `t` is the application of its factors; `rw [Hom.comp_app]` cannot
  -- see this, as `Symⁿ L` as a quasicoherent sheaf and as a sheaf of modules agree only after
  -- unfolding
  exact toRelativeProjSectionAlgebraTwistIso_hom_app_pullbackSections_map L f hL n _
    (L.objTensorPowIso n).hom.hom
    (projectiveBundle.pullbackTensorZPowIsoTwistingSheaf_natCast_inv_app_relativeProjToTwistingSheaf
      L n) U t

open GradedQuasicoherentAlgebra in
/-- **The morphism to the relative `Proj` of the section algebra on standard opens.** Let
`φ = toRelativeProjSectionAlgebra L f hL`, let `U` be an open of `S` and let `t` be a section of
`L^{⊗ n}` over `f⁻¹ U`, read as a section `s` of the degree-`n` component `f_* Symⁿ L` of the
section algebra (`pushforwardTensorPowIsoSectionAlgebraObjX`). Then `φ` pulls the standard open
`D₊(s)` of `Proj_S(⨁ₙ f_* Symⁿ L)` back to the nonvanishing locus `X_t` of `t`. -/
theorem toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (n : ℕ) (U : S.Opens)
    (t : Γ(TauCeti.tensorPow L.obj n, f ⁻¹ᵁ U)) :
    toRelativeProjSectionAlgebra L f hL ⁻¹ᵁ ((sectionAlgebra f).obj L).obj.relativeProjBasicOpen
        (DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) n
          ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U t)) =
      (TauCeti.tensorPow L.obj n).nonvanishingLocus t := by
  -- The counit sends the pullback of `s` to the image of `t` in `Symⁿ L`.
  have hs : CommMon.gradedSectionsMap (sectionAlgebraCounit L f).hom (f ⁻¹ᵁ U)
      (pullbackGradedSections f ((sectionAlgebra f).obj L) le_rfl
        (DirectSum.of _ n ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U t))) =
      DirectSum.of _ n
        ((tensorPowToGradedSymmetricAlgebra ((toQuasicoherent X).obj L) n).app _ t) := by
    rw [pullbackGradedSections_of, CommMon.gradedSectionsMap_of,
      pushforwardTensorPowIsoSectionAlgebraObjX_hom_eq_map_tensorPowToGradedSymmetricAlgebra]
    congr 1
    refine (sectionAlgebraCounit_app_pullbackSectionsLE_map L f n _ U _ le_rfl t).trans ?_
    rw [Subsingleton.elim (homOfLE _) (𝟙 _), op_id, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply]
  -- Split `φ` into its three factors and pull `D₊(s)` back along each. The source
  -- `projectiveBundle X L.obj` of the middle factor is `Proj_X(Sym L)` only after unfolding, so
  -- the steps are chained with `Eq.trans` rather than rewritten.
  rw [toRelativeProjSectionAlgebra_def, Scheme.Hom.comp_preimage]
  refine (congrArg ((projectiveBundle.rankOne L).inv ⁻¹ᵁ ·) ((Scheme.Hom.comp_preimage _ _ _).trans
    ((congrArg (CommMon.relativeProjMap _ _ ⁻¹ᵁ ·)
      (relativeProjPullbackHom_preimage_relativeProjBasicOpen _ f _)).trans
    (((CommMon.relativeProjMap_preimage_relativeProjBasicOpen _ _ _).trans (congrArg _ hs)).trans
      -- on `P(L)`, the standard open of the image of `t` is the preimage of `X_t`
      (projectiveBundle.relativeProjBasicOpen_tensorPowToGradedSymmetricAlgebra_app
        L n _ t))))).trans ?_
  rw [← Scheme.Hom.comp_preimage, projectiveBundle.rankOne_inv_projection, Scheme.Hom.id_preimage]

/-! ### The morphism is an open immersion for a relatively ample sheaf -/

open GradedQuasicoherentAlgebra in
/-- **The morphism to the relative `Proj` on functions.** Let `φ = toRelativeProjSectionAlgebra L f
hL`, let `U` be an affine open of `S` and let `t` be a section of `L^{⊗ n}` over `f⁻¹ U`, read as a
section `s` of the section algebra, so that `φ` pulls `D₊(s)` back to `X_t`. Let `w` and `c` be
sections of `L^{⊗ kn}` over `f⁻¹ U` such that `w` is read as `sᵏ`. Then `φ` pulls the function
`c / sᵏ` on `D₊(s)` back to the function on `X_t` that carries `w` to `c`. -/
theorem toRelativeProjSectionAlgebra_appLE_smul
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (U : S.AffineZariskiSite) {n : ℕ}
    (t : Γ(TauCeti.tensorPow L.obj n, f ⁻¹ᵁ U.toOpens)) (k : ℕ)
    (w c : Γ(TauCeti.tensorPow L.obj (k • n), f ⁻¹ᵁ U.toOpens))
    (hw : GradedMonoid.GMonoid.gnpow (A := fun i ↦ Γ(((sectionAlgebra f).obj L).obj.X i,
        U.toOpens)) k ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t) =
      (pushforwardTensorPowIsoSectionAlgebraObjX f L (k • n)).hom.app U.toOpens w) :
    (toRelativeProjSectionAlgebra L f hL).appLE
        (((sectionAlgebra f).obj L).obj.relativeProjBasicOpen
          (DirectSum.of (fun i ↦ Γ(((sectionAlgebra f).obj L).obj.X i, U.toOpens)) n
            ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t)))
        ((TauCeti.tensorPow L.obj n).nonvanishingLocus t)
        (toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL n U.toOpens t).ge
        (((sectionAlgebra f).obj L).obj.relativeProjAwayToSection U
          (DirectSum.of (fun i ↦ Γ(((sectionAlgebra f).obj L).obj.X i, U.toOpens)) n
            ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t))
          (HomogeneousLocalization.Away.mk _
            (((sectionAlgebra f).obj L).obj.of_mem_gradedSectionsGrading n _) k
            (DirectSum.of (fun i ↦ Γ(((sectionAlgebra f).obj L).obj.X i, U.toOpens)) (k • n)
              ((pushforwardTensorPowIsoSectionAlgebraObjX f L (k • n)).hom.app U.toOpens c))
            (((sectionAlgebra f).obj L).obj.of_mem_gradedSectionsGrading (k • n) _))) •
        (TauCeti.tensorPow L.obj (k • n)).presheaf.map
          (homOfLE ((TauCeti.tensorPow L.obj n).nonvanishingLocus_le t)).op w =
      (TauCeti.tensorPow L.obj (k • n)).presheaf.map
          (homOfLE ((TauCeti.tensorPow L.obj n).nonvanishingLocus_le t)).op c := by
  set A := ((sectionAlgebra f).obj L).obj
  set φ := toRelativeProjSectionAlgebra L f hL
  set s := (pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t
  set b := DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) n s
  have hle := (toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL n U.toOpens t).ge
  -- On `D₊(s)`, the function `c / sᵏ` carries `sᵏ / 1` to `c / 1`; pull this back along `φ` and
  -- identify the pulled-back sections of `𝒪(kn)` with sections of `L^{⊗ kn}`.
  have hrel := A.relativeProjAwayToSection_mk_smul U s k
    ((pushforwardTensorPowIsoSectionAlgebraObjX f L (k • n)).hom.app U.toOpens c)
  rw [hw] at hrel
  have hT := congrArg ((toRelativeProjSectionAlgebraTwistIso L f hL (k • n : ℕ)).hom.app _)
    (φ.pullbackSections_smul_map_eq_map _ _ (homOfLE (A.relativeProjBasicOpen_le b)) hrel)
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.naturality_apply,
    Scheme.Modules.Hom.naturality_apply,
    toRelativeProjSectionAlgebraTwistIso_natCast_hom_app_pullbackSections,
    toRelativeProjSectionAlgebraTwistIso_natCast_hom_app_pullbackSections] at hT
  -- The twist isomorphism lands in `L.tensorZPow (kn)`; compare there and restrict to `X_t`.
  let e : TauCeti.tensorPow L.obj (k • n) ≅ (L.tensorZPow (k • n : ℕ)).obj :=
    (ObjectProperty.ι _).mapIso (L.objTensorPowIso (k • n))
  refine Function.LeftInverse.injective (g := e.inv.app _) (e.modules_hom_inv_id_app_apply _) ?_
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.naturality_apply,
    Scheme.Modules.Hom.naturality_apply]
  have h := congrArg ((L.tensorZPow (k • n : ℕ)).obj.presheaf.map (homOfLE hle).op) hT
  rw [Scheme.Modules.map_smul] at h
  -- Both sides restrict along composites of inclusions of opens, and any two inclusions between
  -- the same opens are equal.
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    simp only [← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp]
    rfl
  · simp only [← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp]
    rfl

open GradedQuasicoherentAlgebra in
/-- The morphism to the relative `Proj` is injective on the functions `c / sᵏ` on a standard open
`D₊(s)` over an affine open: if `c / tᵏ` vanishes on `X_t`, then `c sʳ = 0` for some `r`. -/
private theorem injective_relativeProjAwayToSection_comp_appLE
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (U : S.AffineZariskiSite) {n : ℕ}
    (t : Γ(TauCeti.tensorPow L.obj n, f ⁻¹ᵁ U.toOpens)) :
    Function.Injective (((sectionAlgebra f).obj L).obj.relativeProjAwayToSection U
        (DirectSum.of (fun i ↦ Γ(((sectionAlgebra f).obj L).obj.X i, U.toOpens)) n
          ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t)) ≫
      (toRelativeProjSectionAlgebra L f hL).appLE _
        ((TauCeti.tensorPow L.obj n).nonvanishingLocus t)
        (toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL n U.toOpens t).ge) := by
  set A := ((sectionAlgebra f).obj L).obj
  set s := (pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t
  set b := DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) n s
  have hb := A.of_mem_gradedSectionsGrading n s
  have hσ (m : ℕ) (x : Γ(A.X m, U.toOpens)) :
      ∃ y : Γ(TauCeti.tensorPow L.obj m, f ⁻¹ᵁ U.toOpens),
        (pushforwardTensorPowIsoSectionAlgebraObjX f L m).hom.app U.toOpens y = x :=
    ⟨_, (pushforwardTensorPowIsoSectionAlgebraObjX f L m).modules_inv_hom_id_app_apply _ x⟩
  have hU := f.isCompact_preimage U.property.isCompact
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  -- Write `x = c / sᵏ`. Its image `c / tᵏ` vanishes, so `c` vanishes on `X_t`, hence
  -- `c ⊗ t^{⊗ r} = 0` for some `r`, so `c sʳ = 0` and `x = 0`.
  obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ hb x
  obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp ha
  obtain ⟨c, rfl⟩ := hσ (k • n) a
  obtain ⟨w, hw⟩ := hσ (k • n)
    (GradedMonoid.GMonoid.gnpow (A := fun i ↦ Γ(A.X i, U.toOpens)) k s)
  have hrel := toRelativeProjSectionAlgebra_appLE_smul L f hL U t k w c hw.symm
  rw [ConcreteCategory.comp_apply] at hx
  rw [hx, zero_smul] at hrel
  obtain ⟨r, hr⟩ := Scheme.Modules.exists_tmulRight_tensorPowSection_eq_zero
    (TauCeti.tensorPow L.obj (k • n)) hU t c hrel.symm
  have he := of_pushforwardTensorPowIsoSectionAlgebraObjX_pow f L U.toOpens t r
  have hprod : DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) (k • n)
      ((pushforwardTensorPowIsoSectionAlgebraObjX f L (k • n)).hom.app U.toOpens c) *
        b ^ r = 0 := by
    rw [he]
    refine (of_mul_of_pushforwardTensorPowIsoSectionAlgebraObjX f L U.toOpens (i := k • n) c
      _).trans ?_
    have h0 : Scheme.Modules.mulTensorPowSections c ((TauCeti.tensorPowMulIso L.obj n r).hom.app _
        (Scheme.Modules.tensorPowSection t r)) = 0 := by
      rw [Scheme.Modules.mulTensorPowSections_def, ← Scheme.Modules.whiskerLeft_app_tmulRight,
        hr, map_zero, map_zero]
    rw [h0]
    -- `0` is the zero section of `L^{⊗ m}` over `f⁻¹ U`, that is of `f_* L^{⊗ m}` over `U`
    exact (congrArg (DirectSum.of _ _) (map_zero _)).trans (map_zero _)
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨b ^ r, r, rfl⟩, (mul_comm _ _).trans hprod⟩

open GradedQuasicoherentAlgebra in
/-- The morphism to the relative `Proj` is surjective on the functions on a standard open `D₊(s)`
over an affine open: every function on `X_t` is of the form `c / tᵏ`. -/
private theorem surjective_relativeProjAwayToSection_comp_appLE
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (U : S.AffineZariskiSite) {n : ℕ}
    (t : Γ(TauCeti.tensorPow L.obj n, f ⁻¹ᵁ U.toOpens)) :
    Function.Surjective (((sectionAlgebra f).obj L).obj.relativeProjAwayToSection U
        (DirectSum.of (fun i ↦ Γ(((sectionAlgebra f).obj L).obj.X i, U.toOpens)) n
          ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t)) ≫
      (toRelativeProjSectionAlgebra L f hL).appLE _
        ((TauCeti.tensorPow L.obj n).nonvanishingLocus t)
        (toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL n U.toOpens t).ge) := by
  set A := ((sectionAlgebra f).obj L).obj
  set s := (pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t
  set b := DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) n s
  have hb := A.of_mem_gradedSectionsGrading n s
  have hU := f.isCompact_preimage U.property.isCompact
  have hU' := f.isQuasiSeparated_preimage U.property.isQuasiSeparated
  intro g
  -- For `m > 0` large, `g • t^{⊗ m}` extends to a section `t'` of `(L^{⊗ n})^{⊗ m}` over `f⁻¹ U`;
  -- then `g` is the image of `t' / sᵐ`, as `t^{⊗ m}` vanishes nowhere on `X_t`.
  obtain ⟨m, ⟨t', ht'⟩, hm⟩ :=
    ((Scheme.Modules.eventually_exists_map_eq_smul_tensorPowSection hU hU' t g).and
      (Filter.eventually_gt_atTop 0)).exists
  -- the degree `n * m` of `t^{⊗ m}` is `m • n`, the degree of `sᵐ`
  obtain ⟨d, rfl, e, he⟩ : ∃ (d : ℕ) (_ : d = m • n)
      (e : TauCeti.tensorPow (TauCeti.tensorPow L.obj n) m ≅ TauCeti.tensorPow L.obj d),
      DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) n s ^ m =
        DirectSum.of (fun i ↦ Γ(A.X i, U.toOpens)) d
          ((pushforwardTensorPowIsoSectionAlgebraObjX f L d).hom.app U.toOpens
            (e.hom.app _ (Scheme.Modules.tensorPowSection t m))) :=
    ⟨n * m, by rw [smul_eq_mul, mul_comm], TauCeti.tensorPowMulIso L.obj n m,
      of_pushforwardTensorPowIsoSectionAlgebraObjX_pow f L U.toOpens t m⟩
  set w := e.hom.app _ (Scheme.Modules.tensorPowSection t m)
  have hw : GradedMonoid.GMonoid.gnpow (A := fun i ↦ Γ(A.X i, U.toOpens)) m s =
      (pushforwardTensorPowIsoSectionAlgebraObjX f L (m • n)).hom.app U.toOpens w :=
    DirectSum.of_injective (m • n)
      ((DirectSum.ofPow (A := fun i ↦ Γ(A.X i, U.toOpens)) s m).symm.trans he)
  refine ⟨HomogeneousLocalization.Away.mk _ hb m _
    (A.of_mem_gradedSectionsGrading (m • n)
      ((pushforwardTensorPowIsoSectionAlgebraObjX f L (m • n)).hom.app U.toOpens
        (e.hom.app _ t'))), ?_⟩
  have hrel := toRelativeProjSectionAlgebra_appLE_smul L f hL U t m w (e.hom.app _ t') hw
  have hc : (TauCeti.tensorPow L.obj (m • n)).presheaf.map
        (homOfLE ((TauCeti.tensorPow L.obj n).nonvanishingLocus_le t)).op (e.hom.app _ t') =
      g • (TauCeti.tensorPow L.obj (m • n)).presheaf.map
        (homOfLE ((TauCeti.tensorPow L.obj n).nonvanishingLocus_le t)).op w := by
    rw [← Scheme.Modules.Hom.naturality_apply, ht', Scheme.Modules.Hom.app_smul,
      ← Scheme.Modules.map_tensorPowSection, Scheme.Modules.Hom.naturality_apply]
  rw [hc] at hrel
  -- `w` vanishes nowhere on `X_t`: its nonvanishing locus is `φ⁻¹ D₊(sᵐ) = φ⁻¹ D₊(s) = X_t`.
  have hX : (TauCeti.tensorPow L.obj n).nonvanishingLocus t ≤
      (TauCeti.tensorPow L.obj (m • n)).nonvanishingLocus
        ((TauCeti.tensorPow L.obj (m • n)).presheaf.map
          (homOfLE ((TauCeti.tensorPow L.obj n).nonvanishingLocus_le t)).op w) := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      ← toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL (m • n), ← he,
      A.relativeProjBasicOpen_pow b hm,
      toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen, inf_idem]
  exact Scheme.Modules.injective_smul_of_le_nonvanishingLocus hX hrel

open GradedQuasicoherentAlgebra in
/-- **The morphism to the relative `Proj` is an isomorphism on functions over standard opens.**
Let `φ = toRelativeProjSectionAlgebra L f hL`, let `U` be an affine open of `S` and let `t` be a
section of `L^{⊗ n}` over `f⁻¹ U` with `n > 0`, read as a section `s` of the section algebra. Then
`φ` induces a bijection from the functions on `D₊(s)` to the functions on `X_t = φ⁻¹ D₊(s)`. -/
theorem bijective_appLE_toRelativeProjSectionAlgebra
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (U : S.AffineZariskiSite) {n : ℕ}
    (hn : 0 < n) (t : Γ(TauCeti.tensorPow L.obj n, f ⁻¹ᵁ U.toOpens)) :
    Function.Bijective ((toRelativeProjSectionAlgebra L f hL).appLE
        (((sectionAlgebra f).obj L).obj.relativeProjBasicOpen
          (DirectSum.of (fun i ↦ Γ(((sectionAlgebra f).obj L).obj.X i, U.toOpens)) n
            ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t)))
        ((TauCeti.tensorPow L.obj n).nonvanishingLocus t)
        (toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL n U.toOpens t).ge) := by
  -- The functions on `D₊(s)` are the fractions `c / sᵏ` (`bijective_relativeProjAwayToSection`),
  -- and `φ` sends `c / sᵏ` to the function `c / tᵏ` on `X_t`
  -- (`toRelativeProjSectionAlgebra_appLE_smul`). This is injective and surjective by the
  -- description of the functions on `X_t` as fractions `c / tᵏ` (Hartshorne II.5.14, in the form
  -- `Scheme.Modules.exists_tmulRight_tensorPowSection_eq_zero` and
  -- `Scheme.Modules.eventually_exists_map_eq_smul_tensorPowSection`).
  exact (Function.Bijective.of_comp_iff _
    (((sectionAlgebra f).obj L).obj.bijective_relativeProjAwayToSection U hn _)).mp
      ⟨injective_relativeProjAwayToSection_comp_appLE L f hL U t,
        surjective_relativeProjAwayToSection_comp_appLE L f hL U t⟩

open GradedQuasicoherentAlgebra in
/-- **The morphism to the relative `Proj` over an affine standard open.** Let
`φ = toRelativeProjSectionAlgebra L f hL`, let `U` be an affine open of `S` and let `t` be a
section of `L^{⊗ n}` over `f⁻¹ U` with `n > 0` whose nonvanishing locus `X_t` is affine, read as a
section `s` of the section algebra. Then `φ` restricts to an isomorphism `X_t ≅ D₊(s)`. -/
theorem isIso_resLE_toRelativeProjSectionAlgebra
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) (U : S.AffineZariskiSite) {n : ℕ}
    (hn : 0 < n) (t : Γ(TauCeti.tensorPow L.obj n, f ⁻¹ᵁ U.toOpens))
    (ht : IsAffineOpen ((TauCeti.tensorPow L.obj n).nonvanishingLocus t)) :
    IsIso ((toRelativeProjSectionAlgebra L f hL).resLE
        (((sectionAlgebra f).obj L).obj.relativeProjBasicOpen
          (DirectSum.of (fun i ↦ Γ(((sectionAlgebra f).obj L).obj.X i, U.toOpens)) n
            ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t)))
        ((TauCeti.tensorPow L.obj n).nonvanishingLocus t)
        (toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL n U.toOpens t).ge) := by
  -- a morphism of affine schemes that is an isomorphism on global functions
  have : IsAffine _ := ((sectionAlgebra f).obj L).obj.isAffineOpen_relativeProjBasicOpen U hn
    ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U.toOpens t)
  have : IsAffine _ := ht
  have : IsIso ((toRelativeProjSectionAlgebra L f hL).resLE _ _
      (toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL n U.toOpens
        t).ge).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
    have := (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_appLE_toRelativeProjSectionAlgebra L f hL U hn t)
    infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
    (arrowIsoSpecΓOfIsAffine _)).mpr (inferInstanceAs (IsIso (Spec.map (Scheme.Hom.appTop _))))

/-- For a relatively ample `L`, every point `x` of `X` has its image in an open `D` of the
relative `Proj` such that `φ` restricted to `φ⁻¹ D` is an open immersion: take for `D` a standard
open `D₊(s)` whose preimage is an affine nonvanishing locus `X_t` of a section of a positive power
of `L` over the preimage of an affine open. -/
private theorem exists_isOpenImmersion_ι_comp_toRelativeProjSectionAlgebra
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)
    (ha : (LineBundleClass.mk L).IsRelativelyAmple f) (x : X) :
    ∃ D : ((sectionAlgebra f).obj L).obj.relativeProj.Opens,
      toRelativeProjSectionAlgebra L f hL x ∈ D ∧
        IsOpenImmersion ((toRelativeProjSectionAlgebra L f hL ⁻¹ᵁ D).ι ≫
          toRelativeProjSectionAlgebra L f hL) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨d, hd, I, _, V, hV, hVW, hsec⟩ := exists_nonvanishingLocus_eq_of_dvd_of_isAmple_pullback_ι
    L (f ⁻¹ᵁ W) (ha.isAmple_pullback W hW)
  obtain ⟨i, hi⟩ : ∃ i, x ∈ V i := by
    have hx : x ∈ ⨆ i, V i := hVW.symm ▸ hxW
    simpa using hx
  obtain ⟨t, ht⟩ := hsec d dvd_rfl hd i
  have hpre := toRelativeProjSectionAlgebra_preimage_relativeProjBasicOpen L f hL d W t
  refine ⟨_, (Scheme.Hom.mem_preimage _).mp (hpre.ge (ht ▸ hi)), ?_⟩
  have := isIso_resLE_toRelativeProjSectionAlgebra L f hL ⟨W, hW⟩ hd t (ht ▸ hV i)
  rw [hpre, ← Scheme.Hom.resLE_comp_ι _ hpre.ge]
  infer_instance

/-- **A relatively ample invertible sheaf embeds its scheme into the relative `Proj` of its section
algebra.** For a quasi-compact quasi-separated `f : X ⟶ S` and an invertible sheaf `L` on `X` that
is relatively ample and relatively globally generated, the canonical morphism
`X ⟶ Proj_S(⨁ₙ f_* Symⁿ L)` is an open immersion. -/
theorem isOpenImmersion_toRelativeProjSectionAlgebra
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)
    (ha : (LineBundleClass.mk L).IsRelativelyAmple f) :
    IsOpenImmersion (toRelativeProjSectionAlgebra L f hL) :=
  -- Locally over an affine open `U` of `S`, `X` is covered by the affine nonvanishing loci `X_t`
  -- of sections `t` of positive powers `L^{⊗ n}` over `f⁻¹ U`, each the full preimage of a
  -- standard open `D₊(s)` with `X_t ≅ D₊(s)` (`isIso_resLE_toRelativeProjSectionAlgebra`).
  IsZariskiLocalAtTarget.of_forall_source_exists_preimage _
    (exists_isOpenImmersion_ι_comp_toRelativeProjSectionAlgebra L f hL ha)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
