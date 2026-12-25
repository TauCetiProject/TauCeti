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
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Evaluation
import TauCeti.AlgebraicGeometry.Modules.Pullback.Factorization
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
the construction applies. That the morphism is an open immersion when `L` is moreover relatively
ample is not proved here.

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
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toRelativeProjSectionAlgebraTwistIso`: it pulls
  `𝒪(n)` back to `L^{⊗ n}`, for every `n ∈ ℤ`, with its forward map as an explicit composite
  (`toRelativeProjSectionAlgebraTwistIso_hom`).

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §3.7 and §4.6.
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

end TauCeti.AlgebraicGeometry.InvertibleSheaf
