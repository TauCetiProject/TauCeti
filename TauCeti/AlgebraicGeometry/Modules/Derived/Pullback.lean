/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Derived.Tensor
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Modules.Pullback.KFlat
import Mathlib.CategoryTheory.Triangulated.Adjunction
import TauCeti.CategoryTheory.Functor.Derived.LeftDerived.Precomp
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# The derived pullback of complexes of module sheaves

For a morphism of schemes `f : X ⟶ Y`, pullback of module sheaves `f^*` is only right exact, so it
does not descend to derived categories termwise. Its left derived functor on the unbounded
derived categories, `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)`, is `AlgebraicGeometry.Scheme.Hom.derivedPullback`.
It is the left derived functor of `f^*` on homotopy categories with respect to quasi-isomorphisms,
with comparison `AlgebraicGeometry.Scheme.Hom.derivedPullbackCounit`, and it is computed by K-flat
resolutions: on a K-flat complex `P`, `Lf^* P ≅ f^* P`
(`AlgebraicGeometry.Scheme.Hom.derivedPullbackKFlatIso`). It exists because `f^*` sends
quasi-isomorphisms between K-flat complexes to quasi-isomorphisms
(`AlgebraicGeometry.Scheme.Modules.quasiIso_mapHomologicalComplex_pullback_of_isKFlat`) and K-flat
complexes form a left derivability structure on complexes of `𝒪_Y`-modules. It is an absolute left
derived functor: `Lf^* ⋙ G` is a left derived functor of `f^* ⋙ G` for every functor `G`
(`AlgebraicGeometry.Scheme.Hom.isLeftDerivedFunctor_derivedPullback_comp`).

The derived pullback is left adjoint to the total direct image:
`Lf^* ⊣ Rf_*` (`AlgebraicGeometry.Scheme.Hom.derivedPullbackTotalDirectImageAdjunction`). It is
obtained from the adjunction `f^* ⊣ f_*` on homotopy categories by Mathlib's
`CategoryTheory.Adjunction.derived`, which applies because both derived functors are absolute.
Its unit and counit are induced by those of `f^* ⊣ f_*`. Consequently `Lf^*` is a triangulated
functor, and along the identity of `X` it is the identity functor
(`AlgebraicGeometry.Scheme.Hom.derivedPullbackIdIso`).

No hypothesis on `f` is needed, and the complexes are unbounded with arbitrary terms.

## References

* [Stacks Project, Lemma 20.27.1](https://stacks.math.columbia.edu/tag/06YJ), the derived pullback
  of unbounded complexes via K-flat resolutions, and
  [Section 20.28](https://stacks.math.columbia.edu/tag/079V) for its adjunction with `Rf_*`.
* J. Lipman, *Notes on derived functors and Grothendieck duality*, in *Foundations of Grothendieck
  duality for diagrams of schemes*, Lecture Notes in Math. 1960, Springer (2009), §3.1–3.2.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w w' u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section Derives

variable {H : Type*} [Category* H] (G : CochainComplex X.Modules ℤ ⥤ H)
  (hG : (HomologicalComplex.quasiIso X.Modules (.up ℤ)).IsInvertedBy G)

include hG in
/-- The K-flat localizer morphism on complexes of `𝒪_Y`-modules derives termwise pullback
followed by any functor `G` inverting quasi-isomorphisms of complexes of `𝒪_X`-modules. -/
theorem derives_pullback_of_inverts :
    (CochainComplex.KFlat.localizerMorphism Y.Modules).Derives
      ((pullback f).mapHomologicalComplex (.up ℤ) ⋙ G) := by
  rw [LocalizerMorphism.Derives, CochainComplex.KFlat.localizerMorphism_functor]
  intro P P' g hg
  have : QuasiIso g.hom := (CochainComplex.KFlat.quasiIso_iff g).1 hg
  exact hG _ ((HomologicalComplex.mem_quasiIso_iff _).2
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat f g.hom))

end Derives

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]

/-- The quotient functor to the homotopy category followed by `DerivedCategory.Qh` is a
localization functor for the quasi-isomorphisms of complexes. -/
private lemma isLocalization_quotient_comp_Qh (C : Type*) [Category C] [Abelian C]
    [HasDerivedCategory C] :
    (HomotopyCategory.quotient C (.up ℤ) ⋙ Qh).IsLocalization
      (HomologicalComplex.quasiIso C (.up ℤ)) :=
  Functor.IsLocalization.of_iso _ (quotientCompQhIso C).symm

attribute [local instance] isLocalization_quotient_comp_Qh

omit [HasDerivedCategory Y.Modules] in
/-- The K-flat localizer morphism derives the quotient functor to the homotopy category followed
by pullback on homotopy categories and `DerivedCategory.Qh`. -/
private lemma derives_quotient_comp_pullback :
    (CochainComplex.KFlat.localizerMorphism Y.Modules).Derives
      (HomotopyCategory.quotient Y.Modules (.up ℤ) ⋙
        (pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh) :=
  derives_pullback_of_inverts f (HomotopyCategory.quotient _ _ ⋙ Qh) (Localization.inverts _ _)

omit [HasDerivedCategory Y.Modules] in
/-- Pullback on homotopy categories, followed by `DerivedCategory.Qh`, has a left derived functor
with respect to quasi-isomorphisms. -/
instance hasLeftDerivedFunctor_pullback_mapHomotopyCategory :
    ((pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso Y.Modules (.up ℤ)) := by
  -- Existence does not depend on the model of `D(𝒪_Y)`; compare with the standard one.
  let := HasDerivedCategory.standard Y.Modules
  rw [Functor.hasLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) Qh _ _ (HomologicalComplex.quasiIso _ _)]
  have := (derives_quotient_comp_pullback f).hasPointwiseLeftDerivedFunctor
  infer_instance

/-- The derived pullback `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` along a morphism of schemes `f : X ⟶ Y`: the
left derived functor of the pullback of module sheaves, on unbounded complexes. -/
def derivedPullback : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  ((pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh).totalLeftDerived Qh
    (HomotopyCategory.quasiIso Y.Modules (.up ℤ))

/-- The comparison `Lf^* K ⟶ f^* K` of the derived pullback with termwise pullback, natural in
complexes `K` up to homotopy. -/
def derivedPullbackCounit :
    Qh ⋙ f.derivedPullback ⟶ (pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  ((pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh).totalLeftDerivedCounit Qh
    (HomotopyCategory.quasiIso Y.Modules (.up ℤ))

instance : f.derivedPullback.IsLeftDerivedFunctor f.derivedPullbackCounit
    (HomotopyCategory.quasiIso Y.Modules (.up ℤ)) := by
  dsimp only [derivedPullback, derivedPullbackCounit]
  infer_instance

/-- The derived pullback is also a left derived functor on cochain complexes, along the quotient
functor to the homotopy category followed by `DerivedCategory.Qh`. -/
private lemma isLeftDerivedFunctor_derivedPullback_precomp :
    f.derivedPullback.IsLeftDerivedFunctor
      ((Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient _ _) f.derivedPullbackCounit)
      (HomologicalComplex.quasiIso Y.Modules (.up ℤ)) :=
  (Functor.isLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) (HomotopyCategory.quasiIso _ _) _ _).1
    inferInstance

/-- **The derived pullback is absolute.** For every functor `G` out of `D(𝒪_X)`, the composite
`Lf^* ⋙ G` is a left derived functor of the pullback on homotopy categories followed by
`DerivedCategory.Qh ⋙ G`. -/
theorem isLeftDerivedFunctor_derivedPullback_comp {E : Type*} [Category* E]
    (G : DerivedCategory X.Modules ⥤ E) :
    (f.derivedPullback ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight f.derivedPullbackCounit G)
      (HomotopyCategory.quasiIso Y.Modules (.up ℤ)) := by
  rw [Functor.isLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) _ (HomologicalComplex.quasiIso _ _)]
  have := isLeftDerivedFunctor_derivedPullback_precomp f
  have h := (derives_quotient_comp_pullback f).isLeftDerivedFunctor_comp
    ((Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (HomotopyCategory.quotient _ _) f.derivedPullbackCounit) G
  convert h using 1
  · rfl
  · ext K
    simp

/-- On a K-flat complex `P`, the comparison `Lf^* P ⟶ f^* P` is an isomorphism. -/
instance isIso_derivedPullbackCounit_app_quotient_obj (P : CochainComplex Y.Modules ℤ)
    [P.IsKFlat] :
    IsIso (f.derivedPullbackCounit.app ((HomotopyCategory.quotient _ _).obj P)) := by
  have := isLeftDerivedFunctor_derivedPullback_precomp f
  have h := (derives_quotient_comp_pullback f).isIso' ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (HomotopyCategory.quotient _ _) f.derivedPullbackCounit)
    (CochainComplex.KFlat.mk P)
  rw [CochainComplex.KFlat.localizerMorphism_functor] at h
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Category.id_comp, ObjectProperty.ι_obj] at h
  rwa [CochainComplex.KFlat.mk_obj] at h

/-- On a K-flat complex `P`, the derived pullback is the termwise pullback: `Lf^* P ≅ f^* P`. -/
def derivedPullbackKFlatIso (P : CochainComplex Y.Modules ℤ) [P.IsKFlat] :
    f.derivedPullback.obj (Q.obj P) ≅ Q.obj (((pullback f).mapHomologicalComplex (.up ℤ)).obj P) :=
  f.derivedPullback.mapIso ((quotientCompQhIso _).app P).symm ≪≫
    asIso (f.derivedPullbackCounit.app ((HomotopyCategory.quotient _ _).obj P)) ≪≫
    Qh.mapIso (((pullback f).mapHomotopyCategoryFactors (.up ℤ)).app P).symm ≪≫
    (quotientCompQhIso _).app _

/-- **The derived pullback is left adjoint to the total direct image**: `Lf^* ⊣ Rf_*` on the
unbounded derived categories of module sheaves, for every morphism of schemes `f`. It is induced
by the adjunction `f^* ⊣ f_*` on homotopy categories. -/
def derivedPullbackTotalDirectImageAdjunction : f.derivedPullback ⊣ f.totalDirectImage :=
  have := f.isLeftDerivedFunctor_derivedPullback_comp f.totalDirectImage
  ((pullbackPushforwardAdjunction f).mapHomotopyCategory (.up ℤ)).derived
    (HomotopyCategory.quasiIso _ _) (HomotopyCategory.quasiIso _ _) f.derivedPullbackCounit
    (pushforward f).rightDerivedFunctorUnith

/-- The unit of `Lf^* ⊣ Rf_*` is induced by the unit of `f^* ⊣ f_*`: on the class of a complex `K`,
the unit followed by `Rf_*` of the comparison `Lf^* K ⟶ f^* K` is the unit `K ⟶ f_* f^* K`
followed by the comparison `f_* f^* K ⟶ Rf_* f^* K`. -/
@[reassoc (attr := simp)]
lemma derivedPullbackTotalDirectImageAdjunction_unit_fac_app
    (K : HomotopyCategory Y.Modules (.up ℤ)) :
    f.derivedPullbackTotalDirectImageAdjunction.unit.app (Qh.obj K) ≫
        f.totalDirectImage.map (f.derivedPullbackCounit.app K) =
      Qh.map (((pullbackPushforwardAdjunction f).mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        (pushforward f).rightDerivedFunctorUnith.app
          (((pullback f).mapHomotopyCategory (.up ℤ)).obj K) := by
  simp [derivedPullbackTotalDirectImageAdjunction]

/-- The counit of `Lf^* ⊣ Rf_*` is induced by the counit of `f^* ⊣ f_*`: on the class of a
complex `L`, `Lf^*` of the comparison `f_* L ⟶ Rf_* L` followed by the counit is the comparison
`Lf^* f_* L ⟶ f^* f_* L` followed by the counit `f^* f_* L ⟶ L`. -/
@[reassoc (attr := simp)]
lemma derivedPullbackTotalDirectImageAdjunction_counit_fac_app
    (L : HomotopyCategory X.Modules (.up ℤ)) :
    f.derivedPullback.map ((pushforward f).rightDerivedFunctorUnith.app L) ≫
        f.derivedPullbackTotalDirectImageAdjunction.counit.app (Qh.obj L) =
      f.derivedPullbackCounit.app (((pushforward f).mapHomotopyCategory (.up ℤ)).obj L) ≫
        Qh.map (((pullbackPushforwardAdjunction f).mapHomotopyCategory (.up ℤ)).counit.app L) := by
  simp [derivedPullbackTotalDirectImageAdjunction]

instance : f.derivedPullback.CommShift ℤ :=
  f.derivedPullbackTotalDirectImageAdjunction.leftAdjointCommShift ℤ

instance : f.derivedPullbackTotalDirectImageAdjunction.CommShift ℤ :=
  f.derivedPullbackTotalDirectImageAdjunction.commShift_of_rightAdjoint ℤ

instance : f.derivedPullback.IsTriangulated :=
  f.derivedPullbackTotalDirectImageAdjunction.isTriangulated_leftAdjoint

variable (X) in
/-- The derived pullback along the identity of `X` is the identity functor of `D(𝒪_X)`, as the left
adjoint of the total direct image along the identity. -/
def derivedPullbackIdIso : derivedPullback (𝟙 X) ≅ 𝟭 (DerivedCategory X.Modules) :=
  (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight (totalDirectImageIdIso X).symm)

end AlgebraicGeometry.Scheme.Hom
