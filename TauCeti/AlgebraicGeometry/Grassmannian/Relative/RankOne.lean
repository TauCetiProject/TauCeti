/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.RankOne
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Sections
import TauCeti.AlgebraicGeometry.Grassmannian.RankOne.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange

/-!
# The rank-one relative Grassmannian is the projective bundle

Let `E` be a quasi-coherent module on a scheme `X`. The relative Grassmannian `G(1, E)` of rank-one
quotients of `E` and the projective bundle `P(E) = Proj_X (Sym E)` are isomorphic over `X`
(`AlgebraicGeometry.Scheme.Modules.grassmannianOneIso`). No finiteness of `E` and no hypothesis on
`X` is used.

Over an affine open `U` of `X` the two schemes are `G(1, Γ(E, U))` and `Proj (Sym Γ(E, U))`, and
`Module.Grassmannian.toProjIso` identifies them. These identifications commute with base change of
modules (`IsBaseChange.grassmannianSchemeHom_comp_toProj`), hence with restriction of sections to a
basic open of `U`. The projective bundle is glued along these restrictions, so the inverses of the
identifications glue to a morphism `P(E) ⟶ G(1, E)`. Over each affine open of `X` it is an
isomorphism, so it is an isomorphism.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianOneIso E`: the isomorphism `G(1, E) ≅ P(E)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.grassmannianι_grassmannianOneIso_hom`: over an affine open `U`
  it is `Module.Grassmannian.toProj` for the module `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.chart_grassmannianOneIso_inv`: the same for its inverse, on the
  chart of `P(E)` over `U`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianOneIso_hom_projection`: it lies over `X`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Module.Grassmannian TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

section Charts

variable (E : X.Modules) [E.IsQuasicoherent]

/-! The charts of `P(E)` and `sectionsProjIso` are stated for `⟨E, inferInstance⟩ :
QuasicoherentSheaf X`, in which `E : X.Modules` has the expected type `SheafOfModules _` only after
unfolding `Scheme.Modules`. `rw` does not find patterns in such terms, so the proofs below chain
equalities with `Eq.trans` and `congrArg`. -/

/-- The isomorphism from the chart of `P(E)` over an affine open `U` to the part `G(1, Γ(E, U))`
of `G(1, E)` over `U`. -/
private def chartGrassmannianIso (U : X.affineOpens) :
    Proj ((projectiveBundle.symAlg X E).gradedSectionsGrading U.val) ≅ grassmannianChart E 1 U :=
  (projectiveBundle.sectionsProjIso ⟨E, inferInstance⟩ U.property).symm ≪≫
    (toProjIso Γ(X, U.val) (M := Γ(E, U.val))).symm

private theorem chartGrassmannianIso_hom_toProj (U : X.affineOpens) :
    (chartGrassmannianIso E U).hom ≫ toProj Γ(X, U.val) (M := Γ(E, U.val)) =
      (projectiveBundle.sectionsProjIso ⟨E, inferInstance⟩ U.property).inv :=
  (Category.assoc _ _ _).trans <| (congrArg _ ((congrArg _ (toProjIso_hom _).symm).trans
    (toProjIso Γ(X, U.val) (M := Γ(E, U.val))).inv_hom_id)).trans (Category.comp_id _)

private theorem chartGrassmannianIso_hom_toSpec (U : X.affineOpens) :
    (chartGrassmannianIso E U).hom ≫ toSpec Γ(X, U.val) Γ(E, U.val) 1 =
      Proj.toSpecCoeff ((projectiveBundle.symAlg X E).gradedSectionsGrading U.val) :=
  (congrArg _ (toProj_projToSpec _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (chartGrassmannianIso_hom_toProj E U)).trans <| (Iso.inv_comp_eq _).2 <|
      ((projectiveBundle.sectionsProjIso_hom_toSpecCoeff ⟨E, inferInstance⟩ U.property).trans
        (Proj.toSpecCoeff_homogeneousSubmodule _ _)).symm

/-- The isomorphisms over the affine opens are compatible with restriction to basic opens. -/
private theorem map_chartGrassmannianIso_hom {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    (projectiveBundle.symAlg X E).relativeProjGluingData.functor.map i ≫
        (chartGrassmannianIso E ⟨V.toOpens, V.property⟩).hom =
      (chartGrassmannianIso E ⟨U.toOpens, U.property⟩).hom ≫
        grassmannianChartMap E 1 (U := ⟨V.toOpens, V.property⟩) (V := ⟨U.toOpens, U.property⟩)
          (leOfHom ((AffineZariskiSite.toOpensFunctor X).map i)) := by
  let F : QuasicoherentSheaf X := ⟨E, inferInstance⟩
  let j := (AffineZariskiSite.toOpensFunctor X).map i
  have h : U.toOpens ≤ V.toOpens := leOfHom j
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hE := E.isBaseChange_sectionsRestrictionLinearMap V.property U.property h fun _ ↦ rfl
  -- `toProj` intertwines the base change of Grassmannians, which is `grassmannianChartMap` by
  -- `grassmannianChartMap_eq`, with `Proj.map` of the restriction `Sym Γ(E, V) → Sym Γ(E, U)`
  have key := IsBaseChange.grassmannianSchemeHom_comp_toProj hE _
    (fun m ↦ (LinearMap.symmetricAlgebraGradedMapₛₗ_apply _ _).trans <|
      (SymmetricAlgebra.mapₛₗ_ι _ m).trans
        (congrArg _ (E.sectionsRestrictionLinearMap_apply h (fun _ ↦ rfl) m).symm))
    (projectiveBundle.irrelevant_le_map_symmetricAlgebraGradedMapₛₗ_restrict F i)
  -- under `toProj`, both sides are `Proj.map` of the restriction after `sectionsProjIso`
  refine (cancel_mono (toProj Γ(X, V.toOpens) (M := Γ(E, V.toOpens)))).1 <|
    (Category.assoc _ _ _).trans <| (congrArg _ (chartGrassmannianIso_hom_toProj E _)).trans <|
      (projectiveBundle.relativeProjGluingData_map_sectionsProjIso_inv F i).trans <|
        (congrArg (· ≫ _) (chartGrassmannianIso_hom_toProj E _)).symm.trans <|
          (Category.assoc _ _ _).trans <| (congrArg _ ?_).trans (Category.assoc _ _ _).symm
  exact ((congrArg (· ≫ _) (grassmannianChartMap_eq E 1 h)).trans key).symm

/-- The morphism `P(E) ⟶ G(1, E)` glued from the isomorphisms over the affine opens. -/
private def projToGrassmannian : projectiveBundle X E ⟶ grassmannian E 1 :=
  colimit.desc (projectiveBundle.symAlg X E).relativeProjGluingData.functor
    { pt := grassmannian E 1
      ι :=
        { app U := (chartGrassmannianIso E ⟨U.toOpens, U.property⟩).hom ≫
            grassmannianι E 1 ⟨U.toOpens, U.property⟩
          naturality _ _ i := (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) (map_chartGrassmannianIso_hom E i)).trans <|
              (Category.assoc _ _ _).trans <|
                (congrArg _ (grassmannianChartMap_grassmannianι E 1 _)).trans
                  (Category.comp_id _).symm } }

private theorem chart_projToGrassmannian (U : X.AffineZariskiSite) :
    projectiveBundle.chart X E U ≫ projToGrassmannian E =
      (chartGrassmannianIso E ⟨U.toOpens, U.property⟩).hom ≫
        grassmannianι E 1 ⟨U.toOpens, U.property⟩ :=
  colimit.ι_desc (F := (projectiveBundle.symAlg X E).relativeProjGluingData.functor) _ U

private theorem projToGrassmannian_toBase :
    projToGrassmannian E ≫ grassmannianToBase E 1 = projectiveBundle.projection X E :=
  (projectiveBundle.symAlg X E).relativeProjCover.hom_ext _ _ fun U ↦
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (chart_projToGrassmannian E U)).trans <|
      (Category.assoc _ _ _).trans <| (congrArg _ (grassmannianι_toBase E 1 _)).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) (chartGrassmannianIso_hom_toSpec E _)).trans
            (projectiveBundle.isPullback_chart_fromSpec X E U).w

/-- Over an affine open `U`, the morphism `P(E) ⟶ G(1, E)` is the isomorphism of the charts. -/
private theorem isPullback_projToGrassmannian (U : X.affineOpens) :
    IsPullback (chartGrassmannianIso E U).hom (projectiveBundle.chart X E ⟨U.val, U.property⟩)
      (grassmannianι E 1 U) (projToGrassmannian E) := by
  have H := projectiveBundle.isPullback_chart_fromSpec X E ⟨U.val, U.property⟩
  rw [← chartGrassmannianIso_hom_toSpec, ← projToGrassmannian_toBase] at H
  exact IsPullback.of_right H (chart_projToGrassmannian E ⟨U.val, U.property⟩).symm
    (isPullback_grassmannianι_fromSpec E 1 U)

private instance isIso_projToGrassmannian : IsIso (projToGrassmannian E) := by
  refine (IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _
    (iSup_opensRange_grassmannianι_eq_top E 1) fun U ↦ ?_)
  have h := (isPullback_projToGrassmannian E U).flip
  refine (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (morphismRestrictOpensRange _ _)).2 ?_
  rw [← h.isoPullback_inv_snd]
  exact MorphismProperty.isomorphisms.infer_property _

end Charts

variable (E : X.Modules) [E.IsQuasicoherent]

/-- **The rank-one relative Grassmannian is the projective bundle.** For a quasi-coherent module
`E` on a scheme `X`, the isomorphism `G(1, E) ≅ P(E)` over `X` that is `G(1, M) ≅ Proj (Sym M)`
(`Module.Grassmannian.toProj`) for `M = Γ(E, U)` over each affine open `U`
(`AlgebraicGeometry.Scheme.Modules.grassmannianι_grassmannianOneIso_hom`). -/
def grassmannianOneIso : grassmannian E 1 ≅ projectiveBundle X E :=
  (asIso (projToGrassmannian E)).symm

/-- Over an affine open `U`, the inverse isomorphism `P(E) ≅ G(1, E)` is, on the chart of `P(E)`
over `U`, the isomorphism `Proj (Sym Γ(E, U)) ≅ G(1, Γ(E, U))` followed by the inclusion of the
part of `G(1, E)` over `U`. -/
@[reassoc]
theorem chart_grassmannianOneIso_inv (U : X.affineOpens) :
    projectiveBundle.chart X E ⟨U.val, U.property⟩ ≫ (grassmannianOneIso E).inv =
      (projectiveBundle.sectionsProjIso ⟨E, inferInstance⟩ U.property).inv ≫
        (toProjIso Γ(X, U.val) (M := Γ(E, U.val))).inv ≫ grassmannianι E 1 U :=
  (chart_projToGrassmannian E ⟨U.val, U.property⟩).trans (Category.assoc _ _ _)

/-- Over an affine open `U`, the isomorphism `G(1, E) ≅ P(E)` is the isomorphism
`G(1, Γ(E, U)) ≅ Proj (Sym Γ(E, U))` followed by the chart of `P(E)` over `U`. -/
@[reassoc]
theorem grassmannianι_grassmannianOneIso_hom (U : X.affineOpens) :
    grassmannianι E 1 U ≫ (grassmannianOneIso E).hom =
      toProj Γ(X, U.val) (M := Γ(E, U.val)) ≫
        (projectiveBundle.sectionsProjIso ⟨E, inferInstance⟩ U.property).hom ≫
          projectiveBundle.chart X E ⟨U.val, U.property⟩ := by
  refine (Iso.comp_inv_eq _).2 ?_
  -- cancel `toProjIso` and `sectionsProjIso` against their inverses in the chart lemma for `inv`
  have h₁ : grassmannianι E 1 U = toProj Γ(X, U.val) (M := Γ(E, U.val)) ≫
      (toProjIso Γ(X, U.val) (M := Γ(E, U.val))).inv ≫ grassmannianι E 1 U := by
    rw [← toProjIso_hom, Iso.hom_inv_id_assoc]
  have h₂ : (toProjIso Γ(X, U.val) (M := Γ(E, U.val))).inv ≫ grassmannianι E 1 U =
      ((projectiveBundle.sectionsProjIso ⟨E, inferInstance⟩ U.property).hom ≫
        projectiveBundle.chart X E ⟨U.val, U.property⟩) ≫ (grassmannianOneIso E).inv :=
    ((projectiveBundle.sectionsProjIso ⟨E, inferInstance⟩ U.property).hom_inv_id_assoc
      _).symm.trans <|
        (congrArg _ (chart_grassmannianOneIso_inv E U).symm).trans (Category.assoc _ _ _).symm
  exact h₁.trans ((congrArg _ h₂).trans (Category.assoc _ _ _).symm)

/-- The isomorphism `G(1, E) ≅ P(E)` lies over `X`. -/
@[reassoc (attr := simp)]
theorem grassmannianOneIso_hom_projection :
    (grassmannianOneIso E).hom ≫ projectiveBundle.projection X E = grassmannianToBase E 1 :=
  (Iso.inv_comp_eq (asIso (projToGrassmannian E))).2
    (projToGrassmannian_toBase E).symm

/-- The inverse isomorphism `P(E) ≅ G(1, E)` lies over `X`. -/
@[reassoc (attr := simp)]
theorem grassmannianOneIso_inv_toBase :
    (grassmannianOneIso E).inv ≫ grassmannianToBase E 1 = projectiveBundle.projection X E := by
  rw [Iso.inv_comp_eq, grassmannianOneIso_hom_projection]

/-- **The projective bundle over an affine open is the rank-one Grassmannian of the sections.** The
isomorphism `G(1, E) ≅ P(E)` identifies the parts of the two schemes over an affine open `U`. -/
theorem isPullback_grassmannianι_grassmannianOneIso_hom (U : X.affineOpens) :
    IsPullback (toSpec Γ(X, U.val) Γ(E, U.val) 1) (grassmannianι E 1 U ≫ (grassmannianOneIso E).hom)
      U.property.fromSpec (projectiveBundle.projection X E) :=
  (isPullback_grassmannianι_fromSpec E 1 U).of_iso (.refl _) (.refl _) (grassmannianOneIso E)
    (.refl _) (by simp) (by simp) (by simp) (by simp)

end AlgebraicGeometry.Scheme.Modules
