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

/-! The charts of `P(E)` and their comparisons with `Proj (Sym Γ(E, U))` are restated here with
types that mention only `E`, `X` and an affine open, so that they can be rewritten with. -/

/-- The graded symmetric algebra of `E`. -/
private def symAlg : CommMon (GradedObject ℕ X.Modules) :=
  ((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj

private instance (n : ℕ) : ((symAlg E).X n).IsQuasicoherent :=
  inferInstanceAs ((((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n).IsQuasicoherent)

/-- The chart of `P(E)` over an affine open `U`. -/
private def projChart (U : X.affineOpens) : Scheme.{u} :=
  Proj ((symAlg E).gradedSectionsGrading U.val)

/-- The inclusion of the chart of `P(E)` over an affine open `U`. -/
private def projChartι (U : X.affineOpens) : projChart E U ⟶ projectiveBundle X E :=
  (symAlg E).relativeProjCover.f ⟨U.val, U.property⟩

/-- The structure morphism of the chart of `P(E)` over an affine open `U`. -/
private def projChartToSpec (U : X.affineOpens) : projChart E U ⟶ Spec Γ(X, U.val) :=
  Proj.toSpecCoeff ((symAlg E).gradedSectionsGrading U.val)

/-- The chart of `P(E)` over an affine open `U` is `Proj (Sym Γ(E, U))`. -/
private def projChartIso (U : X.affineOpens) :
    projChart E U ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U.val) Γ(E, U.val)) :=
  (projectiveBundle.sectionsProjIso ⟨E, inferInstance⟩ U.property).symm

private theorem isPullback_projChartι (U : X.affineOpens) :
    IsPullback (projChartToSpec E U) (projChartι E U) U.property.fromSpec
      (projectiveBundle.projection X E) :=
  (symAlg E).isPullback_relativeProjCover_fromSpec ⟨U.val, U.property⟩

private theorem projChartIso_hom_projToSpec (U : X.affineOpens) :
    (projChartIso E U).hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, U.val) Γ(E, U.val) =
      projChartToSpec E U :=
  (Iso.inv_comp_eq _).2 <| (projectiveBundle.sectionsProjIso_hom_toSpecCoeff
    ⟨E, inferInstance⟩ U.property).trans ((Proj.toSpecCoeff_def _).trans
      (TauCeti.SymmetricAlgebra.projToSpec_def _ _).symm) |>.symm

/-- The transition map of the charts of `P(E)` over `U` and `V`, for a basic open `U` of `V`. -/
private def projChartMap {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    projChart E ⟨U.toOpens, U.property⟩ ⟶ projChart E ⟨V.toOpens, V.property⟩ :=
  (symAlg E).relativeProjGluingData.functor.map i

/-- The graded ring map `Sym Γ(E, V) → Sym Γ(E, U)` induced by restriction of sections, read
through the graded rings of sections. -/
private def symRestrict {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (j : U ⟶ V) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, V) Γ(E, V) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U) Γ(E, U) :=
  (gradedSymmetricAlgebraSectionsGradedHomInv ⟨E, inferInstance⟩ hU).comp
    (((symAlg E).restrictGradedSectionsGradedHom j).comp
      (gradedSymmetricAlgebraSectionsGradedHom ⟨E, inferInstance⟩ hV))

private theorem symRestrict_ι {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (j : U ⟶ V) (m : Γ(E, V)) :
    symRestrict E hU hV j (SymmetricAlgebra.ι Γ(X, V) _ m) =
      SymmetricAlgebra.ι Γ(X, U) _ (E.presheaf.map j.op m) := by
  let F : QuasicoherentSheaf X := ⟨E, inferInstance⟩
  refine (gradedSymmetricAlgebraSectionsGradedHomInv_apply F hU _).trans ?_
  refine (AlgEquiv.symm_apply_eq _).2 ?_
  refine ((symAlg E).restrictGradedSectionsGradedHom_apply j _).trans ?_
  refine (congrArg _ (gradedSymmetricAlgebraSectionsGradedHom_apply F hV _)).trans ?_
  refine (gradedSymmetricAlgebraSectionsEquiv_restrict F hV hU j _).trans (congrArg _ ?_)
  exact SymmetricAlgebra.mapₛₗ_ι _ m

private theorem exists_projChartMap_projChartIso_hom {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    ∃ hφ, projChartMap E i ≫ (projChartIso E ⟨V.toOpens, V.property⟩).hom =
      (projChartIso E ⟨U.toOpens, U.property⟩).hom ≫
        Proj.map (symRestrict E U.property V.property
          ((AffineZariskiSite.toOpensFunctor X).map i)) hφ := by
  let F : QuasicoherentSheaf X := ⟨E, inferInstance⟩
  have hV := HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F V.property).surjective
  have hU := HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F U.property).surjective
  have hr := (symAlg E).irrelevant_le_map_restrictGradedSections_toOpensFunctor i
  have hφ := HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_comp hV hr)
    (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv F U.property)
  refine ⟨hφ, ?_⟩
  refine (congrArg _ (projectiveBundle.sectionsProjIso_inv F V.property)).trans (Eq.trans ?_
    (congrArg (· ≫ _) (projectiveBundle.sectionsProjIso_inv F U.property)).symm)
  refine (Proj.map_comp _ _ hV hr).symm.trans (Eq.trans ?_ (Proj.map_comp _ _ hφ hU))
  refine Proj.map_congr (GradedRingHom.ext fun x ↦ ?_) _ _
  exact (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F U.property _).symm

/-- The isomorphism from the chart of `P(E)` over an affine open `U` to the part `G(1, Γ(E, U))`
of `G(1, E)` over `U`. -/
private def projChartGrassmannianIso (U : X.affineOpens) :
    projChart E U ≅ grassmannianChart E 1 U :=
  projChartIso E U ≪≫ (toProjIso Γ(X, U.val) (M := Γ(E, U.val))).symm

private theorem projChartGrassmannianIso_hom_toProj (U : X.affineOpens) :
    (projChartGrassmannianIso E U).hom ≫ toProj Γ(X, U.val) (M := Γ(E, U.val)) =
      (projChartIso E U).hom := by
  rw [projChartGrassmannianIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← toProjIso_hom,
    Iso.inv_hom_id, Category.comp_id]

private theorem projChartGrassmannianIso_hom_toSpec (U : X.affineOpens) :
    (projChartGrassmannianIso E U).hom ≫ toSpec Γ(X, U.val) Γ(E, U.val) 1 =
      projChartToSpec E U := by
  rw [← toProj_projToSpec, ← Category.assoc, projChartGrassmannianIso_hom_toProj,
    projChartIso_hom_projToSpec]

/-- The isomorphisms over the affine opens are compatible with restriction to basic opens. -/
private theorem projChartMap_projChartGrassmannianIso_hom {U V : X.AffineZariskiSite} (i : U ⟶ V)
    (h : U.toOpens ≤ V.toOpens) :
    projChartMap E i ≫ (projChartGrassmannianIso E ⟨V.toOpens, V.property⟩).hom =
      (projChartGrassmannianIso E ⟨U.toOpens, U.property⟩).hom ≫
        grassmannianChartMap E 1 (U := ⟨V.toOpens, V.property⟩)
          (V := ⟨U.toOpens, U.property⟩) h := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hE := E.isBaseChange_sectionsRestrictionLinearMap V.property U.property h fun _ ↦ rfl
  obtain ⟨hφ, hmap⟩ := exists_projChartMap_projChartIso_hom E i
  have key := IsBaseChange.grassmannianSchemeHom_comp_toProj hE _ (fun m ↦
    (symRestrict_ι E U.property V.property _ m).trans
      (congrArg _ (sectionsRestrictionLinearMap_apply _ _ _ _).symm)) hφ
  rw [← cancel_mono (toProj Γ(X, V.toOpens) (M := Γ(E, V.toOpens))), Category.assoc,
    Category.assoc, projChartGrassmannianIso_hom_toProj, grassmannianChartMap_eq]
  refine Eq.trans ?_ (congrArg _ key.symm)
  rw [← Category.assoc, projChartGrassmannianIso_hom_toProj, hmap]
  rfl

private theorem projChartMap_projChartGrassmannianIso_hom_grassmannianι
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    projChartMap E i ≫ (projChartGrassmannianIso E ⟨V.toOpens, V.property⟩).hom ≫
        grassmannianι E 1 ⟨V.toOpens, V.property⟩ =
      (projChartGrassmannianIso E ⟨U.toOpens, U.property⟩).hom ≫
        grassmannianι E 1 ⟨U.toOpens, U.property⟩ := by
  rw [← Category.assoc, projChartMap_projChartGrassmannianIso_hom E i
    (leOfHom ((AffineZariskiSite.toOpensFunctor X).map i)), Category.assoc,
    grassmannianChartMap_grassmannianι]

/-- The morphism `P(E) ⟶ G(1, E)` glued from the isomorphisms over the affine opens. -/
private def projToGrassmannian : projectiveBundle X E ⟶ grassmannian E 1 :=
  colimit.desc (symAlg E).relativeProjGluingData.functor
    { pt := grassmannian E 1
      ι :=
        { app U := (projChartGrassmannianIso E ⟨U.toOpens, U.property⟩).hom ≫
            grassmannianι E 1 ⟨U.toOpens, U.property⟩
          naturality _ _ i := (projChartMap_projChartGrassmannianIso_hom_grassmannianι E i).trans
            (Category.comp_id _).symm } }

private theorem projChartι_projToGrassmannian (U : X.affineOpens) :
    projChartι E U ≫ projToGrassmannian E =
      (projChartGrassmannianIso E U).hom ≫ grassmannianι E 1 U :=
  colimit.ι_desc (F := (symAlg E).relativeProjGluingData.functor) _
    (⟨U.val, U.property⟩ : X.AffineZariskiSite)

private theorem projToGrassmannian_toBase :
    projToGrassmannian E ≫ grassmannianToBase E 1 = projectiveBundle.projection X E :=
  (symAlg E).relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ by
    let U' : X.affineOpens := ⟨U.toOpens, U.property⟩
    change projChartι E U' ≫ projToGrassmannian E ≫ grassmannianToBase E 1 =
      projChartι E U' ≫ projectiveBundle.projection X E
    rw [← Category.assoc, projChartι_projToGrassmannian, Category.assoc, grassmannianι_toBase,
      ← Category.assoc, projChartGrassmannianIso_hom_toSpec]
    exact (isPullback_projChartι E U').w

/-- Over an affine open `U`, the morphism `P(E) ⟶ G(1, E)` is the isomorphism of the charts. -/
private theorem isPullback_projToGrassmannian (U : X.affineOpens) :
    IsPullback (projChartGrassmannianIso E U).hom (projChartι E U) (grassmannianι E 1 U)
      (projToGrassmannian E) := by
  have H := isPullback_projChartι E U
  rw [← projChartGrassmannianIso_hom_toSpec, ← projToGrassmannian_toBase] at H
  exact IsPullback.of_right H (projChartι_projToGrassmannian E U).symm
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

/-- Over an affine open `U`, the isomorphism `G(1, E) ≅ P(E)` is the isomorphism
`G(1, Γ(E, U)) ≅ Proj (Sym Γ(E, U))` followed by the chart of `P(E)` over `U`. -/
@[reassoc]
theorem grassmannianι_grassmannianOneIso_hom (U : X.affineOpens) :
    grassmannianι E 1 U ≫ (grassmannianOneIso E).hom =
      toProj Γ(X, U.val) (M := Γ(E, U.val)) ≫
        (projectiveBundle.sectionsProjIso ⟨E, inferInstance⟩ U.property).hom ≫
          ((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.relativeProjCover.f
            ⟨U.val, U.property⟩ := by
  refine (Iso.comp_inv_eq (asIso (projToGrassmannian E))).2 ?_
  have h := projChartι_projToGrassmannian E U
  have h' : (projChartIso E U).inv ≫ (projChartGrassmannianIso E U).hom =
      (toProjIso Γ(X, U.val) (M := Γ(E, U.val))).inv := by
    rw [projChartGrassmannianIso, Iso.trans_hom, Iso.inv_hom_id_assoc, Iso.symm_hom]
  change _ = (toProj Γ(X, U.val) (M := Γ(E, U.val)) ≫ (projChartIso E U).inv ≫
    projChartι E U) ≫ projToGrassmannian E
  rw [Category.assoc, Category.assoc, h, reassoc_of% h', ← toProjIso_hom, Iso.hom_inv_id_assoc]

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
