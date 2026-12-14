/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.PullbackSections

/-!
# Grassmannians of modules pulled back from an affine base

For a module `M` over `R` and a morphism `f : X ⟶ Spec R`, the relative Grassmannian of
`f^* M~` is the base change to `X` of the Grassmannian of `M`. The comparison is obtained by
gluing the base-change morphisms of the modules of sections over the affine opens of `X`.
The construction uses `AlgebraicGeometry.Scheme.Modules.isColimitGrassmannianCocone`, and the
cartesian-square assertion follows from `IsBaseChange.isPullback_grassmannianSchemeHom` by
`AlgebraicGeometry.Scheme.isPullback_of_openCover`.

These comparisons allow universal quotient families over an affine base to be transported to
an arbitrary scheme over that base.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHom`: the comparison morphism.
* `AlgebraicGeometry.Scheme.Hom.grassmannianι_pullbackTildeGrassmannianHom`: its restriction to
  each affine open is the base-change morphism for sections of `f^* M~`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHom`: the comparison and the
  structure morphisms form a cartesian square, with no finiteness hypotheses on `M`.

## References

* The Stacks Project, Tag 089R, for the quotient Grassmannian functor.
-/

public section

universe u

open CategoryTheory Limits TensorProduct Module.Grassmannian

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R) (M : ModuleCat.{u} R)
  (k : ℕ)

/-- The Grassmannian comparison over an affine open of `X`. -/
private noncomputable def pullbackTildeGrassmannianChartHom (U : X.affineOpens) :
    Modules.grassmannianChart ((Modules.pullback f).obj (tilde M)) k U ⟶ scheme R M k :=
  let := f.sectionsAlgebra U.val
  let := f.pullbackTildeSectionsModule M U.val
  letI := f.isScalarTower_pullbackTildeSections M U.val
  (f.isBaseChange_pullbackTildeSections M U.property).grassmannianSchemeHom k

/-- The affine comparisons agree with restriction to smaller affine opens. -/
private theorem grassmannianChartMap_pullbackTildeGrassmannianChartHom {U V : X.affineOpens}
    (h : V.val ≤ U.val) :
    Modules.grassmannianChartMap ((Modules.pullback f).obj (tilde M)) k h ≫
        f.pullbackTildeGrassmannianChartHom M k U =
      f.pullbackTildeGrassmannianChartHom M k V := by
  let E := (Modules.pullback f).obj (tilde M)
  let := f.sectionsAlgebra U.val
  let := f.sectionsAlgebra V.val
  let := restrictionAlgebra h
  let := f.pullbackTildeSectionsModule M U.val
  let := f.pullbackTildeSectionsModule M V.val
  let := Modules.restrictionModule E h
  have := f.isScalarTower_restrictionAlgebra h
  have := f.isScalarTower_pullbackTildeSections M U.val
  have := f.isScalarTower_pullbackTildeSections M V.val
  have := Modules.isScalarTower_restriction E h
  have : IsScalarTower R Γ(X, U.val) Γ(E, V.val) :=
    .of_algebraMap_smul fun r s ↦ by
      rw [← algebraMap_smul Γ(X, V.val) (algebraMap R Γ(X, U.val) r) s,
        ← IsScalarTower.algebraMap_apply R Γ(X, U.val) Γ(X, V.val), algebraMap_smul]
  rw [Modules.grassmannianChartMap_eq, pullbackTildeGrassmannianChartHom,
    pullbackTildeGrassmannianChartHom, IsBaseChange.grassmannianSchemeHom_comp]
  apply IsBaseChange.grassmannianSchemeHom_congr _ k
    (f.isBaseChange_pullbackTildeSections M V.property)
  ext m
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Modules.sectionsRestrictionLinearMap_apply] using f.map_pullbackTildeSections M h m

/-- The cocone of affine Grassmannian comparisons with vertex `G(k, M)`. -/
private noncomputable def pullbackTildeGrassmannianCocone :
    Cocone (Modules.grassmannianFunctor ((Modules.pullback f).obj (tilde M)) k) where
  pt := scheme R M k
  ι :=
    { app U := eqToHom (Modules.grassmannianFunctor_obj _ k U) ≫
        f.pullbackTildeGrassmannianChartHom M k U
      naturality U V h := by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id, Modules.grassmannianFunctor_map]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact congrArg (eqToHom (Modules.grassmannianFunctor_obj _ k U) ≫ ·)
          (f.grassmannianChartMap_pullbackTildeGrassmannianChartHom M k (leOfHom h)) }

/-- The morphism `G(k, f^* M~) ⟶ G(k, M)` obtained by gluing base change of sections. -/
noncomputable def pullbackTildeGrassmannianHom :
    Modules.grassmannian ((Modules.pullback f).obj (tilde M)) k ⟶ scheme R M k :=
  eqToHom (Modules.grassmannianCocone_pt _ k).symm ≫
    (Modules.isColimitGrassmannianCocone _ k).desc (f.pullbackTildeGrassmannianCocone M k)

/-- The global comparison restricts to the comparison of the sections over each affine open. -/
@[reassoc (attr := simp)]
theorem grassmannianι_pullbackTildeGrassmannianHom (U : X.affineOpens) :
    letI := f.sectionsAlgebra U.val
    letI := f.pullbackTildeSectionsModule M U.val
    haveI := f.isScalarTower_pullbackTildeSections M U.val
    Modules.grassmannianι ((Modules.pullback f).obj (tilde M)) k U ≫
        f.pullbackTildeGrassmannianHom M k =
      (f.isBaseChange_pullbackTildeSections M U.property).grassmannianSchemeHom k := by
  have h := (Modules.isColimitGrassmannianCocone _ k).fac
    (f.pullbackTildeGrassmannianCocone M k) U
  -- The cocone leg contains the equality identifying its chart with the affine Grassmannian.
  erw [Modules.grassmannianCocone_ι_app] at h
  exact (cancel_epi (eqToHom (Modules.grassmannianFunctor_obj _ k U))).mp h

/-- The Grassmannian comparison lies over `f`. -/
@[reassoc (attr := simp)]
theorem pullbackTildeGrassmannianHom_toSpec :
    f.pullbackTildeGrassmannianHom M k ≫ toSpec R M k =
      Modules.grassmannianToBase ((Modules.pullback f).obj (tilde M)) k ≫ f := by
  apply Modules.grassmannian_hom_ext
  intro U
  let := f.sectionsAlgebra U.val
  let := f.pullbackTildeSectionsModule M U.val
  have := f.isScalarTower_pullbackTildeSections M U.val
  rw [grassmannianι_pullbackTildeGrassmannianHom_assoc,
    Modules.grassmannianι_toBase_assoc, f.fromSpec_toSpec U.property]
  exact (f.isBaseChange_pullbackTildeSections M U.property).grassmannianSchemeHom_toSpec k

/-- The relative Grassmannian of `f^* M~` is the base change of `G(k, M)` along `f`, for
an arbitrary module `M` and an arbitrary scheme over `Spec R`. -/
theorem isPullback_pullbackTildeGrassmannianHom :
    IsPullback (Modules.grassmannianToBase ((Modules.pullback f).obj (tilde M)) k)
      (f.pullbackTildeGrassmannianHom M k) f (toSpec R M k) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ X.directedAffineCover fun U ↦ ?_
  let E := (Modules.pullback f).obj (tilde M)
  let := f.sectionsAlgebra U.val
  let := f.pullbackTildeSectionsModule M U.val
  have := f.isScalarTower_pullbackTildeSections M U.val
  have hQ := (f.isBaseChange_pullbackTildeSections M U.property).isPullback_grassmannianSchemeHom k
  rw [← f.fromSpec_toSpec U.property] at hQ
  have hlocal : IsPullback (toSpec Γ(X, U.val) Γ(E, U.val) k ≫ U.property.isoSpec.inv)
      (f.pullbackTildeGrassmannianChartHom M k U) (U.val.ι ≫ f) (toSpec R M k) := by
    refine hQ.flip.of_iso (Iso.refl _) U.property.isoSpec.symm (Iso.refl _) (Iso.refl _)
      (by simp [E]) (by simp [pullbackTildeGrassmannianChartHom]) ?_ (by simp)
    simp [IsAffineOpen.fromSpec, Category.assoc]
  have hι : Modules.grassmannianι E k U ≫ f.pullbackTildeGrassmannianHom M k =
      f.pullbackTildeGrassmannianChartHom M k U :=
    f.grassmannianι_pullbackTildeGrassmannianHom M k U
  rw [← hι] at hlocal
  have hchart := (Modules.isPullback_grassmannianι E k U).flip
  dsimp only [Scheme.Cover.pullbackHom, Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f]
  exact hlocal.of_iso hchart.isoPullback (.refl _) (.refl _) (.refl _)
    ((Category.comp_id _).trans hchart.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans (hchart.isoPullback_hom_fst_assoc _).symm)
    (Category.id_comp _).symm (by simp)

end AlgebraicGeometry.Scheme.Hom
