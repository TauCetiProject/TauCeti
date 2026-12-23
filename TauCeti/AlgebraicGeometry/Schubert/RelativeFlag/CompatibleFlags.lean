/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.IntervalSheaf
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Section
import TauCeti.AlgebraicGeometry.Cover.Open

/-!
# Gluing affine flags to a section of the flag bundle

Let `E` be a quasi-coherent sheaf on a scheme `X`. The equivalence `flagBundleSectionEquiv`
identifies sections of its flag bundle with `CompatibleFlags` of quotient ranks `q`. Such a
family assigns a flag in the module of sections to each affine open. Its kernels are nested
on each open, and the kernels on a smaller open are spanned by restrictions.

The forward map evaluates a section on each affine open by
`AlgebraicGeometry.Scheme.Hom.sectionsFlag` (`flagBundleSectionEquiv_apply_flag`).
After gluing, `sectionsFlag_flagBundleSectionEquiv_symm_apply` recovers the original flags.
The inverse restricts to the classifying map of the given flag followed by the chart inclusion
(`fromSpec_flagBundleSectionEquiv_symm_apply`). Its projection to each Grassmannian
classifies the corresponding quotient (`fromSpec_flagBundleSectionEquiv_symm_apply_flagBundleπ`).
Thus a compatible family of nested kernels determines a unique section with those affine flags.
For a given section, `AlgebraicGeometry.Scheme.Hom.flagKernelData` is the quasi-coherent submodule
of `E` formed by the kernels of one step.

## Sources

The construction follows the gluing of a single quotient over a fixed affine base in
`Module.Grassmannian.homEquivCompatiblePoints`. The chart calculation reverses the argument
of `AlgebraicGeometry.Scheme.Hom.toSubmodule_sectionsFlag_eq_span` using
`IsCompatibleFlagStep.eq_span` and
`IsBaseChange.grassmannianEquiv_self_baseChange_eq_baseChange_iff`.
The transition formula for the affine cover follows the construction of `flagBundle`.
We glue over `X` by `AlgebraicGeometry.Scheme.OpenCover.glueMorphismsOverOfLocallyDirected`,
as in `TauCeti.AlgebraicGeometry.Descent.Gluing`.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry Module.Grassmannian

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) {n : ℕ} (q : Fin n → ℕ)

/-- Flags of quotient ranks `q` on all affine opens, compatible with restriction. -/
@[ext]
structure CompatibleFlags where
  /-- The flag in the module of sections over `U`. -/
  flag (U : X.affineOpens) : GrassmannianFlag Γ(X, U.val) Γ(E, U.val) q
  /-- At each step, restriction to a smaller affine open generates the kernel there. -/
  isCompatibleFlagStep (i : Fin n) : E.IsCompatibleFlagStep fun U ↦ (flag U).val i

variable {E q} (N : E.CompatibleFlags q)

namespace CompatibleFlags

private def chart (U : X.affineOpens) : Spec Γ(X, U.val) ⟶ E.flagBundleChart q U :=
  (flagSchemeHomEquiv.symm ((N.flag U).baseChange Γ(X, U.val))).left

@[reassoc]
private theorem chart_toSpec (U : X.affineOpens) :
    N.chart U ≫ (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom = 𝟙 _ := by
  rw [chart, Over.w]
  simp only [Over.mk_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, CommRingCat.of_carrier,
    Spec.map_id]

variable [E.IsQuasicoherent]

private theorem chart_flagBundleChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    N.chart V ≫ E.flagBundleChartMap q h =
      Spec.map (X.presheaf.map (homOfLE h).op) ≫ N.chart U := by
  apply flagScheme_hom_ext
  · simp [chart_toSpec, chart_toSpec_assoc]
  intro i
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hA := DFunLike.congr_fun (algebraMap_restrictionAlgebra h)
  have hf := E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h hA
  -- Identify the two kernels after extension of scalars to the smaller open.
  have he := (hf.grassmannianEquiv_self_baseChange_eq_baseChange_iff _ _).mpr
    ((N.isCompatibleFlagStep i).eq_span h hA)
  rw [Category.assoc, flagBundleChartMap_flagSchemeπ, Category.assoc, grassmannianChartMap_eq]
  simp only [chart, flagSchemeHomEquiv_symm_apply_π_assoc, flagSchemeHomEquiv_symm_apply_π,
    GrassmannianFlag.baseChange_val, IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom]
  -- Precomposition by the restriction map on spectra implements this base change.
  rw [he, ← map_baseChange (Algebra.ofId Γ(X, U.val) Γ(X, V.val)), toSchemeHom_map]
  simp only [Algebra.toRingHom_ofId, algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]

private theorem trans_isoSpec_hom_chart_flagBundleι {V U : X.affineOpens} (h : V ⟶ U) :
    X.directedAffineCover.trans h ≫ U.property.isoSpec.hom ≫ N.chart U ≫ E.flagBundleι q U =
      V.property.isoSpec.hom ≫ N.chart V ≫ E.flagBundleι q V := by
  have hmap : X.directedAffineCover.trans h = X.homOfLE (leOfHom h) :=
    (congrArg (fun f : V ⟶ U ↦ X.directedAffineCover.trans f) (homOfLE_leOfHom h)).symm.trans
      (Scheme.directedAffineCover_trans (leOfHom h))
  rw [hmap, ← E.flagBundleChartMap_flagBundleι q (leOfHom h), ← Category.assoc (N.chart V),
    chart_flagBundleChartMap, Category.assoc]
  rw [U.property.isoSpec_hom, V.property.isoSpec_hom]
  exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc V.val U.val (leOfHom h) _).symm

private theorem isoSpec_hom_chart_flagBundleι_toBase (U : X.affineOpens) :
    (U.property.isoSpec.hom ≫ N.chart U ≫ E.flagBundleι q U) ≫ E.flagBundleToBase q =
      U.val.ι := by
  simp only [Category.assoc, flagBundleι_toBase, chart_toSpec_assoc,
    U.property.isoSpec_hom_fromSpec]

-- Supply the instances for the cover of X explicitly. In the slice the source is
-- (Over.mk (𝟙 X)).left, which hides this cover from instance synthesis.
private def glue : Over.mk (𝟙 X) ⟶ Over.mk (E.flagBundleToBase q) :=
  @Scheme.OpenCover.glueMorphismsOverOfLocallyDirected X (Over.mk (𝟙 X))
    X.directedAffineCover (inferInstanceAs (Category X.directedAffineCover.I₀))
    (inferInstanceAs X.directedAffineCover.LocallyDirected) (Over.mk (E.flagBundleToBase q))
    (fun U : X.affineOpens ↦ U.property.isoSpec.hom ≫ N.chart U ≫ E.flagBundleι q U)
    N.trans_isoSpec_hom_chart_flagBundleι
    (fun U ↦ (N.isoSpec_hom_chart_flagBundleι_toBase U).trans
      ((Scheme.directedAffineCover_f X U).symm.trans (Category.comp_id _).symm))

private theorem fromSpec_glue_left (U : X.affineOpens) :
    U.property.fromSpec ≫ N.glue.left = N.chart U ≫ E.flagBundleι q U := by
  have hu : U.val.ι ≫ N.glue.left = U.property.isoSpec.hom ≫ N.chart U ≫ E.flagBundleι q U := by
    rw [← Scheme.directedAffineCover_f X U, glue]
    exact @Scheme.OpenCover.map_glueMorphismsOverOfLocallyDirected_left X (Over.mk (𝟙 X))
      X.directedAffineCover (inferInstanceAs (Category X.directedAffineCover.I₀))
      (inferInstanceAs X.directedAffineCover.LocallyDirected)
      (Over.mk (E.flagBundleToBase q)) _ _ _ U
  rw [← U.property.isoSpec_inv_ι, Category.assoc, hu, Iso.inv_hom_id_assoc]

end CompatibleFlags

variable [E.IsQuasicoherent]

variable (E q) in
/-- Sections of the flag bundle correspond to compatible flags on the affine opens. -/
def flagBundleSectionEquiv :
    (Over.mk (𝟙 X) ⟶ Over.mk (E.flagBundleToBase q)) ≃ E.CompatibleFlags q where
  toFun x := ⟨x.left.sectionsFlag (Over.w x),
    fun i _ _ h ↦ x.left.toSubmodule_sectionsFlag_eq_span (Over.w x) h i⟩
  invFun N := N.glue
  left_inv x := by
    ext1
    dsimp only
    refine Scheme.hom_ext_of_fromSpec fun U ↦ ?_
    rw [CompatibleFlags.fromSpec_glue_left]
    simp only [CompatibleFlags.chart,
      Hom.flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleι]
  right_inv N := by
    apply CompatibleFlags.ext
    funext U
    dsimp only
    apply Eq.symm
    rw [Hom.eq_sectionsFlag_iff, CompatibleFlags.fromSpec_glue_left, CompatibleFlags.chart]

/-- The forward map evaluates a section on each affine open. -/
@[simp]
theorem flagBundleSectionEquiv_apply_flag (x : Over.mk (𝟙 X) ⟶ Over.mk (E.flagBundleToBase q))
    (U : X.affineOpens) :
    (E.flagBundleSectionEquiv q x).flag U = x.left.sectionsFlag (Over.w x) U :=
  (rfl)

/-- Reading off the affine flag of the glued section recovers the prescribed flag. -/
@[simp]
theorem sectionsFlag_flagBundleSectionEquiv_symm_apply (U : X.affineOpens) :
    ((E.flagBundleSectionEquiv q).symm N).left.sectionsFlag
        (Over.w ((E.flagBundleSectionEquiv q).symm N)) U = N.flag U := by
  rw [← flagBundleSectionEquiv_apply_flag, Equiv.apply_symm_apply]

/-- The glued section restricts to the map classifying the given flag on `U`, followed by
the inclusion of the chart in the flag bundle. -/
@[reassoc (attr := simp)]
theorem fromSpec_flagBundleSectionEquiv_symm_apply (U : X.affineOpens) :
    U.property.fromSpec ≫ ((E.flagBundleSectionEquiv q).symm N).left =
      (flagSchemeHomEquiv.symm ((N.flag U).baseChange Γ(X, U.val))).left ≫ E.flagBundleι q U := by
  rw [← sectionsFlag_flagBundleSectionEquiv_symm_apply N U,
    Hom.flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleι]

-- Simplify this composite before the chart formula introduces the identity algebra map.
-- Simplifying that map first changes the source of the affine point in the over category.
/-- On each affine open the `i`th projection of the glued section classifies the `i`th
Grassmannian quotient of the given flag. -/
@[reassoc (attr := simp↓)]
theorem fromSpec_flagBundleSectionEquiv_symm_apply_flagBundleπ (U : X.affineOpens) (i : Fin n) :
    U.property.fromSpec ≫ ((E.flagBundleSectionEquiv q).symm N).left ≫ E.flagBundleπ q i =
      toSchemeHom (((N.flag U).val i).baseChange Γ(X, U.val)) ≫ E.grassmannianι (q i) U := by
  rw [← sectionsFlag_flagBundleSectionEquiv_symm_apply N U]
  exact (Hom.toSchemeHom_baseChange_sectionsFlag_grassmannianι _ (Over.w _) U i).symm

/-- The `i`th kernel of a section of the flag bundle, as a quasi-coherent submodule of `E`. -/
abbrev _root_.AlgebraicGeometry.Scheme.Hom.flagKernelData (F : X ⟶ E.flagBundle q)
    (hF : F ≫ E.flagBundleToBase q = 𝟙 X) (i : Fin n) : E.AffineSubmoduleData :=
  E.flagStepData (fun U ↦ (F.sectionsFlag hF U).val i)
    fun _ _ h ↦ F.toSubmodule_sectionsFlag_eq_span hF h i

end AlgebraicGeometry.Scheme.Modules
