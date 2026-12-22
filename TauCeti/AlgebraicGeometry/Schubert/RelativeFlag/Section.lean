/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Basic

/-!
# Affine kernels of a section of the flag bundle

Let `F` be a section of the flag bundle of a quasi-coherent sheaf `E` over a scheme `X`.
On an affine open `U`, `AlgebraicGeometry.Scheme.Hom.sectionsFlag` gives the unique flag in
`Γ(E, U)` whose classifying map followed by the chart inclusion is the restriction of `F`
(`AlgebraicGeometry.Scheme.Hom.eq_sectionsFlag_iff`). For affine opens `V ≤ U` each kernel
over `V` is the span of the restrictions of the corresponding kernel over `U`. Thus consecutive
kernels give compatible affine data for the successive quotients of the flag.

## Source

Adapted from `Grassmannians.Refinement.Section` in Richard Eager's unpublished Lean
formalization of Grassmannians.
-/

public section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry Module.Grassmannian

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {X : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {n : ℕ} {q : Fin n → ℕ}
  (F : X ⟶ E.flagBundle q) (hF : F ≫ E.flagBundleToBase q = 𝟙 X)

/-- The flag in the module of sections over an affine open `U` induced by a section `F`.
The kernels are weakly increasing, and the quotient at `i` has rank `q i`. -/
noncomputable def sectionsFlag (U : X.affineOpens) :
    GrassmannianFlag Γ(X, U.val) Γ(E, U.val) q :=
  let x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.val) Γ(X, U.val)))) ⟶
      flagScheme Γ(X, U.val) Γ(E, U.val) q :=
    Over.homMk ((E.isPullback_flagBundleι_fromSpec q U).lift (𝟙 _) (U.property.fromSpec ≫ F)
      (by simp [hF])) (by simp [Algebra.algebraMap_self])
  (GrassmannianFlag.baseChangeSelfEquiv q).symm (flagSchemeHomEquiv x)

-- Simplify the composite before simplification of the identity algebra map changes the
-- source of the affine point in the over category. The same applies to the chart comparison.
/-- Including the classifying map of the affine flag in the flag bundle recovers the
restriction of the section to `U`. -/
@[reassoc (attr := simp↓)]
theorem flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleι (U : X.affineOpens) :
    (flagSchemeHomEquiv.symm ((F.sectionsFlag hF U).baseChange Γ(X, U.val))).left ≫
      E.flagBundleι q U = U.property.fromSpec ≫ F := by
  simp only [sectionsFlag, GrassmannianFlag.baseChange_baseChangeSelfEquiv_symm,
    Equiv.symm_apply_apply, Over.homMk_left, IsPullback.lift_snd]

/-- A flag `G` on `U` is the one induced by `F` exactly when its classifying map
followed by the chart inclusion agrees with `F` over `U`. -/
theorem eq_sectionsFlag_iff (U : X.affineOpens) (G : GrassmannianFlag Γ(X, U.val) Γ(E, U.val) q) :
    G = F.sectionsFlag hF U ↔
      (flagSchemeHomEquiv.symm (G.baseChange Γ(X, U.val))).left ≫ E.flagBundleι q U =
        U.property.fromSpec ≫ F := by
  constructor
  · rintro rfl
    exact F.flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleι hF U
  intro h
  apply (GrassmannianFlag.baseChangeSelfEquiv q).injective
  apply flagSchemeHomEquiv.symm.injective
  ext1
  rw [← cancel_mono (E.flagBundleι q U)]
  simpa only [GrassmannianFlag.baseChangeSelfEquiv_apply,
    flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleι] using h

/-- The `i`th quotient of the affine flag classifies the restriction of the `i`th
Grassmannian projection of the section. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_baseChange_sectionsFlag_grassmannianι (U : X.affineOpens) (i : Fin n) :
    toSchemeHom (((F.sectionsFlag hF U).val i).baseChange Γ(X, U.val)) ≫
      E.grassmannianι (q i) U = U.property.fromSpec ≫ F ≫ E.flagBundleπ q i := by
  have H := F.flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleι_assoc
    hF U (E.flagBundleπ q i)
  rw [flagBundleι_flagBundleπ, flagSchemeHomEquiv_symm_apply_π_assoc,
    GrassmannianFlag.baseChange_val] at H
  exact H

variable {U V : X.affineOpens} (h : V.val ≤ U.val)

/-- Changing flag charts from `V` to `U` gives the classifying map over `U` precomposed
with the map on spectra induced by restriction of functions. -/
@[reassoc (attr := simp↓)]
theorem flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleChartMap :
    (flagSchemeHomEquiv.symm ((F.sectionsFlag hF V).baseChange Γ(X, V.val))).left ≫
      E.flagBundleChartMap q h = Spec.map (X.presheaf.map (homOfLE h).op) ≫
        (flagSchemeHomEquiv.symm ((F.sectionsFlag hF U).baseChange Γ(X, U.val))).left := by
  rw [← cancel_mono (E.flagBundleι q U), Category.assoc, flagBundleChartMap_flagBundleι,
    Category.assoc]
  simp [U.property.map_fromSpec_assoc V.property]

/-- For affine opens `V ≤ U`, the kernel over `V` is generated over `Γ(X, V)` by the
restrictions of sections of the kernel over `U`. -/
theorem toSubmodule_sectionsFlag_eq_span (i : Fin n) :
    ((F.sectionsFlag hF V).val i).toSubmodule = Submodule.span Γ(X, V.val)
      (E.presheaf.map (homOfLE h).op '' ((F.sectionsFlag hF U).val i).toSubmodule) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hA := DFunLike.congr_fun (algebraMap_restrictionAlgebra h)
  have hf := E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h hA
  -- Regard both points as maps to the flag scheme of Γ(E, U). The map on spectra
  -- induced by restriction of functions corresponds to the algebra map of Γ(X, V).
  have hres : CommRingCat.ofHom (Algebra.ofId Γ(X, U.val) Γ(X, V.val) :
      Γ(X, U.val) →+* Γ(X, V.val)) = X.presheaf.map (homOfLE h).op := by
    rw [Algebra.toRingHom_ofId, algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]
  have H := F.flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleChartMap hF h
  rw [flagBundleChartMap_eq, IsBaseChange.flagSchemeHomEquiv_symm_comp_flagSchemeHom, ← hres] at H
  have he := flagSchemeHomEquiv_apply_of_comp (Algebra.ofId Γ(X, U.val) Γ(X, V.val)) _ _ H.symm i
  -- Compare the two quotients in Γ(X, V) ⊗ Γ(E, U), then cancel scalar extension.
  simp only [Equiv.apply_symm_apply, IsBaseChange.flagEquiv_apply_coe,
    GrassmannianFlag.baseChange_val, map_baseChange] at he
  rw [← funext (sectionsRestrictionLinearMap_apply E h hA)]
  exact (hf.grassmannianEquiv_self_baseChange_eq_baseChange_iff _ _).mp he

end AlgebraicGeometry.Scheme.Hom
