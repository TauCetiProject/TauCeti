/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.DeRham
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField
import TauCeti.CategoryTheory.EqToHom

/-!
# The interior product of differential forms with a vector field

Let `X` be a scheme over a commutative ring `k`. A global vector field `D` on `X` corresponds to a
morphism `Ω_{X/k} ⟶ 𝒪_X`. Its Koszul differential is the interior product
`ι_D : Ωᵖ⁺¹_{X/k} ⟶ Ωᵖ_{X/k}`, a morphism of `𝒪_X`-modules.

## Main declarations

* `AlgebraicGeometry.Scheme.VectorField.interiorProduct`: the interior product `ι_D`; it satisfies
  `ι_D ∘ ι_D = 0` (`interiorProduct_comp_interiorProduct`).
* `AlgebraicGeometry.Scheme.VectorField.interiorProduct_zero_comp_differentialFormsZeroIso_hom`: on
  `1`-forms, `ι_D` is the morphism `Ω_{X/k} ⟶ 𝒪_X` corresponding to `D`.
* `AlgebraicGeometry.Scheme.VectorField.interiorProduct_app_exteriorPowerSections_mk`: the value of
  `ι_D` on a wedge `m₀ ∧ ⋯ ∧ mₚ` of sections of `Ω_{X/k}` over any open, and
  `interiorProduct_app_exteriorPowerSections_mk_d` for a wedge `dv₀ ∧ ⋯ ∧ dvₚ`.
* `AlgebraicGeometry.Scheme.VectorField.interiorProduct_app_differentialFormsSectionsEquiv`: over an
  affine open `U`, `ι_D` is the contraction of algebraic forms with the derivation `D_U`.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.VectorField

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

attribute [local instance] algebraOfOver

/-- The interior product `ι_D : Ωᵖ⁺¹_{X/k} ⟶ Ωᵖ_{X/k}` with a vector field `D`: the Koszul
differential of the morphism `Ω_{X/k} ⟶ 𝒪_X` corresponding to `D`. -/
def interiorProduct (D : X.VectorField k) (p : ℕ) :
    differentialForms k (X ↘ Spec (.of k)) (p + 1) ⟶ differentialForms k (X ↘ Spec (.of k)) p :=
  eqToHom (differentialForms_def k X (p + 1)) ≫
    SheafOfModules.koszulDifferential (R := X.sheaf)
      ((X.relativeDifferentialsHomEquiv k _).symm D) p ≫
    eqToHom (differentialForms_def k X p).symm

/-- The interior product is the Koszul differential of the morphism `Ω_{X/k} ⟶ 𝒪_X` corresponding
to `D`, read through `differentialForms_def`. -/
theorem interiorProduct_def (D : X.VectorField k) (p : ℕ) :
    D.interiorProduct p = eqToHom (differentialForms_def k X (p + 1)) ≫
      SheafOfModules.koszulDifferential (R := X.sheaf)
        ((X.relativeDifferentialsHomEquiv k _).symm D) p ≫
      eqToHom (differentialForms_def k X p).symm :=
  (rfl)

/-- On `1`-forms, the interior product with `D` is the morphism `Ω_{X/k} ⟶ 𝒪_X` corresponding to
`D`. -/
@[reassoc]
theorem interiorProduct_zero_comp_differentialFormsZeroIso_hom (D : X.VectorField k) :
    D.interiorProduct 0 ≫ (differentialFormsZeroIso k (X ↘ Spec (.of k))).hom =
      (differentialFormsOneIso k X).hom ≫ (X.relativeDifferentialsHomEquiv k _).symm D := by
  rw [interiorProduct_def, differentialFormsZeroIso_hom, differentialFormsOneIso_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom (differentialForms_def k X 1) ≫ ·)
    (SheafOfModules.koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app (R := X.sheaf)
      ((X.relativeDifferentialsHomEquiv k _).symm D))

/-- The interior product with a vector field squares to zero. -/
@[reassoc (attr := simp)]
theorem interiorProduct_comp_interiorProduct (D : X.VectorField k) (p : ℕ) :
    D.interiorProduct (p + 1) ≫ D.interiorProduct p = 0 :=
  eqToHom_conjugate_comp_eq_zero (C := X.Modules) _ _ (differentialForms_def k X p)
    (SheafOfModules.koszulDifferential_comp_koszulDifferential (R := X.sheaf)
      ((X.relativeDifferentialsHomEquiv k _).symm D) p)

/-- On sections over any open, `ι_D (m₀ ∧ ⋯ ∧ mₚ)` is the sum over `i` of `(-1) ^ i φ(mᵢ)` times the
wedge of the `mⱼ` with `j ≠ i`, where `φ : Ω_{X/k} ⟶ 𝒪_X` is the morphism corresponding to `D`. -/
theorem interiorProduct_app_exteriorPowerSections_mk (D : X.VectorField k) (U : X.Opens) (p : ℕ)
    (m : Fin (p + 1) → Γ(X.relativeDifferentials k, U)) :
    (D.interiorProduct p).app U ((eqToHom (differentialForms_def k X (p + 1)).symm).app U
        ((X.relativeDifferentials k).exteriorPowerSections U (p + 1)
          (ModuleCat.exteriorPower.mk m))) =
      ∑ i : Fin (p + 1), ((-1 : Γ(X, U)) ^ (i : ℕ) *
          SheafOfModules.sectionsFunctional (R := X.sheaf)
            ((X.relativeDifferentialsHomEquiv k _).symm D) (op U) (m i)) •
        (eqToHom (differentialForms_def k X p).symm).app U
          ((X.relativeDifferentials k).exteriorPowerSections U p
            (ModuleCat.exteriorPower.mk (i.removeNth m))) := by
  let φ := (X.relativeDifferentialsHomEquiv k (SheafOfModules.unit X.ringCatSheaf)).symm D
  have h := SheafOfModules.koszulDifferential_val_app_mk (R := X.sheaf) φ p (op U) m
  -- `Hom.app` of a morphism of modules is `Hom.val.app` seen through the forgetful functor.
  have h' := (congrArg (Modules.Hom.app (X := X) (SheafOfModules.koszulDifferential φ p) U)
    ((X.relativeDifferentials k).exteriorPowerSections_mk U _)).trans (h.trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·)
        ((X.relativeDifferentials k).exteriorPowerSections_mk U _).symm))
  refine (Modules.eqToHom_conjugate_app _ (differentialForms_def k X p) _ U _).trans
    ((congrArg _ h').trans ?_)
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ Modules.Hom.app_smul _ _ _)

/-- On sections over any open, `ι_D (dv₀ ∧ ⋯ ∧ dvₚ)` is the sum over `i` of
`(-1) ^ i D(vᵢ)` times the wedge of the `dvⱼ` with `j ≠ i`. -/
-- `simp↓`: `exteriorPowerSections_mk` would otherwise rewrite the wedge first.
@[simp↓]
theorem interiorProduct_app_exteriorPowerSections_mk_d (D : X.VectorField k) (U : X.Opens) (p : ℕ)
    (v : Fin (p + 1) → Γ(X, U)) :
    (D.interiorProduct p).app U ((eqToHom (differentialForms_def k X (p + 1)).symm).app U
        ((X.relativeDifferentials k).exteriorPowerSections U (p + 1)
          (ModuleCat.exteriorPower.mk fun i ↦ (X.universalDerivation k).d (X := op U) (v i)))) =
      ∑ i : Fin (p + 1), ((-1 : Γ(X, U)) ^ (i : ℕ) * D.app U (v i)) •
        (eqToHom (differentialForms_def k X p).symm).app U
          ((X.relativeDifferentials k).exteriorPowerSections U p
            (ModuleCat.exteriorPower.mk fun j ↦
              (X.universalDerivation k).d (X := op U) (i.removeNth v j))) := by
  let φ := (X.relativeDifferentialsHomEquiv k (SheafOfModules.unit X.ringCatSheaf)).symm D
  refine (D.interiorProduct_app_exteriorPowerSections_mk U p _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine congrArg (fun a : Γ(X, U) ↦ ((-1 : Γ(X, U)) ^ (i : ℕ) * a) • _) ?_
  exact (SheafOfModules.sectionsFunctional_apply (R := X.sheaf) φ (op U) _).trans
    ((X.relativeDifferentialsHomEquiv_symm_app_d k D (v i)).trans (D.app_apply U (v i)).symm)

/-- Over an affine open `U`, the interior product with `D` is the contraction of algebraic
differential forms with the linear form on `Ω[Γ(X, U)⁄k]` induced by the derivation `D_U`. -/
@[simp]
theorem interiorProduct_app_differentialFormsSectionsEquiv (D : X.VectorField k)
    (U : X.affineOpens) (p : ℕ) (ω : DeRham.Forms k Γ(X, U) (p + 1)) :
    (D.interiorProduct p).app U.val (differentialFormsSectionsEquiv k X U (p + 1) ω) =
      differentialFormsSectionsEquiv k X U p
        (koszulDifferential (D.app U.val).liftKaehlerDifferential p ω) := by
  induction ω using DeRham.induction_elementary with
  | add ω₁ ω₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | elem c v =>
    rw [differentialFormsSectionsEquiv_elementary, Modules.Hom.app_smul,
      interiorProduct_app_exteriorPowerSections_mk_d, DeRham.elementary_def, map_smul, map_smul, koszulDifferential_ιMulti, map_sum]
    refine congrArg (c • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, differentialFormsSectionsEquiv_ιMulti,
      Derivation.liftKaehlerDifferential_comp_D]
    refine congrArg (fun m : Fin p → Γ(X.relativeDifferentials k, U.val) ↦
      _ • (eqToHom (differentialForms_def k X p).symm).app U.val
        ((X.relativeDifferentials k).exteriorPowerSections U.val p (ModuleCat.exteriorPower.mk m)))
      (funext fun j ↦ (relativeDifferentialsSectionsEquiv_D k X U _).symm)

end AlgebraicGeometry.Scheme.VectorField
