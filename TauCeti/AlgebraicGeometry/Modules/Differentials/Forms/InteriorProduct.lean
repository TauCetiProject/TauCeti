/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.DeRham
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField.Basic
public import TauCeti.AlgebraicGeometry.Modules.KoszulComplex.Basic
import TauCeti.CategoryTheory.EqToHom

/-!
# The interior product of differential forms with a vector field

Let `X` be a scheme over a commutative ring `k`. A global vector field `D` on `X` corresponds to a
morphism `Ω_{X/k} ⟶ 𝒪_X`. Its Koszul differential is the interior product
`ι_D : Ωᵖ⁺¹_{X/k} ⟶ Ωᵖ_{X/k}`, a morphism of `𝒪_X`-modules.

## Main declarations

* `AlgebraicGeometry.Scheme.VectorField.interiorProduct`: the interior product `ι_D`; it satisfies
  `ι_D ∘ ι_D = 0` (`interiorProduct_comp_interiorProduct`).
* `interiorProduct_zero`, `interiorProduct_add` and `interiorProduct_smul_globalSection`: the
  interior product is linear in the vector field over the ring of global functions.
* `AlgebraicGeometry.Scheme.VectorField.interiorProduct_zero_comp_differentialFormsZeroIso_hom`: on
  `1`-forms, `ι_D` is the morphism `Ω_{X/k} ⟶ 𝒪_X` corresponding to `D`.
* `AlgebraicGeometry.Scheme.VectorField.interiorProduct_app_exteriorPowerSections`: on wedges of
  sections of `Ω_{X/k}` over any open, `ι_D` is the Koszul differential of the functional given by
  `D`, and `interiorProduct_app_exteriorPowerSections_mk_d` is its value on `dv₀ ∧ ⋯ ∧ dvₚ`.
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
@[reassoc (attr := simp)]
theorem interiorProduct_zero_comp_differentialFormsZeroIso_hom (D : X.VectorField k) :
    D.interiorProduct 0 ≫ (differentialFormsZeroIso k (X ↘ Spec (.of k))).hom =
      (differentialFormsOneIso k X).hom ≫ (X.relativeDifferentialsHomEquiv k _).symm D := by
  rw [interiorProduct_def, differentialFormsZeroIso_hom, differentialFormsOneIso_hom]
  exact eqToHom_conjugate_comp_eqToHom_comp (C := X.Modules) _ _
    (SheafOfModules.koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app (R := X.sheaf)
      ((X.relativeDifferentialsHomEquiv k _).symm D))

/-- The interior product with a vector field squares to zero. -/
@[reassoc (attr := simp)]
theorem interiorProduct_comp_interiorProduct (D : X.VectorField k) (p : ℕ) :
    D.interiorProduct (p + 1) ≫ D.interiorProduct p = 0 :=
  eqToHom_conjugate_comp_eq_zero (C := X.Modules) _ _ (differentialForms_def k X p)
    (SheafOfModules.koszulDifferential_comp_koszulDifferential (R := X.sheaf)
      ((X.relativeDifferentialsHomEquiv k _).symm D) p)

/-- On sections over any open `U`, in particular on wedges `m₀ ∧ ⋯ ∧ mₚ` of sections of `Ω_{X/k}`,
the interior product with `D` is the Koszul differential of the functional
`Γ(Ω_{X/k}, U) → Γ(X, U)` given by the morphism `Ω_{X/k} ⟶ 𝒪_X` corresponding to `D`. -/
theorem interiorProduct_app_exteriorPowerSections (D : X.VectorField k) (U : X.Opens) (p : ℕ)
    (x : ⋀[Γ(X, U)]^(p + 1) Γ(X.relativeDifferentials k, U)) :
    (D.interiorProduct p).app U ((eqToHom (differentialForms_def k X (p + 1)).symm).app U
        ((X.relativeDifferentials k).exteriorPowerSections U (p + 1) x)) =
      (eqToHom (differentialForms_def k X p).symm).app U
        ((X.relativeDifferentials k).exteriorPowerSections U p
          (koszulDifferential (SheafOfModules.sectionsFunctional (R := X.sheaf)
            ((X.relativeDifferentialsHomEquiv k _).symm D) (op U)) p x)) :=
  (Modules.eqToHom_comp_comp_eqToHom_app _ _ (differentialForms_def k X p).symm U _).trans
    (congrArg _ (Modules.koszulDifferential_app_exteriorPowerSections _ U p x))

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
  let f : Module.Dual Γ(X, U) Γ(X.relativeDifferentials k, U) :=
    SheafOfModules.sectionsFunctional (R := X.sheaf)
      ((X.relativeDifferentialsHomEquiv k _).symm D) (op U)
  have hf (a : Γ(X, U)) : f ((X.universalDerivation k).d (X := op U) a) = D.app U a :=
    (SheafOfModules.sectionsFunctional_apply (R := X.sheaf) _ (op U) _).trans
      ((X.relativeDifferentialsHomEquiv_symm_app_d k D a).trans (D.app_apply U a).symm)
  refine (D.interiorProduct_app_exteriorPowerSections U p _).trans ?_
  -- `ModuleCat.exteriorPower.mk` is `exteriorPower.ιMulti` for the bundled exterior power.
  refine (congrArg _ (congrArg _ (koszulDifferential_ιMulti f p _))).trans ?_
  refine (congrArg _ (map_sum _ _ _)).trans ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [hf]
  exact (congrArg _ (map_smul _ _ _)).trans (Modules.Hom.app_smul _ _ _)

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
      interiorProduct_app_exteriorPowerSections_mk_d, DeRham.elementary_def, map_smul, map_smul,
      koszulDifferential_ιMulti, map_sum]
    refine congrArg (c • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, differentialFormsSectionsEquiv_ιMulti,
      Derivation.liftKaehlerDifferential_comp_D]
    refine congrArg (fun m : Fin p → Γ(X.relativeDifferentials k, U.val) ↦
      _ • (eqToHom (differentialForms_def k X p).symm).app U.val
        ((X.relativeDifferentials k).exteriorPowerSections U.val p (ModuleCat.exteriorPower.mk m)))
      (funext fun j ↦ (relativeDifferentialsSectionsEquiv_D k X U _).symm)

private theorem hom_ext_forms {p : ℕ} {N : X.Modules}
    {f g : differentialForms k (X ↘ Spec (.of k)) p ⟶ N}
    (h : ∀ (U : X.affineOpens) (ω : DeRham.Forms k Γ(X, U) p),
      f.app U.val (differentialFormsSectionsEquiv k X U p ω) =
        g.app U.val (differentialFormsSectionsEquiv k X U p ω)) : f = g := by
  refine Modules.hom_ext_of_isAffineOpen fun U hU ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  obtain ⟨ω, rfl⟩ := (differentialFormsSectionsEquiv k X ⟨U, hU⟩ p).surjective x
  exact h ⟨U, hU⟩ ω

/-- Contraction with the zero vector field vanishes. -/
@[simp]
theorem interiorProduct_zero (p : ℕ) : (0 : X.VectorField k).interiorProduct p = 0 := by
  refine hom_ext_forms fun U ω ↦ ?_
  simp only [interiorProduct_app_differentialFormsSectionsEquiv, app_zero,
    ← KaehlerDifferential.linearMapEquivDerivation_symm_apply, ← koszulDifferentialₗ_apply,
    map_zero, LinearMap.zero_apply, Modules.Hom.zero_app, AddCommGrpCat.zero_apply]

/-- Contraction is additive in the vector field. -/
@[simp]
theorem interiorProduct_add (D E : X.VectorField k) (p : ℕ) :
    (D + E).interiorProduct p = D.interiorProduct p + E.interiorProduct p := by
  refine hom_ext_forms fun U ω ↦ ?_
  simp only [Modules.Hom.add_app, AddCommGrpCat.hom_add_apply,
    interiorProduct_app_differentialFormsSectionsEquiv, app_add,
    ← KaehlerDifferential.linearMapEquivDerivation_symm_apply, ← koszulDifferentialₗ_apply,
    map_add, LinearMap.add_apply]

/-- Scaling a vector field by a global function scales its contraction by the same function. -/
@[simp]
theorem interiorProduct_smul_globalSection (f : Γ(X, ⊤)) (D : X.VectorField k) (p : ℕ) :
    (f • D).interiorProduct p = D.interiorProduct p ≫ Modules.globalSectionsSmul _ f := by
  refine hom_ext_forms fun U ω ↦ ?_
  simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Modules.globalSectionsSmul_app_apply,
    interiorProduct_app_differentialFormsSectionsEquiv, app_smul_globalSection,
    ← KaehlerDifferential.linearMapEquivDerivation_symm_apply, ← koszulDifferentialₗ_apply,
    map_smul, LinearMap.smul_apply]
  rfl

end AlgebraicGeometry.Scheme.VectorField
