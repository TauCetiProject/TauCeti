/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Sections
public import TauCeti.RingTheory.Filtration.ReesModule.TensorProduct
public import TauCeti.RingTheory.Filtration.ReesModule.GradedModule

/-!
# The affine tensor comparison for the Rees sheaf

On an affine open `U`, tensor the map from the total Rees algebra of `I` to that of the unit
ideal with a module of sections. In polynomial coordinates the image is the direct sum of
the powers of the ideal of sections acting on the module. This is the algebra calculation
needed to decompose the pushforward of the Rees sheaf in the proof of formal functions
(Stacks Project, Lemma 30.20.1, Tag 02O8).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry TensorProduct PolynomialModule DirectSum

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U)

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra
local notation "J₀" => (⊤ : X.IdealSheafData)

/-- The comparison on sections of the total Rees algebras tensored with the given module. -/
def reesTensorComparison (U : X.Opens) (M : Type*) [AddCommMonoid M]
    [Module Γ(X, U) M] :
    (Γ(((total).obj I.reesAlgebra).obj.X, U)) ⊗[Γ(X, U)] M →ₗ[Γ(X, U)]
      (Γ(((total).obj (J₀).reesAlgebra).obj.X, U)) ⊗[Γ(X, U)] M :=
  (((total).map (reesAlgebraHomOfLE (I := I) le_top)).hom.hom.hom.appₗ U).rTensor M

variable (M : Type*) [AddCommMonoid M] [Module Γ(X, U) M] in
@[simp]
theorem reesTensorComparison_tmul (x : Γ(((total).obj I.reesAlgebra).obj.X, U)) (m : M) :
    I.reesTensorComparison U M (x ⊗ₜ m) =
      (((total).map (reesAlgebraHomOfLE (I := I) le_top)).hom.hom.hom.app U x)
        ⊗ₜ[Γ(X, U)] m := by
  erw [reesTensorComparison, LinearMap.rTensor_tmul, Modules.Hom.appₗ_apply]
  rfl

variable (M : Type*) [AddCommGroup M] [Module Γ(X, U) M]

/-- Polynomial coordinates for the affine tensor product for the unit ideal. -/
def reesTopTensorEquiv :
    (Γ(((total).obj (J₀).reesAlgebra).obj.X, U)) ⊗[Γ(X, U)] M ≃ₗ[Γ(X, U)]
      PolynomialModule Γ(X, U) M :=
  let e := (J₀).reesAlgebraTotalSectionsEquiv hU
  let v := (_root_.reesAlgebra ((J₀).ideal ⟨U, hU⟩)).val
  let ev := LinearEquiv.ofBijective v.toLinearMap
    ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, by
      simp [ideal_top, mem_reesAlgebra_iff, Ideal.top_pow]⟩, rfl⟩⟩
  let w : Γ(((total).obj (J₀).reesAlgebra).obj.X, U) ≃ₗ[Γ(X, U)] Polynomial Γ(X, U) :=
    (LinearEquiv.ofBijective e.toAlgHom.toLinearMap e.bijective).trans ev
  (w.rTensor M).trans
    ((polynomialTensorProductLEquivPolynomialModule Γ(X, U) M).restrictScalars Γ(X, U))

@[simp]
theorem reesTopTensorEquiv_tmul (x : Γ(((total).obj (J₀).reesAlgebra).obj.X, U)) (m : M) :
    reesTopTensorEquiv hU M (x ⊗ₜ m) =
      ((J₀).reesAlgebraTotalSectionsEquiv hU x : Polynomial Γ(X, U)) •
        single Γ(X, U) 0 m := by
  simp [reesTopTensorEquiv]

/-- In polynomial coordinates the image of the tensor comparison is the Rees module of
the adic filtration by the ideal of sections. -/
theorem map_range_reesTensorComparison :
    (LinearMap.range (I.reesTensorComparison U M)).map (reesTopTensorEquiv hU M).toLinearMap =
      ((I.ideal ⟨U, hU⟩).stableFiltration (⊤ : Submodule Γ(X, U) M)).submodule.restrictScalars
        Γ(X, U) := by
  let e := I.reesAlgebraTotalSectionsEquiv hU
  let w : Γ(((total).obj I.reesAlgebra).obj.X, U) ≃ₗ[Γ(X, U)]
      _root_.reesAlgebra (I.ideal ⟨U, hU⟩) :=
    LinearEquiv.ofBijective e.toAlgHom.toLinearMap e.bijective
  let p := (polynomialTensorProductLEquivPolynomialModule Γ(X, U) M).restrictScalars Γ(X, U)
  let v := (_root_.reesAlgebra (I.ideal ⟨U, hU⟩)).val.toLinearMap.rTensor M
  have h : (reesTopTensorEquiv hU M).toLinearMap ∘ₗ I.reesTensorComparison U M =
      (p.toLinearMap ∘ₗ v) ∘ₗ (w.rTensor M).toLinearMap := by
    apply TensorProduct.ext'
    intro x m
    erw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reesTensorComparison_tmul,
      reesTopTensorEquiv_tmul, coe_reesAlgebraTotalSectionsEquiv_homOfLE]
    simp [w, e, p, v]
  rw [← LinearMap.range_comp, h, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearMap.range_comp]
  exact (I.ideal ⟨U, hU⟩).map_range_rTensor_reesAlgebra_val M

/-- The image of the affine tensor comparison decomposes as the direct sum of the powers
of the ideal of sections acting on the module. -/
def rangeReesTensorComparisonEquiv :
    LinearMap.range (I.reesTensorComparison U M) ≃ₗ[Γ(X, U)]
      ⨁ n : ℕ, ↥((I.ideal ⟨U, hU⟩) ^ n • (⊤ : Submodule Γ(X, U) M)) :=
  let F := (I.ideal ⟨U, hU⟩).stableFiltration (⊤ : Submodule Γ(X, U) M)
  ((reesTopTensorEquiv hU M).ofSubmodules _ _ (I.map_range_reesTensorComparison hU M)).trans
    ((F.submodule.restrictScalarsEquiv Γ(X, U)).restrictScalars Γ(X, U) ≪≫ₗ
      F.directSumEquivSubmodule.symm)

/-- Projection to a homogeneous summand reads off the corresponding polynomial coefficient. -/
@[simp]
theorem rangeReesTensorComparisonEquiv_apply
    (x : LinearMap.range (I.reesTensorComparison U M)) (n : ℕ) :
    (I.rangeReesTensorComparisonEquiv hU M x n : M) =
      (reesTopTensorEquiv hU M x.val).coeff n := by
  erw [rangeReesTensorComparisonEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Ideal.Filtration.directSumEquivSubmodule_symm_apply, Ideal.Filtration.coe_submoduleCoeff,
    LinearEquiv.restrictScalars_apply]
  -- Restricting scalars keeps the underlying polynomial.
  exact congrArg (fun f : PolynomialModule Γ(X, U) M ↦ f.coeff n)
    (LinearEquiv.ofSubmodules_apply _ (I.map_range_reesTensorComparison hU M) x)

/-- For a pure tensor in the comparison, each component is the action of the corresponding
coefficient of the Rees algebra section. -/
@[simp↓]
theorem rangeReesTensorComparisonEquiv_rangeRestrict_tmul
    (x : Γ(((total).obj I.reesAlgebra).obj.X, U)) (m : M) (n : ℕ) :
    (I.rangeReesTensorComparisonEquiv hU M
      ((I.reesTensorComparison U M).rangeRestrict (x ⊗ₜ m)) n : M) =
        (I.reesAlgebraTotalSectionsEquiv hU x : Polynomial Γ(X, U)).coeff n • m := by
  erw [rangeReesTensorComparisonEquiv_apply, LinearMap.rangeRestrict, LinearMap.codRestrict_apply,
    reesTensorComparison_tmul, reesTopTensorEquiv_tmul,
    coe_reesAlgebraTotalSectionsEquiv_homOfLE, smul_single_apply]
  simp

/-- The inverse identification sends a homogeneous summand to its monomial in polynomial
coordinates. -/
@[simp]
theorem reesTopTensorEquiv_rangeReesTensorComparisonEquiv_symm_lof (n : ℕ)
    (m : ↥((I.ideal ⟨U, hU⟩) ^ n • (⊤ : Submodule Γ(X, U) M))) :
    reesTopTensorEquiv hU M ((I.rangeReesTensorComparisonEquiv hU M).symm
      (lof Γ(X, U) ℕ (fun i ↦ ↥((I.ideal ⟨U, hU⟩) ^ i • (⊤ : Submodule Γ(X, U) M))) n m)).val =
        single Γ(X, U) n (m : M) := by
  ext k
  rw [← rangeReesTensorComparisonEquiv_apply, LinearEquiv.apply_symm_apply]
  by_cases h : n = k
  · subst k
    simp
  · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), h]

end

end AlgebraicGeometry.Scheme.IdealSheafData
