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

namespace AlgebraicGeometry

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U)

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra
local notation "J₀" => (⊤ : X.IdealSheafData)

namespace Scheme.IdealSheafData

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

end Scheme.IdealSheafData

variable (M : Type*) [AddCommGroup M] [Module Γ(X, U) M]

/-- Polynomial coordinates for the affine tensor product for the unit ideal. -/
def IsAffineOpen.reesTopTensorEquiv :
    (Γ(((total).obj (J₀).reesAlgebra).obj.X, U)) ⊗[Γ(X, U)] M ≃ₗ[Γ(X, U)]
      PolynomialModule Γ(X, U) M :=
  let e := (J₀).reesAlgebraTotalSectionsEquiv hU
  let S := _root_.reesAlgebra ((J₀).ideal ⟨U, hU⟩)
  let ev := LinearEquiv.ofTop S.toSubmodule (by
    ext p
    simp [S, Subalgebra.mem_toSubmodule, Scheme.IdealSheafData.ideal_top, mem_reesAlgebra_iff,
      Ideal.top_pow])
  let w : Γ(((total).obj (J₀).reesAlgebra).obj.X, U) ≃ₗ[Γ(X, U)] Polynomial Γ(X, U) :=
    (@AlgEquiv.toLinearEquiv _ _ _ _ _ _
      (inferInstance : Module Γ(X, U) Γ(((total).obj (J₀).reesAlgebra).obj.X, U)) _ e).trans ev
  (w.rTensor M).trans
    ((polynomialTensorProductLEquivPolynomialModule Γ(X, U) M).restrictScalars Γ(X, U))

@[simp]
theorem IsAffineOpen.reesTopTensorEquiv_tmul
    (x : Γ(((total).obj (J₀).reesAlgebra).obj.X, U)) (m : M) :
    hU.reesTopTensorEquiv M (x ⊗ₜ m) =
      ((J₀).reesAlgebraTotalSectionsEquiv hU x : Polynomial Γ(X, U)) •
        single Γ(X, U) 0 m := by
  simp only [IsAffineOpen.reesTopTensorEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply]
  conv_lhs =>
    arg 2
    apply LinearEquiv.rTensor_tmul
  erw [LinearEquiv.trans_apply, LinearEquiv.ofTop_apply,
    polynomialTensorProductLEquivPolynomialModule_tmul]
  rfl

namespace Scheme.IdealSheafData

/-- In polynomial coordinates the image of the tensor comparison is the Rees module of
the adic filtration by the ideal of sections. -/
theorem map_range_reesTensorComparison :
    (LinearMap.range (I.reesTensorComparison U M)).map (hU.reesTopTensorEquiv M).toLinearMap =
      ((I.ideal ⟨U, hU⟩).stableFiltration (⊤ : Submodule Γ(X, U) M)).submodule.restrictScalars
        Γ(X, U) := by
  let e := I.reesAlgebraTotalSectionsEquiv hU
  let w : Γ(((total).obj I.reesAlgebra).obj.X, U) ≃ₗ[Γ(X, U)]
      _root_.reesAlgebra (I.ideal ⟨U, hU⟩) :=
    @AlgEquiv.toLinearEquiv _ _ _ _ _ _
      (inferInstance : Module Γ(X, U) Γ(((total).obj I.reesAlgebra).obj.X, U)) _ e
  let p := (polynomialTensorProductLEquivPolynomialModule Γ(X, U) M).restrictScalars Γ(X, U)
  let v := (_root_.reesAlgebra (I.ideal ⟨U, hU⟩)).val.toLinearMap.rTensor M
  have h : (hU.reesTopTensorEquiv M).toLinearMap ∘ₗ I.reesTensorComparison U M =
      (p.toLinearMap ∘ₗ v) ∘ₗ (w.rTensor M).toLinearMap := by
    apply TensorProduct.ext'
    intro x m
    erw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reesTensorComparison_tmul,
      IsAffineOpen.reesTopTensorEquiv_tmul, coe_reesAlgebraTotalSectionsEquiv_homOfLE]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.rTensor_tmul,
      v, LinearMap.rTensor_tmul, p, LinearEquiv.restrictScalars_apply,
      polynomialTensorProductLEquivPolynomialModule_tmul]
    rfl
  rw [← LinearMap.range_comp, h, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearMap.range_comp]
  exact (I.ideal ⟨U, hU⟩).map_range_rTensor_reesAlgebra_val M

/-- The image of the affine tensor comparison decomposes as the direct sum of the powers
of the ideal of sections acting on the module. -/
def rangeReesTensorComparisonEquiv :
    LinearMap.range (I.reesTensorComparison U M) ≃ₗ[Γ(X, U)]
      ⨁ n : ℕ, ↥((I.ideal ⟨U, hU⟩) ^ n • (⊤ : Submodule Γ(X, U) M)) :=
  let F := (I.ideal ⟨U, hU⟩).stableFiltration (⊤ : Submodule Γ(X, U) M)
  ((hU.reesTopTensorEquiv M).ofSubmodules _ _ (I.map_range_reesTensorComparison hU M)).trans
    ((F.submodule.restrictScalarsEquiv Γ(X, U)).restrictScalars Γ(X, U) ≪≫ₗ
      F.directSumEquivSubmodule.symm)

/-- Projection to a homogeneous summand reads off the corresponding polynomial coefficient. -/
@[simp]
theorem rangeReesTensorComparisonEquiv_apply
    (x : LinearMap.range (I.reesTensorComparison U M)) (n : ℕ) :
    (I.rangeReesTensorComparisonEquiv hU M x n : M) =
      (hU.reesTopTensorEquiv M x.val).coeff n := by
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
    reesTensorComparison_tmul, IsAffineOpen.reesTopTensorEquiv_tmul,
    coe_reesAlgebraTotalSectionsEquiv_homOfLE, smul_single_apply]
  simp

/-- The inverse identification sends a homogeneous summand to its monomial in polynomial
coordinates. -/
@[simp]
theorem reesTopTensorEquiv_rangeReesTensorComparisonEquiv_symm_lof (n : ℕ)
    (m : ↥((I.ideal ⟨U, hU⟩) ^ n • (⊤ : Submodule Γ(X, U) M))) :
    hU.reesTopTensorEquiv M ((I.rangeReesTensorComparisonEquiv hU M).symm
      (lof Γ(X, U) ℕ (fun i ↦ ↥((I.ideal ⟨U, hU⟩) ^ i • (⊤ : Submodule Γ(X, U) M))) n m)).val =
        single Γ(X, U) n (m : M) := by
  ext k
  rw [← rangeReesTensorComparisonEquiv_apply, LinearEquiv.apply_symm_apply]
  by_cases h : n = k
  · subst k
    simp
  · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), h]

end Scheme.IdealSheafData

end

end AlgebraicGeometry
