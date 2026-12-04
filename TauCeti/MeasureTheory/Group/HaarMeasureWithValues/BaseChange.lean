/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.CoefficientChange
public import TauCeti.Topology.LocallyConstant.CompactSupport.ScalarRight

/-!
# Base change for Hecke algebras

Let `B` be a commutative `A`-algebra and `μ` an `A`-valued Haar measure on a Hausdorff topological
group `G`, with `B`-valued image `μ_B = μ.map (algebraMap A B)`. Base change of test functions,
`B ⊗[A] C_c^∞(G, A) ≅ C_c^∞(G, B)` (`LocallyConstant.compactlySupported.scalarRight`), identifies

`B ⊗[A] H(G, A) ≅ H(G, B)`, `b ⊗ f ↦ b • (algebraMap A B ∘ f)`

as `B`-modules (`TauCeti.HeckeAlgebra.baseChangeLinearEquiv`), and the map is multiplicative for
the tensor product of non-unital algebras on the left and convolution against `μ_B` on the right
(`TauCeti.HeckeAlgebra.baseChangeLinearEquiv_mul`), since change of coefficients commutes with
convolution (`TauCeti.HaarMeasureWithValues.convolution_map_map`). Together these give the ring
isomorphism `TauCeti.HeckeAlgebra.baseChangeRingEquiv`.

## Main definitions and results

* `TauCeti.HeckeAlgebra.baseChangeLinearEquiv`: `B ⊗[A] H(G, A) ≃ₗ[B] H(G, B)`.
* `TauCeti.HeckeAlgebra.baseChangeLinearEquiv_tmul`: it sends `b ⊗ f` to `b • mapCoeff f`.
* `TauCeti.HeckeAlgebra.baseChangeLinearEquiv_symm_mapCoeff`: its inverse sends `mapCoeff f` to
  `1 ⊗ f`.
* `TauCeti.HeckeAlgebra.baseChangeLinearEquiv_mul`: it is multiplicative.
* `TauCeti.HeckeAlgebra.baseChangeRingEquiv`: `B ⊗[A] H(G, A) ≃+* H(G, B)`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, pp. 11–12.
-/

public section

open LocallyConstant TensorProduct

namespace TauCeti.HeckeAlgebra

variable {A B G : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B] [TopologicalSpace G]
  [Group G] [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)

/-- **Base change for Hecke algebras**: `B ⊗[A] H(G, A) ≃ H(G, B)` as `B`-modules, sending `b ⊗ f`
to `b • (algebraMap A B ∘ f)`, where `H(G, B)` is the Hecke algebra of the `B`-valued Haar measure
`μ.map (algebraMap A B)`. -/
noncomputable def baseChangeLinearEquiv :
    B ⊗[A] HeckeAlgebra μ ≃ₗ[B] HeckeAlgebra (μ.map (algebraMap A B : A →+ B)) :=
  AlgebraTensorModule.congr (LinearEquiv.refl B B) (linearEquiv μ) ≪≫ₗ
    compactlySupported.scalarRight A B B G ≪≫ₗ (linearEquiv _).symm

/-- `baseChangeLinearEquiv` sends `b ⊗ f` to `b • mapCoeff f`. -/
@[simp]
theorem baseChangeLinearEquiv_tmul (b : B) (f : HeckeAlgebra μ) :
    baseChangeLinearEquiv μ (b ⊗ₜ f) = b • mapCoeff (algebraMap A B) μ f := by
  ext x
  simp [baseChangeLinearEquiv, Algebra.smul_def, mul_comm]

/-- The inverse of `baseChangeLinearEquiv` sends `mapCoeff f` to `1 ⊗ f`. -/
@[simp]
theorem baseChangeLinearEquiv_symm_mapCoeff (f : HeckeAlgebra μ) :
    (baseChangeLinearEquiv μ).symm (mapCoeff (algebraMap A B) μ f) = (1 : B) ⊗ₜ f := by
  rw [LinearEquiv.symm_apply_eq, baseChangeLinearEquiv_tmul, one_smul]

/-- **Base change for Hecke algebras is multiplicative**: on `B ⊗[A] H(G, A)` with the product of
the tensor product of non-unital algebras, and on `H(G, B)` with convolution. -/
theorem baseChangeLinearEquiv_mul (x y : B ⊗[A] HeckeAlgebra μ) :
    baseChangeLinearEquiv μ (x * y) = baseChangeLinearEquiv μ x * baseChangeLinearEquiv μ y := by
  induction x using TensorProduct.inductionOn with
  | tmul b f =>
    induction y using TensorProduct.inductionOn with
    | tmul b' f' => simp [map_mul, smul_mul_smul_comm]
    | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]

/-- **Base change for Hecke algebras**, as a ring isomorphism `B ⊗[A] H(G, A) ≃+* H(G, B)`. -/
noncomputable def baseChangeRingEquiv :
    B ⊗[A] HeckeAlgebra μ ≃+* HeckeAlgebra (μ.map (algebraMap A B : A →+ B)) where
  __ := baseChangeLinearEquiv μ
  map_mul' := baseChangeLinearEquiv_mul μ

@[simp]
theorem baseChangeRingEquiv_apply (x : B ⊗[A] HeckeAlgebra μ) :
    baseChangeRingEquiv μ x = baseChangeLinearEquiv μ x :=
  (rfl)

/-- The inverse of `baseChangeRingEquiv` is the inverse of `baseChangeLinearEquiv`. -/
@[simp]
theorem baseChangeRingEquiv_symm_apply (x : HeckeAlgebra (μ.map (algebraMap A B : A →+ B))) :
    (baseChangeRingEquiv μ).symm x = (baseChangeLinearEquiv μ).symm x :=
  (rfl)

end TauCeti.HeckeAlgebra
