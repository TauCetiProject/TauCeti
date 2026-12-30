/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.ZeroAtInfty

/-!
# Associativity in product coordinates for function algebras

Under the product-coordinate equivalences for algebras of continuous functions vanishing at
infinity, the minimal tensor associator corresponds to reindexing along the product associator.
-/

public section

open scoped TensorProduct ZeroAtInfty
open ZeroAtInftyContinuousMap

namespace TauCeti.MinTensorProduct

variable (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [T2Space X] [T2Space Y]

/-- The minimal tensor associator of three function algebras is reindexing by the product
homeomorphism `(X × Y) × Z ≃ₜ X × (Y × Z)` in product coordinates. -/
theorem zeroAtInftyProdCoeffEquiv_assoc :
    (congrLeftStarAlgEquiv ℂ ℂ (Homeomorph.prodAssoc X Y Z)).toNonUnitalStarAlgHom.comp
      ((zeroAtInftyProdCoeffEquiv (X × Y) Z ℂ).toNonUnitalStarAlgHom.comp
        (map (zeroAtInftyProdCoeffEquiv X Y ℂ).toNonUnitalStarAlgHom (.id ℂ C₀(Z, ℂ)))) =
    (zeroAtInftyProdCoeffEquiv X (Y × Z) ℂ).toNonUnitalStarAlgHom.comp
      ((map (.id ℂ C₀(X, ℂ)) (zeroAtInftyProdCoeffEquiv Y Z ℂ).toNonUnitalStarAlgHom).comp
        (assoc C₀(X, ℂ) C₀(Y, ℂ) C₀(Z, ℂ)).toNonUnitalStarAlgHom) := by
  apply CStarTensorProduct.starAlgHom_ext_threefold minCStarTensorNorm_tmul_le
  intro f g h
  ext ⟨x, y, z⟩
  simp [Homeomorph.prodAssoc, mul_assoc]

end TauCeti.MinTensorProduct
