/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ExternalProduct
public import TauCeti.Analysis.Matrix.ProjectionKZero.Basic

/-!
# The external product on `K₀(ℂ)` is multiplication of integers

Under the rank isomorphism `K₀(ℂ) ≃ ℤ` and the identification `ℂ ⊗min ℂ ≃ ℂ`, the external product
`K₀(ℂ) × K₀(ℂ) → K₀(ℂ ⊗min ℂ)` is multiplication of integers.
-/

public section

namespace TauCeti

/-- The rank of the external product of two classes in `K₀(ℂ)` is the product of their ranks. -/
theorem rankAddEquiv_externalProduct (x y : UnitizationKZero ℂ ℂ) :
    ProjectionKZero.rankAddEquiv ℂ (UnitizationKZero.unitalEquiv ℂ ℂ
      (UnitizationKZero.map (MinTensorProduct.lidStarAlgEquiv ℂ).toNonUnitalStarAlgHom
        (UnitizationKZero.externalProduct ℂ ℂ x y))) =
      ProjectionKZero.rankAddEquiv ℂ (UnitizationKZero.unitalEquiv ℂ ℂ x) *
        ProjectionKZero.rankAddEquiv ℂ (UnitizationKZero.unitalEquiv ℂ ℂ y) := by
  let r : UnitizationKZero ℂ ℂ ≃+ ℤ :=
    (UnitizationKZero.unitalEquiv ℂ ℂ).trans (ProjectionKZero.rankAddEquiv ℂ)
  have h : r (UnitizationKZero.projectionClass ℂ (.one ℂ)) = 1 := by
    rw [AddEquiv.trans_apply, UnitizationKZero.projectionClass_one,
      UnitizationKZero.unitalEquiv_ofProjectionKZero, ProjectionKZero.orderUnit_def,
      ProjectionKZero.rankAddEquiv_of_mk_one, Nat.cast_one]
  have hx : x = r x • UnitizationKZero.projectionClass ℂ (.one ℂ) :=
    r.injective (by rw [map_zsmul, h, smul_eq_mul, mul_one])
  -- `r` is by definition the composite of the two isomorphisms in the statement
  change r _ = r x * r y
  rw [hx, map_zsmul, _root_.smul_apply, map_zsmul, UnitizationKZero.map_lid_externalProduct,
    map_zsmul, map_zsmul, h, smul_eq_mul, smul_eq_mul, mul_one]

end TauCeti
