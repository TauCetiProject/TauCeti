/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Lift
public import TauCeti.Algebra.Lie.Unitary.Form
import TauCeti.LinearAlgebra.Complex.RealForm

/-!
# `𝔤𝔩_n(ℂ)` as the complexification of `𝔲(J)`

Let `J` be a Hermitian involution, `Jᴴ = J` and `J * J = 1`. Every complex matrix is uniquely
`X = Y₁ + i • Y₂` with `Y₁, Y₂` in the real Lie algebra `𝔲(J) = Matrix.unitaryLieAlgebraOf J`,
namely `Y₁ = TauCeti.unitaryLiePart hJ hJJ X` and `Y₂ = TauCeti.unitaryLiePart hJ hJJ (-i • X)`.
So the inclusion of `𝔲(J)` exhibits `𝔤𝔩_n(ℂ)` as the complexification `ℂ ⊗[ℝ] 𝔲(J)`, in the sense
of `IsBaseChange` (`Matrix.isBaseChange_unitaryLieAlgebraOf`), and a homomorphism of real Lie
algebras `D` from `𝔲(J)` to a complex Lie algebra `L` extends uniquely to a homomorphism of
complex Lie algebras `𝔤𝔩_n(ℂ) → L`, sending `X` to `D Y₁ + i • D Y₂`: the extension
`IsBaseChange.lieLift` of `D` along this base change.

## Main definitions

* `LieHom.unitaryComplexify`: the complex-linear extension `𝔤𝔩_n(ℂ) →ₗ⁅ℂ⁆ L` of a homomorphism of
  real Lie algebras `𝔲(J) →ₗ⁅ℝ⁆ L`.

## Main results

* `Matrix.isBaseChange_unitaryLieAlgebraOf`: `𝔤𝔩_n(ℂ)` is the complexification of `𝔲(J)`.
* `LieHom.unitaryComplexify_apply`: the extension sends `X = Y₁ + i • Y₂` to `D Y₁ + i • D Y₂`.
* `LieHom.unitaryComplexify_coe`: on `𝔲(J)` the extension is `D`.
* `LieHom.unitaryComplexify_unique`: it is the only complex-linear map agreeing with `D` on
  `𝔲(J)`.

## References

* The real Lie algebra `𝔲(J)` and the splitting `X = Y₁ + i • Y₂` are those of
  `TauCeti.Algebra.Lie.Unitary.Form`; complexifications and the extension of Lie homomorphisms
  along a base change are those of `TauCeti.LinearAlgebra.Complex.RealForm` and
  `TauCeti.Algebra.Lie.BaseChange.Lift`.
-/

public section

open Matrix TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

namespace Matrix

/-- **`𝔤𝔩_n(ℂ)` is the complexification of `𝔲(J)`** for a Hermitian involution `J`: every complex
matrix is uniquely `Y₁ + i • Y₂` with `Y₁, Y₂ ∈ 𝔲(J)`. -/
theorem isBaseChange_unitaryLieAlgebraOf (hJ : Jᴴ = J) (hJJ : J * J = 1) :
    IsBaseChange ℂ ((unitaryLieAlgebraOf J).incl : unitaryLieAlgebraOf J →ₗ[ℝ] Matrix n n ℂ) := by
  refine (LinearMap.isBaseChange_complex_iff _).2 fun X ↦
    ⟨(unitaryLiePart hJ hJJ X, unitaryLiePart hJ hJJ (-Complex.I • X)),
      (eq_unitaryLiePart_add_I_smul hJ hJJ X).symm, fun p hp ↦ ?_⟩
  simp only [LieHom.coe_toLinearMap, LieSubalgebra.coe_incl] at hp
  -- `-i • (Y₁ + i • Y₂) = Y₂ + i • (-Y₁)`, so the unitary part of `-i • X` is `Y₂`.
  have h : -Complex.I • X = p.2 + Complex.I • (-p.1 : Matrix n n ℂ) := by
    rw [← hp]
    linear_combination (norm := module) Complex.I_mul_I • (-(p.2 : Matrix n n ℂ))
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [← hp, coe_unitaryLiePart_add_I_smul_of_mem hJ hJJ p.1.property p.2.property]
  · rw [h, coe_unitaryLiePart_add_I_smul_of_mem hJ hJJ p.2.property
      ((unitaryLieAlgebraOf J).neg_mem p.1.property)]

end Matrix

namespace LieHom

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℂ L] [IsScalarTower ℝ ℂ L]

/-- The **complex-linear extension** of a homomorphism of real Lie algebras `D : 𝔲(J) → L` to a
complex Lie algebra, for a Hermitian involution `J`: the extension `IsBaseChange.lieLift` of `D`
along the base change `Matrix.isBaseChange_unitaryLieAlgebraOf`. With `X = Y₁ + i • Y₂`,
`Y₁, Y₂ ∈ 𝔲(J)`, it sends `X` to `D Y₁ + i • D Y₂` (`LieHom.unitaryComplexify_apply`). -/
noncomputable def unitaryComplexify (D : unitaryLieAlgebraOf J →ₗ⁅ℝ⁆ L) (hJ : Jᴴ = J)
    (hJJ : J * J = 1) : Matrix n n ℂ →ₗ⁅ℂ⁆ L :=
  (isBaseChange_unitaryLieAlgebraOf hJ hJJ).lieLift D

variable (D : unitaryLieAlgebraOf J →ₗ⁅ℝ⁆ L) (hJ : Jᴴ = J) (hJJ : J * J = 1)

/-- On `𝔲(J)` the complex-linear extension of `D` is `D`. -/
@[simp]
theorem unitaryComplexify_coe (Y : unitaryLieAlgebraOf J) : D.unitaryComplexify hJ hJJ Y = D Y :=
  (isBaseChange_unitaryLieAlgebraOf hJ hJJ).lieLift_apply D Y

/-- The complex-linear extension of `D` sends `X` to `D Y₁ + i • D Y₂`, where
`Y₁ = unitaryLiePart hJ hJJ X` and `Y₂ = unitaryLiePart hJ hJJ (-i • X)`. -/
theorem unitaryComplexify_apply (X : Matrix n n ℂ) :
    D.unitaryComplexify hJ hJJ X =
      D (unitaryLiePart hJ hJJ X) + Complex.I • D (unitaryLiePart hJ hJJ (-Complex.I • X)) := by
  conv_lhs => rw [eq_unitaryLiePart_add_I_smul hJ hJJ X]
  rw [map_add, map_smul, unitaryComplexify_coe, unitaryComplexify_coe]

/-- **The complex-linear extension is unique**: a complex-linear map on `𝔤𝔩_n(ℂ)` that agrees with
`D` on `𝔲(J)` is the complex-linear extension of `D`. -/
theorem unitaryComplexify_unique (φ : Matrix n n ℂ →ₗ[ℂ] L)
    (h : ∀ Y : unitaryLieAlgebraOf J, φ Y = D Y) : φ = D.unitaryComplexify hJ hJJ :=
  (isBaseChange_unitaryLieAlgebraOf hJ hJJ).lieLift_unique D φ h

end LieHom
