/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# The Galois group of a Weierstrass function field over the original constants

Let `W` be a Weierstrass curve over a field `F` and let `K / F` be an algebraic extension. The group
`Gal(K/F)` acts on the function field `K(W)` through the coefficients
(`WeierstrassCurve.functionFieldGaloisAction`) and fixes `F(W)`. Conversely an automorphism of
`K(W)` over `F(W)` preserves the constants `K`, because they are the elements that are algebraic
over `F`, and is determined by its restriction to them, because `K(W) = F(W) · K`. So the
coefficient action is an isomorphism `Gal(K/F) ≃* Gal(K(W)/F(W))`. The extension can be infinite,
and neither normality, separability nor ellipticity is needed.

## Main definitions

* `WeierstrassCurve.functionFieldGaloisEquiv`: the isomorphism `Gal(K/F) ≃* Gal(K(W)/F(W))`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.
-/

public section

open TauCeti

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F)

attribute [local instance] functionFieldBaseChangeAlgebra
  isScalarTower_functionFieldBaseChangeAlgebra

/-- The coefficient automorphism of `K(W)` given by `σ`, as an automorphism over `F(W)`. -/
private noncomputable def functionFieldGaloisAlgEquiv (σ : K ≃ₐ[F] K) :
    (W⁄K).toAffine.FunctionField ≃ₐ[W.toAffine.FunctionField] (W⁄K).toAffine.FunctionField :=
  .ofCommutes (functionFieldGaloisAction W σ) fun z ↦ by
    rw [algebraMap_functionFieldBaseChangeAlgebra]
    exact functionFieldGaloisAction_map_algebraMap W σ z

private theorem functionFieldGaloisAlgEquiv_apply (σ : K ≃ₐ[F] K)
    (z : (W⁄K).toAffine.FunctionField) :
    functionFieldGaloisAlgEquiv W σ z = functionFieldGaloisAction W σ z := by
  rw [functionFieldGaloisAlgEquiv, AlgEquiv.ofCommutes_apply]

/-- An automorphism of `K(W)` over `F(W)` restricts to the constants `K`. -/
private theorem exists_algEquiv_algebraMap_eq [Algebra.IsAlgebraic F K]
    (τ : (W⁄K).toAffine.FunctionField ≃ₐ[W.toAffine.FunctionField] (W⁄K).toAffine.FunctionField) :
    ∃ σ : K ≃ₐ[F] K, ∀ c, algebraMap K (W⁄K).toAffine.FunctionField (σ c) =
      τ (algebraMap K (W⁄K).toAffine.FunctionField c) := by
  let i := IsScalarTower.toAlgHom F K (W⁄K).toAffine.FunctionField
  let j := (τ.restrictScalars F : _ →ₐ[F] (W⁄K).toAffine.FunctionField).comp i
  -- `τ c` is algebraic over `F`, and `K` is algebraically closed in `K(W)`.
  have hj (c : K) : j c ∈ i.range := by
    have hc : IsIntegral F (j c) := (Algebra.IsIntegral.isIntegral c).map j
    obtain ⟨d, hd⟩ := (W⁄K).toAffine.isIntegrallyClosedIn_functionField.isIntegral_iff.1
      (hc.tower_top (A := K))
    exact ⟨d, hd⟩
  let σ := (AlgEquiv.ofInjective i i.injective).symm.toAlgHom.comp (j.codRestrict i.range hj)
  refine ⟨.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ), fun c ↦ ?_⟩
  exact (AlgEquiv.ofInjective_apply i i.injective (σ c)).symm.trans <| congrArg Subtype.val <|
    (AlgEquiv.ofInjective i i.injective).apply_symm_apply (j.codRestrict i.range hj c)

/-- **The Galois group of `K(W)/F(W)` is that of `K/F`**, acting on the coefficients, for an
algebraic extension `K/F`. -/
noncomputable def functionFieldGaloisEquiv [Algebra.IsAlgebraic F K] : (K ≃ₐ[F] K) ≃*
    ((W⁄K).toAffine.FunctionField ≃ₐ[W.toAffine.FunctionField] (W⁄K).toAffine.FunctionField) :=
  .ofBijective (MonoidHom.mk' (functionFieldGaloisAlgEquiv W) fun σ τ ↦ AlgEquiv.ext fun z ↦ by
      simp only [AlgEquiv.mul_apply, functionFieldGaloisAlgEquiv_apply, map_mul,
        RingAut.mul_apply])
    ⟨fun σ τ h ↦ AlgEquiv.ext fun c ↦ (algebraMap K (W⁄K).toAffine.FunctionField).injective <| by
      rw [← functionFieldGaloisAction_algebraMap, ← functionFieldGaloisAction_algebraMap,
        ← functionFieldGaloisAlgEquiv_apply, ← functionFieldGaloisAlgEquiv_apply]
      exact DFunLike.congr_fun h _,
    fun τ ↦ by
      obtain ⟨σ, hσ⟩ := exists_algEquiv_algebraMap_eq W τ
      refine ⟨σ, IntermediateField.algEquiv_ext_of_adjoin_eq_top
        (s := Set.range (algebraMap K (W⁄K).toAffine.FunctionField))
        (by rw [← constantCompositum_def, constantCompositum_functionField_eq_top]) ?_⟩
      rintro _ ⟨c, rfl⟩
      rw [MonoidHom.mk'_apply, functionFieldGaloisAlgEquiv_apply,
        functionFieldGaloisAction_algebraMap, hσ]⟩

/-- `WeierstrassCurve.functionFieldGaloisEquiv` is the coefficient action. -/
@[simp]
theorem functionFieldGaloisEquiv_apply [Algebra.IsAlgebraic F K] (σ : K ≃ₐ[F] K)
    (z : (W⁄K).toAffine.FunctionField) :
    functionFieldGaloisEquiv W σ z = functionFieldGaloisAction W σ z :=
  functionFieldGaloisAlgEquiv_apply W σ z

/-- The automorphism of `K/F` that corresponds to an automorphism `τ` of `K(W)/F(W)` is the
restriction of `τ` to the constants. -/
@[simp]
theorem algebraMap_functionFieldGaloisEquiv_symm_apply [Algebra.IsAlgebraic F K]
    (τ : (W⁄K).toAffine.FunctionField ≃ₐ[W.toAffine.FunctionField] (W⁄K).toAffine.FunctionField)
    (c : K) :
    algebraMap K (W⁄K).toAffine.FunctionField ((functionFieldGaloisEquiv W).symm τ c) =
      τ (algebraMap K (W⁄K).toAffine.FunctionField c) := by
  rw [← functionFieldGaloisAction_algebraMap, ← functionFieldGaloisEquiv_apply,
    MulEquiv.apply_symm_apply]

end WeierstrassCurve
