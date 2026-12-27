/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FixedField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.ConstantExtension
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# The fixed field of the coefficient action on a Weierstrass function field

For a Galois extension `K/F`, the functions on `W_K` fixed by every coefficient automorphism are
exactly the functions defined over `F`. This applies to infinite Galois extensions, including the
separable closure over an imperfect field. Neither ellipticity nor perfectness is required.

The basis `{1, y}` over `K(x)` separates a function into two rational functions; coefficient
automorphisms act on those two coefficients and fix the basis. This supplies the fixed-field
calculation needed to descend equivariant function-field maps.
`WeierstrassCurve.mem_range_functionFieldMap_iff_fixed` specializes
`WeierstrassCurve.mem_range_functionFieldMap_of_forall_fixed` to the Galois group using
Mathlib's fixed-field theorem `InfiniteGalois.mem_range_algebraMap_iff_fixed`. To use
the general coefficient-map formulas with a Galois action, rewrite its evaluation with
`RingHom.congr_fun (W.functionFieldMapBaseChange_eq_galoisAction σ)` in reverse.

For a finite Galois extension `K/F` it follows that every automorphism of `K(W)` over `F(W)` comes
from the coefficients: `WeierstrassCurve.functionFieldGaloisEquiv` is the isomorphism
`Gal(K/F) ≃* Gal(K(W)/F(W))`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2 and III.6.
-/

public section

open TauCeti

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F)

/-- The functions fixed by every coefficient automorphism of a Galois extension are exactly the
images of ground-field functions. This holds for infinite extensions as well. -/
theorem mem_range_functionFieldMap_iff_fixed [IsGalois F K]
    (z : (W⁄K).toAffine.FunctionField) :
    z ∈ Set.range (Affine.FunctionField.map W.toAffine (algebraMap F K)) ↔
      ∀ σ : K ≃ₐ[F] K, functionFieldGaloisAction W σ z = z := by
  constructor
  · rintro ⟨w, rfl⟩ σ
    exact functionFieldGaloisAction_map_algebraMap W σ w
  · intro hz
    apply W.mem_range_functionFieldMap_of_forall_fixed
      (S := Set.range (AlgEquiv.toAlgHom : (K ≃ₐ[F] K) → K →ₐ[F] K))
    · intro c hc
      exact (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr fun σ ↦ hc _ ⟨σ, rfl⟩
    · rintro _ ⟨σ, rfl⟩
      exact (RingHom.congr_fun (W.functionFieldMapBaseChange_eq_galoisAction σ) z).trans (hz σ)

attribute [local instance] functionFieldBaseChangeAlgebra

/-- The coefficient action as a homomorphism from `Gal(K/F)` to the automorphisms of `K(W)` over
`F(W)`. -/
private noncomputable def functionFieldGaloisHom : (K ≃ₐ[F] K) →*
    ((W⁄K).toAffine.FunctionField ≃ₐ[W.toAffine.FunctionField] (W⁄K).toAffine.FunctionField) where
  toFun σ := .ofCommutes (e := functionFieldGaloisAction W σ)
    (functionFieldGaloisAction_map_algebraMap W σ)
  map_one' := AlgEquiv.ext fun z ↦ RingEquiv.congr_fun (map_one (functionFieldGaloisAction W)) z
  map_mul' σ τ := AlgEquiv.ext fun z ↦
    RingEquiv.congr_fun (map_mul (functionFieldGaloisAction W) σ τ) z

/-- **The Galois group of `K(W)/F(W)` is that of `K/F`**, acting on the coefficients, for a finite
Galois extension `K/F`. -/
noncomputable def functionFieldGaloisEquiv [FiniteDimensional F K] [IsGalois F K] : (K ≃ₐ[F] K) ≃*
    ((W⁄K).toAffine.FunctionField ≃ₐ[W.toAffine.FunctionField] (W⁄K).toAffine.FunctionField) :=
  .ofBijective (functionFieldGaloisHom W) <| by
    refine ⟨fun σ τ h ↦ AlgEquiv.ext fun c ↦ ?_, ?_⟩
    · -- The action on the constants determines `σ`.
      refine (algebraMap K (W⁄K).toAffine.FunctionField).injective ?_
      rw [← functionFieldGaloisAction_algebraMap, ← functionFieldGaloisAction_algebraMap]
      exact AlgEquiv.congr_fun h _
    · -- The image has fixed field `F(W)`, so it is the whole group.
      have := finiteDimensional_functionFieldBaseChange K W
      have hfix : IntermediateField.fixedField (functionFieldGaloisHom (K := K) W).range = ⊥ :=
        eq_bot_iff.2 fun z hz ↦ IntermediateField.mem_bot.2 <|
          (W.mem_range_functionFieldMap_iff_fixed z).2 fun σ ↦ hz ⟨_, σ, rfl⟩
      exact MonoidHom.range_eq_top.1 <|
        (IntermediateField.fixingSubgroup_fixedField _).symm.trans <| by
          rw [hfix, IntermediateField.fixingSubgroup_bot]

/-- `WeierstrassCurve.functionFieldGaloisEquiv` is the coefficient action. -/
@[simp]
theorem functionFieldGaloisEquiv_apply [FiniteDimensional F K] [IsGalois F K] (σ : K ≃ₐ[F] K)
    (z : (W⁄K).toAffine.FunctionField) :
    functionFieldGaloisEquiv W σ z = functionFieldGaloisAction W σ z :=
  (rfl)

/-- The automorphism of `K/F` that corresponds to an automorphism `τ` of `K(W)/F(W)` is the
restriction of `τ` to the constants. -/
@[simp]
theorem algebraMap_functionFieldGaloisEquiv_symm_apply [FiniteDimensional F K] [IsGalois F K]
    (τ : (W⁄K).toAffine.FunctionField ≃ₐ[W.toAffine.FunctionField] (W⁄K).toAffine.FunctionField)
    (c : K) :
    algebraMap K (W⁄K).toAffine.FunctionField ((functionFieldGaloisEquiv W).symm τ c) =
      τ (algebraMap K (W⁄K).toAffine.FunctionField c) := by
  rw [← functionFieldGaloisAction_algebraMap, ← functionFieldGaloisEquiv_apply,
    MulEquiv.apply_symm_apply]

/-- **Base change of a finite Galois extension keeps the degree**: `[K(W) : F(W)] = [K : F]`. -/
theorem finrank_functionFieldBaseChange [FiniteDimensional F K] [IsGalois F K] :
    Module.finrank W.toAffine.FunctionField (W⁄K).toAffine.FunctionField = Module.finrank F K := by
  have := finiteDimensional_functionFieldBaseChange K W
  have := isGalois_functionFieldBaseChange K W
  rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank,
    Nat.card_congr (functionFieldGaloisEquiv W).toEquiv]

end WeierstrassCurve

end
