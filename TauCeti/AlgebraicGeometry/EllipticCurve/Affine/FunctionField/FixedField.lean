/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Basis
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
import TauCeti.FieldTheory.RatFunc.FixedField

/-!
# Fixed functions on a base-changed Weierstrass curve

`WeierstrassCurve.functionFieldMapBaseChange_basis_repr` gives the coefficient action on the
basis `{1, y}`. `WeierstrassCurve.mem_range_functionFieldMap_of_forall_fixed` then descends
fixed functions using `RatFunc.mem_range_mapRingHom_of_forall_fixed` on both coefficients.
-/

public section

open Polynomial
open scoped WeierstrassCurve RatFunc nonZeroDivisors

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F)

/-- The coefficients of a function in the basis `{1, y}` transform by the coefficient action on
rational functions. -/
theorem functionFieldMapBaseChange_basis_repr (σ : K →ₐ[F] K)
    (z : (W⁄K).toAffine.FunctionField) (i : Fin 2) :
    (Affine.FunctionField.basis (W⁄K).toAffine (RatFunc K)).repr
        (W.functionFieldMapBaseChange σ z) i =
      RatFunc.mapRingHom (Polynomial.mapRingHom σ.toRingHom)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ σ.injective))
        ((Affine.FunctionField.basis (W⁄K).toAffine (RatFunc K)).repr z i) := by
  let b := Affine.FunctionField.basis (W⁄K).toAffine (RatFunc K)
  have hfixed (j : Fin 2) : W.functionFieldMapBaseChange σ (b j) = b j := by
    fin_cases j <;> simp [b]
  have hexp : W.functionFieldMapBaseChange σ z = ∑ j : Fin 2,
      RatFunc.mapRingHom (Polynomial.mapRingHom σ.toRingHom)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ σ.injective)) (b.repr z j) • b j := by
    conv_lhs => rw [← b.sum_repr z, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Algebra.smul_def, map_mul, functionFieldMapBaseChange_algebraMap_ratFunc, hfixed]
  have hrepr := congrArg (fun u ↦ b.repr u i) hexp
  fin_cases i <;> simpa [Module.Basis.repr_self] using hrepr

/-- A function fixed by coefficient endomorphisms descends if their common fixed
coefficients descend. -/
theorem mem_range_functionFieldMap_of_forall_fixed
    {S : Set (K →ₐ[F] K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) →
      c ∈ Set.range (algebraMap F K)) {z : (W⁄K).toAffine.FunctionField}
    (hz : ∀ σ ∈ S, W.functionFieldMapBaseChange σ z = z) :
    z ∈ Set.range (Affine.FunctionField.map W.toAffine (algebraMap F K)) := by
  let b := Affine.FunctionField.basis (W⁄K).toAffine (RatFunc K)
  have hcoeff (i : Fin 2) : b.repr z i ∈ Set.range
      (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap F K))
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ (algebraMap F K).injective))) := by
    apply (b.repr z i).mem_range_mapRingHom_of_forall_fixed (S := AlgHom.toRingHom '' S)
    · intro c hc
      exact hS c fun σ hσ ↦ hc _ ⟨σ, hσ, rfl⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      rw [← functionFieldMapBaseChange_basis_repr, hz σ hσ]
  choose r hr using hcoeff
  let bF := Affine.FunctionField.basis W.toAffine (RatFunc F)
  have hb (i : Fin 2) :
      Affine.FunctionField.map W.toAffine (algebraMap F K) (bF i) = b i := by
    -- The named basis and coordinate lemmas reduce both cases. The final reflexivity
    -- identifies `W.toAffine.map (algebraMap F K)` with `(W⁄K).toAffine`, the same base change.
    fin_cases i <;> simp [b, bF] <;> rfl
  refine ⟨∑ i : Fin 2, r i • bF i, ?_⟩
  simp only [map_sum, Algebra.smul_def, map_mul,
    Affine.FunctionField.map_algebraMap_ratFunc, hr, hb]
  exact b.sum_repr z

end WeierstrassCurve

end
