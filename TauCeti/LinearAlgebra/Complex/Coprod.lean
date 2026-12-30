/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# Coproducts of two complex-linear maps on the complex plane

A real-linear map `ψ : ℂ → V` into a complex vector space is complex linear exactly when
`ψ 1 + i ψ(i) = 0`, the linear Cauchy–Riemann equation at `1`
(`LinearMap.forall_apply_I_mul_eq_iff`), and then `ψ z = z • ψ 1`. For two such maps `ψ₁` and `ψ₂`,
the real-linear map `(z, w) ↦ ψ₁ z + ψ₂ w` is therefore injective exactly when `ψ₁ 1` and `ψ₂ 1` are
linearly independent over `ℂ`. For the differentials of two holomorphic curves in a complex surface
this says that the curves meet transversely exactly when their tangent vectors are independent.

## Main results

* `LinearMap.injective_coprod_iff_linearIndependent_apply_one`: the criterion for injectivity.
-/

public section

open Complex

namespace LinearMap

/-- **Injectivity of a coproduct of two complex-linear maps on `ℂ`.** Let `ψ₁` and `ψ₂` be
real-linear maps from `ℂ` to a complex vector space satisfying the Cauchy–Riemann equation
`ψ 1 + i ψ(i) = 0`. The map `(z, w) ↦ ψ₁ z + ψ₂ w` is injective exactly when `ψ₁ 1` and `ψ₂ 1` are
linearly independent over `ℂ`. By `LinearMap.injective_coprod_neg_iff` the same holds for the
difference `(z, w) ↦ ψ₁ z - ψ₂ w`. -/
theorem injective_coprod_iff_linearIndependent_apply_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] {ψ₁ ψ₂ : ℂ →ₗ[ℝ] V} (h₁ : ψ₁ 1 + I • ψ₁ I = 0)
    (h₂ : ψ₂ 1 + I • ψ₂ I = 0) :
    Function.Injective (ψ₁.coprod ψ₂) ↔ LinearIndependent ℂ ![ψ₁ 1, ψ₂ 1] := by
  have hlin {ψ : ℂ →ₗ[ℝ] V} (h : ψ 1 + I • ψ I = 0) (z : ℂ) : ψ z = z • ψ 1 := by
    have hI (z : ℂ) : ψ (I * z) = I • ψ z :=
      (ψ.forall_apply_I_mul_eq_iff (A := Module.toModuleEnd ℝ V I) I_smul_I_smul).2 h z
    simpa using ψ.map_smul_of_map_I_smul hI z 1
  rw [← injective_coprod_neg_iff, ← injective_fst_smulRight_sub_snd_smulRight_iff]
  refine iff_of_eq (congrArg _ (funext fun p ↦ ?_))
  simp [hlin h₁ p.1, hlin h₂ p.2, sub_eq_add_neg]

end LinearMap
