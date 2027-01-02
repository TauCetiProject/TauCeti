/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Lifting complex tensor products to real ones

Let `A` and `B` be complex vector spaces. The complex tensor product `A ⊗[ℂ] B` is the quotient of
the real one `A ⊗[ℝ] B` by the relations `(i a) ⊗ b = a ⊗ (i b)`, through Mathlib's
`TensorProduct.mapOfCompatibleSMul`. This file provides a complex-linear right inverse of the
quotient map,

`σ : A ⊗[ℂ] B → A ⊗[ℝ] B`, `a ⊗ b ↦ (a ⊗ b - (i a) ⊗ (i b)) / 2`.

## Main declarations

* `TauCeti.tensorOfComplex`: the map `σ`.
* `TauCeti.mapOfCompatibleSMul_tensorOfComplex`: it is a right inverse of the quotient map.
* `TauCeti.tensorOfComplex_map`: it is natural for tensor products of complex-linear maps.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable (A B : Type*) [AddCommGroup A] [Module ℝ A] [Module ℂ A] [IsScalarTower ℝ ℂ A]
  [AddCommGroup B] [Module ℝ B] [Module ℂ B] [IsScalarTower ℝ ℂ B]

/-- The map `a ⊗ b ↦ (a ⊗ b - (i a) ⊗ (i b)) / 2` from the complex to the real tensor product of two
complex vector spaces. It is complex-linear for the action of `ℂ` on the first factor of
`A ⊗[ℝ] B`, and it is a right inverse of the quotient map `A ⊗[ℝ] B → A ⊗[ℂ] B`
(`TauCeti.mapOfCompatibleSMul_tensorOfComplex`): its image is the subspace on which multiplication
by `i` in the first factor agrees with multiplication by `i` in the second. -/
def tensorOfComplex : A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℝ] B :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun a b ↦ (2⁻¹ : ℝ) • (a ⊗ₜ[ℝ] b - (Complex.I • a) ⊗ₜ[ℝ] (Complex.I • b)))
    (fun a a' b ↦ by simp only [smul_add, TensorProduct.add_tmul]; module)
    (fun c a b ↦ by
      rw [smul_comm Complex.I c a, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
        ← smul_sub, smul_comm])
    (fun a b b' ↦ by simp only [smul_add, TensorProduct.tmul_add]; module)
    (fun c a b ↦ by
      -- For fixed `a` the map is real-linear in `b`, so it is enough to compare `c = i`, where both
      -- sides are `(a ⊗ (i b) + (i a) ⊗ b) / 2`.
      let u : B →ₗ[ℝ] A ⊗[ℝ] B := (2⁻¹ : ℝ) • (TensorProduct.mk ℝ A B a -
        TensorProduct.mk ℝ A B (Complex.I • a) ∘ₗ DistribSMul.toLinearMap ℝ B Complex.I)
      have hu (b : B) :
          u b = (2⁻¹ : ℝ) • (a ⊗ₜ[ℝ] b - (Complex.I • a) ⊗ₜ[ℝ] (Complex.I • b)) := by
        simp only [u, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          TensorProduct.mk_apply, DistribSMul.toLinearMap_apply]
      rw [← hu, ← hu]
      refine u.map_smul_of_map_I_smul (fun b ↦ ?_) c b
      rw [hu, hu, smul_comm Complex.I (2⁻¹ : ℝ)]
      simp only [smul_sub, TensorProduct.smul_tmul' Complex.I, Complex.I_smul_I_smul,
        TensorProduct.tmul_neg, TensorProduct.neg_tmul]
      module)

variable {A B}

/-- The map `tensorOfComplex` sends `a ⊗ b` to `(a ⊗ b - (i a) ⊗ (i b)) / 2`. -/
theorem tensorOfComplex_tmul (a : A) (b : B) :
    tensorOfComplex A B (a ⊗ₜ b) =
      (2⁻¹ : ℝ) • (a ⊗ₜ[ℝ] b - (Complex.I • a) ⊗ₜ[ℝ] (Complex.I • b)) :=
  TensorProduct.lift.tmul ..

/-- The map `tensorOfComplex` is a right inverse of the quotient map from the real to the complex
tensor product. -/
@[simp]
theorem mapOfCompatibleSMul_tensorOfComplex (z : A ⊗[ℂ] B) :
    TensorProduct.mapOfCompatibleSMul ℂ ℝ ℝ A B (tensorOfComplex A B z) = z := by
  induction z with
  | tmul a b =>
    rw [tensorOfComplex_tmul, map_smul, map_sub, TensorProduct.mapOfCompatibleSMul_tmul,
      TensorProduct.mapOfCompatibleSMul_tmul, TensorProduct.smul_tmul_smul, Complex.I_mul_I,
      neg_one_smul]
    module
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- The map `tensorOfComplex` is natural: for complex-linear maps `f` and `g` it intertwines
`f ⊗ g` on the complex tensor product with `f ⊗ g` on the real one. -/
theorem tensorOfComplex_map {A' B' : Type*} [AddCommGroup A'] [Module ℝ A'] [Module ℂ A']
    [IsScalarTower ℝ ℂ A'] [AddCommGroup B'] [Module ℝ B'] [Module ℂ B'] [IsScalarTower ℝ ℂ B']
    (f : A →ₗ[ℂ] A') (g : B →ₗ[ℂ] B') (z : A ⊗[ℂ] B) :
    tensorOfComplex A' B' (TensorProduct.map f g z) =
      TensorProduct.map (f.restrictScalars ℝ) (g.restrictScalars ℝ) (tensorOfComplex A B z) := by
  induction z with
  | tmul a b => simp [tensorOfComplex_tmul]
  | add z w hz hw => simp only [map_add, hz, hw]

end TauCeti
