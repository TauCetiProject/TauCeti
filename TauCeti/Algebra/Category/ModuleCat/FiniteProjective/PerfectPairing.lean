/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
import TauCeti.LinearAlgebra.Coevaluation
import TauCeti.LinearAlgebra.Contraction

/-!
# The evaluation of a duality of modules is a perfect pairing

If `M` and `N` are in duality in the monoidal category of modules over a commutative ring `R`, the
evaluation `N ⊗ M → R` is a perfect pairing in the sense of `LinearMap.IsPerfPair`. The
corresponding statement for the coevaluation is
`ModuleCat.exists_exactPairing_coevaluation_eq_iff_bijective`.

## Main results

* `ModuleCat.isPerfPair_curry_evaluation`: the evaluation is a perfect pairing.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)

/-- The evaluation `N ⊗ M → R` of a duality of modules is a perfect pairing. -/
theorem isPerfPair_curry_evaluation [ExactPairing M N] :
    (TensorProduct.curry (ε_ M N).hom : N →ₗ[R] M →ₗ[R] R).IsPerfPair := by
  let e : N ⊗[R] M →ₗ[R] R := (ε_ M N).hom
  let θ : M ⊗[R] N := (η_ M N).hom (1 : R)
  have h₁ (x : M) : TensorProduct.rid R M
      (e.lTensor M (TensorProduct.assoc R M N M (θ ⊗ₜ[R] x))) = x :=
    (LinearMap.dualTensorHom_comm_lTensor_apply e θ x).symm.trans
      (LinearMap.congr_fun (dualTensorHom_comm_lTensor_coevaluation M (Y := N)) x)
  -- The second triangle identity is known for some evaluation, which has to be `e`.
  obtain ⟨e', -, h₂⟩ := (exists_exactPairing_coevaluation_eq_iff θ).1 ⟨inferInstance, rfl⟩
  obtain rfl := TensorProduct.evaluation_unique h₁ h₂
  let _ : HasLeftDual N := ⟨M⟩
  obtain ⟨_, _⟩ := finite_projective_of_hasLeftDual N
  have h : (TensorProduct.curry e).flip.IsPerfPair := by
    refine .of_bijective _ ⟨fun x x' h ↦ ?_, fun φ ↦ ?_⟩
    · rw [← h₁ x, ← h₁ x', TensorProduct.rid_lTensor_assoc_tmul,
        TensorProduct.rid_lTensor_assoc_tmul]
      exact congrArg (fun φ : N →ₗ[R] R ↦ LinearMap.tensorComponent φ θ) h
    · exact ⟨LinearMap.tensorComponent φ θ,
        LinearMap.ext fun y ↦ TensorProduct.apply_tmul_tensorComponent h₂ y φ⟩
  exact h.flip

end ModuleCat
