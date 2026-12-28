/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Basic

/-!
# Module algebras over a tensor product of bialgebras

If an algebra `A` is a left module algebra over bialgebras `K` and `L`, and the two actions
commute, then `A` is a left module algebra over the tensor product bialgebra `K ⊗ L`, with
`(k ⊗ l) · a = k · (l · a)`.

## Main definitions

* `TauCeti.LeftModuleAlgebra.tensorLift`: the module algebra structure over `K ⊗ L` determined by
  two commuting module algebra structures over `K` and `L`.
-/

public section

open scoped TensorProduct
open Coalgebra

namespace TauCeti

namespace LeftModuleAlgebra

variable {R K L A : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K] [Semiring L]
  [Bialgebra R L] [Semiring A] [Algebra R A]

/-- Two commuting module algebra structures over `K` and `L` give a module algebra structure
over `K ⊗ L`, with `(k ⊗ l) · a = k · (l · a)`. -/
noncomputable def tensorLift (μ : LeftModuleAlgebra R K A) (ν : LeftModuleAlgebra R L A)
    (h : ∀ k l, Commute (μ.action k) (ν.action l)) : LeftModuleAlgebra R (K ⊗[R] L) A where
  action := Algebra.TensorProduct.lift μ.action ν.action h
  action_one x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
    | tmul k l =>
      simp [mul_apply_eq_comp, smul_smul, mul_comm]
  action_mul x a b := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul k l =>
      let rk := ℛ R k
      let rl := ℛ R l
      rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← (rk.tmul rl).eq]
      simp only [Algebra.TensorProduct.lift_tmul, mul_apply_eq_comp,
        ν.action_mul_eq_sum rl, map_sum, μ.action_mul_eq_sum rk, AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, LinearMap.sum_apply,
        Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        Finset.sum_product]
      exact Finset.sum_comm

@[simp]
theorem tensorLift_action_tmul (μ : LeftModuleAlgebra R K A) (ν : LeftModuleAlgebra R L A)
    (h : ∀ k l, Commute (μ.action k) (ν.action l)) (k : K) (l : L) (a : A) :
    (μ.tensorLift ν h).action (k ⊗ₜ[R] l) a = μ.action k (ν.action l a) := by
  simp [tensorLift, Algebra.TensorProduct.lift_tmul, mul_apply_eq_comp]

end LeftModuleAlgebra

end TauCeti
