/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Evaluation into a scalar extension

Let `N` be a module over a commutative `R`-algebra `A`, let `T` be a commutative `A`-algebra, and
let `l : C → T` be an `R`-linear map. This file defines the map `N ⊗[R] C → T ⊗[A] N`,
`n ⊗ c ↦ l (c) ⊗ n`, and proves that it is natural in `C` and in `N`.

If `C` is a coalgebra that coacts on `N`, then its composite with the coaction `N → N ⊗[R] C` gives
the action of the functional `l`.

## Main definitions

* `TauCeti.TensorProduct.evalBaseChange`: the map `n ⊗ c ↦ l (c) ⊗ n`.
-/

public section

open scoped TensorProduct

namespace TauCeti.TensorProduct

variable {R A T C N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [CommSemiring A] [Algebra R A]
  [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

variable (A N) in
/-- The map `N ⊗[R] C → T ⊗[A] N`, `n ⊗ c ↦ l (c) ⊗ n`, for a linear map `l : C → T` into an
`A`-algebra. -/
noncomputable def evalBaseChange (l : C →ₗ[R] T) : N ⊗[R] C →ₗ[R] T ⊗[A] N :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun n c ↦ l c ⊗ₜ[A] n)
    (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _) (fun _ _ _ ↦ TensorProduct.tmul_smul _ _ _)
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul'])

/-- The value of `evalBaseChange l` on a pure tensor. -/
@[simp]
theorem evalBaseChange_tmul (l : C →ₗ[R] T) (n : N) (c : C) :
    evalBaseChange A N l (n ⊗ₜ c) = l c ⊗ₜ[A] n :=
  (rfl)

/-- Evaluation at a composite `l ∘ f`. -/
theorem evalBaseChange_comp {D : Type*} [AddCommMonoid D] [Module R D] (l : C →ₗ[R] T)
    (f : D →ₗ[R] C) (w : N ⊗[R] D) :
    evalBaseChange A N (l ∘ₗ f) w = evalBaseChange A N l (f.lTensor N w) := by
  induction w with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n d => simp

/-- Evaluation is natural in the module. -/
theorem baseChange_evalBaseChange {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module A N']
    [IsScalarTower R A N'] (f : N →ₗ[A] N') (l : C →ₗ[R] T) (w : N ⊗[R] C) :
    f.baseChange T (evalBaseChange A N l w) =
      evalBaseChange A N' l ((f.restrictScalars R).rTensor C w) := by
  induction w with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n c => simp

end TauCeti.TensorProduct
