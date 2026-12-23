/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Evaluating `Hom(M, P) ⊗ Q` at a point

The canonical map `TensorProduct.rTensorHomToHomRTensor : Hom(M, P) ⊗ Q → Hom(M, P ⊗ Q)` sends
`f ⊗ q` to `m ↦ f m ⊗ q`. Evaluating its value at `m` is the same as tensoring the evaluation map
`f ↦ f m` with `Q` (`TensorProduct.rTensorHomToHomRTensor_apply_eq_rTensor`), and the map is
natural in `Q` (`TensorProduct.rTensorHomToHomRTensor_lTensor`). These identities let one compute
with elements of `Hom(M, P) ⊗ Q`, such as the values of a connection on a module of linear maps,
pointwise in `m`.
-/

public section

open TensorProduct

namespace TensorProduct

variable {R M P Q Q' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] [AddCommMonoid Q'] [Module R Q']

/-- Evaluating `rTensorHomToHomRTensor x` at `m` is tensoring the evaluation at `m` with `Q`. -/
theorem rTensorHomToHomRTensor_apply_eq_rTensor (x : (M →ₗ[R] P) ⊗[R] Q) (m : M) :
    rTensorHomToHomRTensor (.id R) M P Q x m = (LinearMap.applyₗ m).rTensor Q x := by
  induction x using TensorProduct.inductionOn with
  | tmul f q => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- `rTensorHomToHomRTensor` is natural in the tensor factor `Q`. -/
theorem rTensorHomToHomRTensor_lTensor (g : Q →ₗ[R] Q') (x : (M →ₗ[R] P) ⊗[R] Q) :
    rTensorHomToHomRTensor (.id R) M P Q' (g.lTensor _ x) =
      g.lTensor P ∘ₗ rTensorHomToHomRTensor (.id R) M P Q x := by
  ext m
  rw [LinearMap.comp_apply, rTensorHomToHomRTensor_apply_eq_rTensor,
    rTensorHomToHomRTensor_apply_eq_rTensor, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

end TensorProduct
