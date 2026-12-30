/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# Bilinear extensions on monoid algebras

The bilinear extension `monoidAlgebraForm` sends pointwise multiplication to convolution.
The exchange of tensor factors corresponds to flipping the function.
-/

public noncomputable section

open Coalgebra MonoidAlgebra TensorProduct WithConv

namespace TauCeti

variable {k G H : Type*} [CommSemiring k]

/-- The bilinear extension of a function to `k[G] ⊗ k[H]`. -/
def monoidAlgebraForm (f : G → H → k) :
    MonoidAlgebra k G ⊗[k] MonoidAlgebra k H →ₗ[k] k :=
  TensorProduct.lift ((basis G k).constr k fun g ↦ (basis H k).constr k (f g))

/-- The value of the form on two basis elements with coefficients. -/
@[simp]
theorem monoidAlgebraForm_single (f : G → H → k) (g : G) (h : H) (a b : k) :
    monoidAlgebraForm f (single g a ⊗ₜ single h b) = a * b * f g h := by
  simp [monoidAlgebraForm, mul_assoc]

/-- Pointwise multiplication induces convolution. -/
theorem toConv_monoidAlgebraForm_mul (f f' : G → H → k) :
    toConv (monoidAlgebraForm f) * toConv (monoidAlgebraForm f') =
      toConv (monoidAlgebraForm (f * f')) := by
  ext g h
  simp [monoidAlgebraForm_single]

/-- The constant function with value one gives the convolution unit. -/
@[simp]
theorem toConv_monoidAlgebraForm_one :
    toConv (monoidAlgebraForm (1 : G → H → k)) = 1 := by
  ext g h
  simp [monoidAlgebraForm_single]

/-- Exchanging the factors flips the function. -/
theorem monoidAlgebraForm_comp_comm (f : G → H → k) :
    monoidAlgebraForm f ∘ₗ (TensorProduct.comm k _ _).toLinearMap =
      monoidAlgebraForm (fun a b ↦ f b a) := by
  ext g h
  simp

variable [Monoid G]

/-- Multiplicativity in the first variable extends to convolution of the partial maps. -/
theorem monoidAlgebraForm_mul_left (f : G → H → k)
    (hf : ∀ g g' h, f (g * g') h = f g h * f g' h) (x y : MonoidAlgebra k G) :
    toConv (monoidAlgebraForm f ∘ₗ TensorProduct.mk k _ _ (x * y)) =
      toConv (monoidAlgebraForm f ∘ₗ TensorProduct.mk k _ _ x) *
        toConv (monoidAlgebraForm f ∘ₗ TensorProduct.mk k _ _ y) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.comp_add, toConv_add, hx, hx']
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, LinearMap.comp_add, toConv_add, hy, hy']
    | single g' a' =>
      ext h
      simp [monoidAlgebraForm_single, single_mul_single, hf, mul_mul_mul_comm]

end TauCeti
