/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.DFinsupp

/-!
# Tensor products of finite products of modules

A finite tensor product distributes over finite products of modules: the tensor product of the
products `∀ j, M i j` is the product over `p : ∀ i, κ i` of the tensor products `⨂[R] i, M i (p i)`.
This is Mathlib's `PiTensorProduct.ofDFinsuppEquiv` for finite index types, with functions in place
of finitely supported functions.

## Main declarations

* `PiTensorProduct.piLinearEquiv`: the linear equivalence.
* `PiTensorProduct.piLinearEquiv_tprod`: its value at a pure tensor.
* `PiTensorProduct.piLinearEquiv_apply`: its components are the tensor products of the evaluations.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {ι : Type*} [Finite ι] {κ : ι → Type*} [∀ i, Finite (κ i)] (R : Type*) [CommSemiring R]
  (M : ∀ i, κ i → Type*) [∀ i j, AddCommMonoid (M i j)] [∀ i j, Module R (M i j)]

/-- For finite index types, a tensor product of finite products of modules is the product of the
tensor products: the component at `p` of the pure tensor `⨂ₜ fᵢ` is `⨂ₜ fᵢ (p i)`. -/
noncomputable def piLinearEquiv :
    (⨂[R] i, ∀ j, M i j) ≃ₗ[R] ∀ p : ∀ i, κ i, ⨂[R] i, M i (p i) := by
  classical
  have := Fintype.ofFinite ι
  have (i : ι) := Fintype.ofFinite (κ i)
  exact congr (fun i ↦ (DFinsupp.linearEquivFunOnFintype (R := R) (M := M i)).symm) ≪≫ₗ
    ofDFinsuppEquiv ≪≫ₗ DFinsupp.linearEquivFunOnFintype

variable {M}

/-- The component at `p` of `PiTensorProduct.piLinearEquiv` sends `⨂ₜ fᵢ` to `⨂ₜ fᵢ (p i)`. -/
@[simp]
theorem piLinearEquiv_tprod (f : ∀ i j, M i j) (p : ∀ i, κ i) :
    piLinearEquiv R M (tprod R f) p = tprod R fun i ↦ f i (p i) := by
  classical
  have := Fintype.ofFinite ι
  have (i : ι) := Fintype.ofFinite (κ i)
  simp only [piLinearEquiv, LinearEquiv.trans_apply, congr_tprod,
    DFinsupp.linearEquivFunOnFintype_apply, ofDFinsuppEquiv_tprod_apply]
  -- Evaluating a `DFinsupp` built from a function is evaluating the function.
  exact congrArg (tprod R) (funext fun i ↦
    congrFun ((DFinsupp.linearEquivFunOnFintype (R := R)).apply_symm_apply (f i)) (p i))

/-- The component at `p` of `PiTensorProduct.piLinearEquiv` is the tensor product of the evaluations
at `p i`. -/
theorem piLinearEquiv_apply (x : ⨂[R] i, ∀ j, M i j) (p : ∀ i, κ i) :
    piLinearEquiv R M x p = map (fun i ↦ LinearMap.proj (p i)) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f => simp
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]

end PiTensorProduct
