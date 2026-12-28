/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
import TauCeti.LinearAlgebra.TensorProduct.Balanced.OuterFactors

/-!
# Balanced tensor product with a module extended from the ground ring

Let `A` be an algebra, not necessarily commutative, over a commutative ring `k`. For a right
`A`-module `M` and a `k`-module `X`,

`M ⊗_A (A ⊗[k] X) ≃ M ⊗[k] X`, `m ⊗ (a ⊗ x) ↦ m a ⊗ x`,

naturally in `M` and `X`. For commutative `A` this is Mathlib's
`TensorProduct.AlgebraTensorModule.cancelBaseChange`.

## Main definitions

* `TauCeti.BalancedTensorProduct.cancelBaseChange`: the equivalence.

## Main results

* `TauCeti.BalancedTensorProduct.cancelBaseChange_tmul`,
  `TauCeti.BalancedTensorProduct.cancelBaseChange_symm_tmul`: its values on pure tensors.
* `TauCeti.BalancedTensorProduct.cancelBaseChange_rTensor`,
  `TauCeti.BalancedTensorProduct.cancelBaseChange_lTensor`: naturality.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), §2.6.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite
open scoped TensorProduct

variable (k A M X : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommGroup X] [Module k X]

variable {k A M} in
omit [Algebra k A] [IsScalarTower k Aᵐᵒᵖ M] in
private theorem rid_symm_op_smul [SMulCommClass k Aᵐᵒᵖ M] (a : A) (m : M) :
    (TensorProduct.rid k M).symm (op a • m) = op a • (TensorProduct.rid k M).symm m := by
  simp [TensorProduct.smul_tmul']

variable {k A X} in
private theorem refl_smul (a : A) (y : A ⊗[k] X) :
    LinearEquiv.refl k (A ⊗[k] X) (a • y) = a • LinearEquiv.refl k (A ⊗[k] X) y :=
  rfl

/-- **Cancellation of an extension of scalars**: `M ⊗_A (A ⊗[k] X) ≃ M ⊗[k] X`, sending
`m ⊗ (a ⊗ x)` to `m a ⊗ x`. -/
noncomputable def cancelBaseChange :
    BalancedTensorProduct k A M (A ⊗[k] X) ≃ₗ[k] M ⊗[k] X :=
  (congr (TensorProduct.rid k M).symm (LinearEquiv.refl k (A ⊗[k] X))
      rid_symm_op_smul refl_smul).trans <|
    (outerFactors k A M A k X).trans <|
      TensorProduct.congr (rid k A M) (TensorProduct.lid k X)

variable {k A M X}

@[simp]
theorem cancelBaseChange_tmul (m : M) (a : A) (x : X) :
    cancelBaseChange k A M X (tmul k A m (a ⊗ₜ[k] x)) = (op a • m) ⊗ₜ x := by
  simp [cancelBaseChange]

@[simp]
theorem cancelBaseChange_symm_tmul (m : M) (x : X) :
    (cancelBaseChange k A M X).symm (m ⊗ₜ x) = tmul k A m (1 ⊗ₜ[k] x) := by
  simp [LinearEquiv.symm_apply_eq]

/-- `cancelBaseChange` is natural in the right module. -/
theorem cancelBaseChange_rTensor {N : Type*} [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N]
    [IsScalarTower k Aᵐᵒᵖ N] (f : M →ₗ[Aᵐᵒᵖ] N) (z : BalancedTensorProduct k A M (A ⊗[k] X)) :
    cancelBaseChange k A N X (rTensor k (A ⊗[k] X) f z) =
      (f.restrictScalars k).rTensor X (cancelBaseChange k A M X z) := by
  induction z using induction_on with
  | ht m y =>
    induction y using TensorProduct.inductionOn with
    | tmul a x => simp
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
  | ha z z' hz hz' => simp only [map_add, hz, hz']

/-- `cancelBaseChange` is natural in the `k`-module. -/
theorem cancelBaseChange_lTensor {Y : Type*} [AddCommGroup Y] [Module k Y] (g : X →ₗ[k] Y)
    (z : BalancedTensorProduct k A M (A ⊗[k] X)) :
    cancelBaseChange k A M Y (lTensor k M (TensorProduct.AlgebraTensorModule.lTensor A A g) z) =
      g.lTensor M (cancelBaseChange k A M X z) := by
  induction z using induction_on with
  | ht m y =>
    induction y using TensorProduct.inductionOn with
    | tmul a x => simp
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
  | ha z z' hz hz' => simp only [map_add, hz, hz']

end TauCeti.BalancedTensorProduct
