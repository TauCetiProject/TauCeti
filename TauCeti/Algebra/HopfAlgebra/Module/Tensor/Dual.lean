/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Module.Dual.Basic
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Reversed tensor products of contragredient modules

The dual of a tensor product of finite projective Hopf modules is the reversed tensor
product of their duals. The comparison extends the ordinary product of functionals and
is an intertwiner because the antipode reverses the coproduct. Its underlying linear
equivalence uses Mathlib’s `TensorProduct.dualDistribEquiv`.

## References

* C. Kassel, *Quantum Groups*, Section III.3, for contragredient modules.
-/

public noncomputable section

namespace TauCeti.BialgebraModule

open scoped TensorProduct

variable (k H M N : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]
    [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
    [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]
    [Module.Finite k M] [Module.Projective k M]
    [Module.Finite k N] [Module.Projective k N]

/-- The vector-space comparison underlying the reversed tensor dual. -/
private def tensorDualLinearEquiv :
    Tensor k H (Dual k H N) (Dual k H M) ≃ₗ[k] Dual k H (Tensor k H M N) :=
  (tensorEquiv k H _ _).trans
    ((TensorProduct.congr (dualEquiv k H N) (dualEquiv k H M)).trans
      ((TensorProduct.comm k _ _).trans
        ((TensorProduct.dualDistribEquiv k M N).trans
          ((tensorEquiv k H M N).dualMap.trans (dualEquiv k H _).symm))))

private theorem tensorDualLinearEquiv_tmul (φ : Dual k H N) (ψ : Dual k H M) (x : M) (y : N) :
    dualEquiv k H _ (tensorDualLinearEquiv k H M N (tmul k H φ ψ)) (tmul k H x y) =
      dualEquiv k H M ψ x * dualEquiv k H N φ y := by
  simp [tensorDualLinearEquiv, mul_comm]

private theorem tensorDualLinearEquiv_smul (a : H) (t : Tensor k H (Dual k H N) (Dual k H M)) :
    tensorDualLinearEquiv k H M N (a • t) = a • tensorDualLinearEquiv k H M N t := by
  induction t using Tensor.inductionOn with
  | hadd t u ht hu => simp only [smul_add, map_add, ht, hu]
  | htmul φ ψ =>
    apply (dualEquiv k H _).injective
    ext t
    induction t using Tensor.inductionOn with
    | hadd t u ht hu => simp only [map_add, ht, hu]
    | htmul x y =>
      let r := Coalgebra.Repr.arbitrary k a
      rw [smul_tmul_eq_sum r, map_sum, map_sum, LinearMap.sum_apply,
        dualEquiv_smul_apply, smul_tmul_eq_sum r.antipode, map_sum]
      simp [tensorDualLinearEquiv_tmul, r]

/-- The reversed tensor product of contragredients is the contragredient of the tensor
product, with its coproduct action. On pure tensors it sends `φ ⊗ ψ` to
`x ⊗ y ↦ ψ(x) φ(y)`. -/
def tensorDualEquiv :
    Tensor k H (Dual k H N) (Dual k H M) ≃ₗ[H] Dual k H (Tensor k H M N) :=
  { tensorDualLinearEquiv k H M N with
    map_smul' := tensorDualLinearEquiv_smul k H M N }

/-- The tensor-dual comparison multiplies functionals, reversing their tensor order. -/
@[simp]
theorem dualEquiv_tensorDualEquiv_tmul (φ : Dual k H N) (ψ : Dual k H M) (x : M) (y : N) :
    dualEquiv k H _ (tensorDualEquiv k H M N (tmul k H φ ψ)) (tmul k H x y) =
      dualEquiv k H M ψ x * dualEquiv k H N φ y :=
  tensorDualLinearEquiv_tmul k H M N φ ψ x y

end TauCeti.BialgebraModule
