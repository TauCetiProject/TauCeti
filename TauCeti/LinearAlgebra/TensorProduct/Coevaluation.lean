/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor

/-!
# Coevaluation under a semilinear action

For semilinear actions over a commutative semiring with the contragredient action on the
dual, `TauCeti.SemilinearTensor.dualTensorHom_comm_equiv_smul` identifies the action on
tensors with conjugation after contraction. For a finite projective module,
`smul_equiv_symm_coevaluationTensor` gives invariance of the canonical tensor.

## References

* `TauCeti.dualTensorHom_comm_coevaluationTensor` and `LinearMap.semilinearConj`.
-/

public section

namespace TauCeti.SemilinearTensor

variable {G L M : Type*} [Group G] [CommSemiring L] [MulSemiringAction G L]
    [AddCommMonoid M] [Module L M] [DistribMulAction G M] [SMulDistribClass G L M]
    [DistribMulAction G (Module.Dual L M)] [SMulDistribClass G L (Module.Dual L M)]

/-- If the action on the dual is contragredient at `g`, contraction takes the diagonal
action of `g` to semilinear conjugation. -/
theorem dualTensorHom_comm_equiv_smul {N : Type*} [AddCommMonoid N] [Module L N]
    [DistribMulAction G N] [SMulDistribClass G L N] (g : G)
    (h : ∀ (φ : Module.Dual L M) (x : M), (g • φ) x = g • φ (g⁻¹ • x))
    (z : SemilinearTensor L N (Module.Dual L M)) :
    dualTensorHom L M N (TensorProduct.comm L _ _ (equiv L _ _ L (g • z))) =
      (dualTensorHom L M N (TensorProduct.comm L _ _ (equiv L _ _ L z))).semilinearConj g := by
  induction z using induction_on with
  | tmul v φ =>
    ext x
    simp only [smul_tmul, equiv_tmul, TensorProduct.comm_tmul, dualTensorHom_apply,
      LinearMap.semilinearConj_apply, h, smul_distrib_smul]
  | add z w hz hw => simp only [smul_add, map_add, hz, hw, LinearMap.semilinearConj_add]

/-- On a finite projective module, if the action on the dual is contragredient at `g`,
the diagonal action of `g` fixes the coevaluation tensor. -/
theorem smul_equiv_symm_coevaluationTensor [Module.Finite L M] [Module.Projective L M]
    (g : G) (h : ∀ (φ : Module.Dual L M) (x : M), (g • φ) x = g • φ (g⁻¹ • x)) :
    g • (equiv L M (Module.Dual L M) L).symm (coevaluationTensor L M) =
      (equiv L M (Module.Dual L M) L).symm (coevaluationTensor L M) := by
  apply (equiv L M (Module.Dual L M) L).injective
  apply (TensorProduct.comm L M (Module.Dual L M)).injective
  apply dualTensorHom_bijective.1
  rw [dualTensorHom_comm_equiv_smul g h, LinearEquiv.apply_symm_apply,
    dualTensorHom_comm_coevaluationTensor, LinearMap.semilinearConj_id]

end TauCeti.SemilinearTensor
