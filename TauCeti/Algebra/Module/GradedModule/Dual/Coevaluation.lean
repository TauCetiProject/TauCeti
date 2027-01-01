/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Coevaluation

/-!
# Degree of the coevaluation tensor

For modules graded by an additive group over a commutative semiring, when the dual grading
has finite support, `TauCeti.InternalGrading.isHomogeneous_flip_dualTensorHom_comp_comm`
shows that contraction at a homogeneous vector shifts total degree by its degree.
For a finite projective module, `coevaluationTensor_mem_tensorProduct_dual` places the
canonical tensor in degree zero of the tensor product with the dual grading.

## References

* `TauCeti.dualTensorHom_comm_coevaluationTensor` and `LinearMap.IsHomogeneous.map_decompose`.
* `Module.Basis.coevaluationTensor_eq_sum` and `DirectSum.IsInternal.collectedBasis` for the
  homogeneous basis description over a field.
-/

public section

namespace TauCeti.InternalGrading

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddGroup ι] [DecidableEq ι]

/-- If the dual grading has finite support and `x` has degree `p`, contracting the dual
factor of a tensor against `x` adds `p` on the right of the total degree. -/
theorem isHomogeneous_flip_dualTensorHom_comp_comm {N : Type*} [AddCommMonoid N] [Module R N]
    (G : InternalGrading R M ι) (H : InternalGrading R N ι)
    (hG : {q | G.dualPiece q ≠ ⊥}.Finite) {p : ι} {x : M} (hx : x ∈ G.piece p) :
    LinearMap.IsHomogeneous
      ((dualTensorHom R M N ∘ₗ (TensorProduct.comm R N (Module.Dual R M)).toLinearMap).flip x)
      (H.tensorProduct (G.dual hG)).piece H.piece p := by
  rw [LinearMap.isHomogeneous_def]
  intro n z hz
  refine H.tensorProduct_piece_le_of_add_eq (G.dual hG)
    (C := (H.piece (n + p)).comap
      ((dualTensorHom R M N ∘ₗ (TensorProduct.comm R N (Module.Dual R M)).toLinearMap).flip x))
    (fun i j hij y hy φ hφ ↦ ?_) hz
  simp only [Submodule.mem_comap, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, dualTensorHom_apply]
  by_cases h : j + p = 0
  · rw [← hij, add_assoc, h, add_zero]
    exact (H.piece i).smul_mem _ hy
  rw [dual_piece] at hφ
  rw [G.dualPiece_apply_eq_zero_of_mem_piece_of_add_ne_zero hφ hx h, zero_smul]
  exact Submodule.zero_mem _

/-- The coevaluation tensor of a finite projective graded module has degree zero
for the total grading with its graded dual. -/
theorem coevaluationTensor_mem_tensorProduct_dual [Module.Finite R M] [Module.Projective R M]
    (G : InternalGrading R M ι) :
    coevaluationTensor R M ∈
      (G.tensorProduct (G.dual (G.finite_dualPiece_ne_bot G.finite_piece_ne_bot))).piece 0 := by
  let hG := G.finite_dualPiece_ne_bot G.finite_piece_ne_bot
  let T := G.tensorProduct (G.dual hG)
  let z := DirectSum.decompose T.piece (coevaluationTensor R M) 0
  suffices h : z.val = coevaluationTensor R M from h ▸ z.property
  apply (TensorProduct.comm R M (Module.Dual R M)).injective
  apply dualTensorHom_bijective.1
  apply G.linearMap_ext
  intro p x hx
  have h := (G.isHomogeneous_flip_dualTensorHom_comp_comm G hG hx).map_decompose 0
    (coevaluationTensor R M)
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualTensorHom_comm_coevaluationTensor, LinearMap.id_apply] at h
  rw [zero_add, DirectSum.decompose_of_mem_same _ hx] at h
  rw [dualTensorHom_comm_coevaluationTensor]
  exact h

end TauCeti.InternalGrading
