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

For an internal grading of a finite-dimensional vector space by an additive group,
`TauCeti.InternalGrading.coevaluationTensor_mem_tensorProduct_dual` places the canonical
tensor in degree zero of the tensor product with the dual grading.

## References

* `Module.Basis.coevaluationTensor_eq_sum` and `DirectSum.IsInternal.collectedBasis`.
-/

public section

namespace TauCeti.InternalGrading

/-- The coevaluation tensor of a finite-dimensional graded vector space has degree zero
for the total grading with its graded dual. -/
theorem coevaluationTensor_mem_tensorProduct_dual {K M ι : Type*} [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddGroup ι] [DecidableEq ι]
    (G : InternalGrading K M ι) :
    coevaluationTensor K M ∈
      (G.tensorProduct (G.dual (G.finite_dualPiece_ne_bot G.finite_piece_ne_bot))).piece 0 := by
  let b := G.isInternal.collectedBasis fun p ↦ Module.finBasis K (G.piece p)
  have hb : ∀ i, b i ∈ G.piece i.1 :=
    G.isInternal.collectedBasis_mem fun p ↦ Module.finBasis K (G.piece p)
  let := FiniteDimensional.fintypeBasisIndex b
  rw [b.coevaluationTensor_eq_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hi : b.coord i ∈ G.dualPiece (-i.1) := by
    apply (G.mem_dualPiece_iff (-i.1) (b.coord i)).mpr
    intro q v hv hq
    rw [neg_neg] at hq
    rw [Module.Basis.coord_apply]
    exact G.isInternal.collectedBasis_repr_of_mem_ne
      (fun p ↦ Module.finBasis K (G.piece p)) hq (a := i.2) hv
  have h := G.tmul_mem_tensorProduct (G.dual (G.finite_dualPiece_ne_bot G.finite_piece_ne_bot))
    (hb i) (q := -i.1) (y := b.coord i) (by rw [dual_piece]; exact hi)
  rwa [add_neg_cancel] at h

end TauCeti.InternalGrading
