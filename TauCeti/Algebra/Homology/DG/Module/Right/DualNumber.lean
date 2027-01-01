/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.RightModule
public import TauCeti.Algebra.Homology.DG.Algebra.DualNumber
public import TauCeti.Algebra.Homology.DG.Module.Right.Category

/-!
# Right DG modules over the dual numbers

Let `R[ε]` be the differential graded algebra of dual numbers, with `ε` in cohomological degree
`-1` and zero differential (`TauCeti.isDGAlgebra_dualNumber`). The action of `ε` on a right DG
module is an operator of degree `-1` which squares to zero and, since `ε` is a cycle, commutes with
the differential. This operator determines the action (`DualNumber.op_smul_eq`), and this file shows
that every such operator on a graded module with a differential comes from a right DG module.

The operator `x ↦ x · ε` commutes with the differential. The operator which anticommutes with it,
and which is the operator `B` of a mixed complex, is `x ↦ (-1) ^ |x| x · ε`; see
`TauCeti.DGRightModuleCat.toMixedComplex`.

## Main definitions

* `TauCeti.DGRightModuleCat.ofSqZero`: the right DG module over `R[ε]` given by a graded module with
  a differential and a square-zero operator of degree `-1` commuting with it.
* `TauCeti.DGRightModuleCat.epsAction`: the action of `ε` on a right DG module over `R[ε]`.
-/

public section

open DualNumber MulOpposite

namespace TauCeti.DGRightModuleCat

universe u v

variable {R : Type u} [CommRing R]

section OfSqZero

variable {M : Type v} [AddCommGroup M] [Module R M] (ℳ : ℤ → Submodule R M)
  [DirectSum.Decomposition ℳ] (dM e : M →ₗ[R] M) (hdeg : LinearMap.IsHomogeneous dM ℳ ℳ 1)
  (hsq : ∀ x, dM (dM x) = 0) (hedeg : LinearMap.IsHomogeneous e ℳ ℳ (-1))
  (hesq : ∀ x, e (e x) = 0) (hcomm : ∀ x, dM (e x) = e (dM x))

/-- The **right DG module over the dual numbers given by a square-zero operator**: a graded module
with a differential `dM`, on which `ε` acts by an operator `e` of degree `-1` which squares to zero
and commutes with `dM`. Its elements are those of the graded module, through
`TauCeti.DGRightModuleCat.ofSqZeroEquiv`. -/
noncomputable def ofSqZero : DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R) :=
  letI := DualNumber.moduleOpOfSqZero e (LinearMap.ext hesq)
  haveI : IsScalarTower R R[ε]ᵐᵒᵖ M := ⟨fun r a x ↦ by
    rw [← op_unop a, ← op_smul, DualNumber.moduleOpOfSqZero_op_smul,
      DualNumber.moduleOpOfSqZero_op_smul]
    simp [smul_smul]⟩
  haveI : SetLike.GradedSMul
      (InternalGrading.ofDecomposition (dualNumberNegGrading R)).opposite.piece ℳ :=
    ⟨fun {i j a x} ha hx ↦ by
      rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece,
        mem_dualNumberNegGrading_iff] at ha
      rw [← op_unop a, DualNumber.moduleOpOfSqZero_op_smul, vadd_eq_add]
      refine add_mem ?_ ?_
      · by_cases hi : i = 0
        · simpa [hi] using Submodule.smul_mem _ _ hx
        · simp [ha.1 hi]
      · by_cases hi : i = -1
        · rw [hi, add_comm]
          exact Submodule.smul_mem _ _ (hedeg.map_mem hx)
        · simp [ha.2 hi]⟩
  { carrier := M
    grading := ℳ
    differential := dM
    isDGRightModule :=
      { isHomogeneous := hdeg
        sq_zero := hsq
        leibniz := fun _ a ↦ by
          rw [LinearMap.zero_apply, DualNumber.moduleOpOfSqZero_op_smul,
            DualNumber.moduleOpOfSqZero_op_smul, DualNumber.moduleOpOfSqZero_op_smul]
          simp [hcomm] } }

/-- The elements of `ofSqZero` are those of the given graded module. -/
noncomputable def ofSqZeroEquiv : M ≃ₗ[R] ofSqZero ℳ dM e hdeg hsq hedeg hesq hcomm :=
  LinearEquiv.refl R M

/- `ofSqZeroEquiv` is the identity map of `M`, and the grading, the differential and the action of
`ofSqZero` are the given data by definition. The next three lemmas state this, so that later proofs
need not unfold `ofSqZero`. -/

/-- The homogeneous elements of `ofSqZero` are those of the given graded module. -/
@[simp]
theorem ofSqZeroEquiv_mem_grading_iff {p : ℤ} {x : M} :
    ofSqZeroEquiv ℳ dM e hdeg hsq hedeg hesq hcomm x ∈
      (ofSqZero ℳ dM e hdeg hsq hedeg hesq hcomm).grading p ↔ x ∈ ℳ p :=
  Iff.rfl

/-- The differential of `ofSqZero` is the given one. -/
@[simp]
theorem differential_ofSqZeroEquiv (x : M) :
    (ofSqZero ℳ dM e hdeg hsq hedeg hesq hcomm).differential
        (ofSqZeroEquiv ℳ dM e hdeg hsq hedeg hesq hcomm x) =
      ofSqZeroEquiv ℳ dM e hdeg hsq hedeg hesq hcomm (dM x) :=
  (rfl)

/-- In `ofSqZero`, `ε` acts by the given operator. -/
@[simp]
theorem op_eps_smul_ofSqZeroEquiv (x : M) :
    op (ε : R[ε]) • ofSqZeroEquiv ℳ dM e hdeg hsq hedeg hesq hcomm x =
      ofSqZeroEquiv ℳ dM e hdeg hsq hedeg hesq hcomm (e x) :=
  (DualNumber.moduleOpOfSqZero_op_smul e (LinearMap.ext hesq) ε x).trans
    (show _ = e x by simp)

end OfSqZero

variable (M : DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R))

/-- The action of `ε` on a right DG module over the dual numbers, as an operator. -/
def epsAction : M →ₗ[R] M :=
  Module.toModuleEnd R M (op (ε : R[ε]))

@[simp]
theorem epsAction_apply (x : M) : M.epsAction x = op (ε : R[ε]) • x :=
  (rfl)

/-- The action of `ε` lowers the cohomological degree by one. -/
theorem isHomogeneous_epsAction : LinearMap.IsHomogeneous M.epsAction M.grading M.grading (-1) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hx ↦
    op_smul_mem_of_mem_graded eps_mem_dualNumberNegGrading hx

/-- The action of `ε` commutes with the differential. -/
theorem differential_op_eps_smul (x : M) :
    M.differential (op (ε : R[ε]) • x) = op (ε : R[ε]) • M.differential x :=
  M.isDGRightModule.leibniz_of_map_eq_zero x (LinearMap.zero_apply _)

end TauCeti.DGRightModuleCat
