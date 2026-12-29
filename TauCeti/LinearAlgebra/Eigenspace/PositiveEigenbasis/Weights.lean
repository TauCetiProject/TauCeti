/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis
public import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Nonpositive

/-!
# Positive eigenbases for inverse maps and nonpositive weights

For a positive eigenbasis, the inverse map has reciprocal eigenvalues.
The subspace of nonpositive logarithmic weights is the sum of the eigenspaces
with eigenvalues at most one. The chosen basis gives a coordinate test for
membership, but the subspace depends only on the endomorphism.
-/

public section

open LinearMap

namespace Module.End.PositiveEigenbasis

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]
  {F : Module.End ℝ V}
  (C : PositiveEigenbasis F ι)

/-- The `i`-th coordinate of `F^[n] x` is the `i`-th coordinate of `x` multiplied
by the `n`-th power of its eigenvalue. -/
@[simp] theorem equivFun_iterate_apply [Finite ι] (x : V) (i : ι) (n : ℕ) :
    C.b.equivFun (F^[n] x) i = C.eigenvalue i ^ n * C.b.equivFun x i := by
  simpa [Module.Basis.equivFun_apply, pow_apply_eq_iterate] using
    C.b.repr_aeval_apply_of_apply_basis C.apply_basis (Polynomial.X ^ n) x i

/-- The positive eigenbasis of a right inverse `F'` of `F` with the same basis vectors
and the reciprocal eigenvalues. -/
noncomputable def ofMulEqOne {F' : Module.End ℝ V} (hi : F * F' = 1) :
    PositiveEigenbasis F' ι where
  b := C.b
  eigenvalue i := (C.eigenvalue i)⁻¹
  eigenvalue_pos i := inv_pos.mpr (C.eigenvalue_pos i)
  apply_basis i := by
    have hinj : Function.Injective F :=
      (C.b.injective_iff_forall_isLeftRegular_of_apply_eq_smul C.b C.apply_basis).mpr
        fun j _ _ ↦ mul_left_cancel₀ (C.eigenvalue_pos j).ne'
    have he := DFunLike.congr_fun hi (C.b i)
    rw [mul_apply_eq_comp, one_apply_eq_self] at he
    apply hinj
    rw [he, map_smul, C.apply_basis, inv_smul_smul₀ (C.eigenvalue_pos i).ne']

@[simp] theorem ofMulEqOne_b {F' : Module.End ℝ V} (hi : F * F' = 1) :
    (C.ofMulEqOne hi).b = C.b := (rfl)

@[simp] theorem ofMulEqOne_eigenvalue {F' : Module.End ℝ V} (hi : F * F' = 1) (i : ι) :
    (C.ofMulEqOne hi).eigenvalue i = (C.eigenvalue i)⁻¹ := (rfl)

/-- A vector belongs to the nonpositive weight space if and only if its expanding
coordinates vanish. -/
theorem mem_nonpositiveWeightSpace [Finite ι] {x : V} :
    x ∈ F.nonpositiveWeightSpace ↔ ∀ i, 1 < C.eigenvalue i → C.b.equivFun x i = 0 := by
  simp [nonpositiveWeightSpace_def, C.b.mem_eigenPart_iff C.apply_basis, C.eigenvalue_pos,
    Module.Basis.equivFun_apply]

end Module.End.PositiveEigenbasis
