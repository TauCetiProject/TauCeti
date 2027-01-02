/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# A basis of eigenvectors with positive real eigenvalues

The basis and the eigenvalues specify the coordinate action of a real endomorphism.
Iteration raises the eigenvalues to powers. A right inverse has the same basis vectors
and reciprocal eigenvalues.
-/

public section

namespace Module.End

/-- A real eigenbasis of `F` with positive eigenvalues. -/
structure PositiveEigenbasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Module.End ℝ V) (ι : Type*) where
  /-- The coordinate basis. -/
  b : Module.Basis ι ℝ V
  /-- The scale of each coordinate. -/
  eigenvalue : ι → ℝ
  /-- The scale is positive. -/
  eigenvalue_pos : ∀ i, 0 < eigenvalue i
  /-- The action scales each basis vector. -/
  apply_basis : ∀ i, F (b i) = eigenvalue i • b i

namespace PositiveEigenbasis

open LinearMap

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]
  {F : Module.End ℝ V}
  (C : PositiveEigenbasis F ι)

/-- The `i`-th coordinate of `F^[n] x` is the `i`-th coordinate of `x` multiplied
by the `n`-th power of its eigenvalue. -/
@[simp] theorem repr_iterate_apply (x : V) (i : ι) (n : ℕ) :
    C.b.repr (F^[n] x) i = C.eigenvalue i ^ n * C.b.repr x i :=
  C.b.repr_iterate_apply_of_apply_basis C.apply_basis n x i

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

end PositiveEigenbasis

end Module.End
