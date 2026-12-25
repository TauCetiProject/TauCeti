/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.Row
import TauCeti.LinearAlgebra.LinearMap.Fiber
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Interpolation subject to linear constraints

For prescribed vectors `x` and nonzero nodes `z i`, the constraints on `x - (z i)⁻¹ • y`
are a linear system in `y`. For a square family of hyperplanes the solution is unique
for every `x` exactly when their intersection is trivial.
-/

public section

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The row conditions for interpolation are a single matrix equation. -/
theorem forall_mulVec_sub_inv_smul_apply_eq_zero_iff {m : Type*}
    (C : Matrix m n K) (z : m → Kˣ) (x y : n → K) :
    (∀ i, (C *ᵥ (x - (z i : K)⁻¹ • y)) i = 0) ↔
      C *ᵥ y = fun i => (z i : K) * (C *ᵥ x) i := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ (z i).ne_zero]

/-- Every value at infinity determines a unique interpolating section exactly when
the matrix of constraints is invertible. -/
theorem forall_existsUnique_mulVec_sub_inv_smul_apply_eq_zero_iff_isUnit
    (C : Matrix n n K) (z : n → Kˣ) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, (C *ᵥ (x - (z i : K)⁻¹ • y)) i = 0) ↔ IsUnit C := by
  simp_rw [forall_mulVec_sub_inv_smul_apply_eq_zero_iff]
  constructor
  · intro h
    rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin, ← LinearMap.ker_eq_bot]
    exact (C.mulVecLin.existsUnique_preimage_iff_ker_eq_bot (h 0).exists).mp (h 0)
  · intro h x
    have hb : Function.Bijective C.mulVec :=
      ⟨mulVec_injective_iff_isUnit.mpr h, mulVec_surjective_iff_isUnit.mpr h⟩
    exact hb.existsUnique _

omit [DecidableEq n] in
/-- Interpolation for prescribed row kernels is unique for every value at infinity
exactly when the intersection of the kernels is trivial. -/
theorem forall_existsUnique_sub_inv_smul_mem_iff_iInf_eq_bot (C : Matrix n n K) (z : n → Kˣ)
    (H : n → Submodule K (n → K))
    (hH : ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, x - (z i : K)⁻¹ • y ∈ H i) ↔
      ⨅ i, H i = ⊥ := by
  classical
  simp_rw [hH]
  rw [forall_existsUnique_mulVec_sub_inv_smul_apply_eq_zero_iff_isUnit,
    isUnit_iff_iInf_eq_bot_of_mulVec_apply_eq_zero C H hH]

end Matrix

namespace TauCeti

open Matrix

variable {K n : Type*} [Field K]

/-- Sections with prescribed values in a family of hyperplanes are uniquely determined
by their value at infinity exactly when the hyperplanes intersect trivially. -/
theorem forall_existsUnique_sub_inv_smul_mem_iff_iInf_eq_bot_of_finrank_quotient_eq_one
    [Finite n]
    (H : n → Submodule K (n → K)) (u : n → Kˣ)
    (hH : ∀ i, Module.finrank K ((n → K) ⧸ H i) = 1) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, x - (u i : K)⁻¹ • y ∈ H i) ↔
      ⨅ i, H i = ⊥ := by
  let := Fintype.ofFinite n
  obtain ⟨C, hC⟩ := exists_matrix_mem_iff_of_finrank_quotient_eq_one H hH
  exact forall_existsUnique_sub_inv_smul_mem_iff_iInf_eq_bot C u H hC

end TauCeti
