/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Row kernels and hyperplanes

A matrix encodes a family of hyperplanes as its row kernels. When the matrix is square,
a trivial intersection of the kernels is equivalent to invertibility.
-/

public section

open TauCeti
namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- A family of hyperplanes is given by the row kernels of a single rectangular matrix. -/
theorem _root_.TauCeti.exists_matrix_mem_iff_of_finrank_quotient_eq_one
    {K m n : Type*} [Field K] [Fintype n] (H : m → Submodule K (n → K))
    (hH : ∀ i, Module.finrank K ((n → K) ⧸ H i) = 1) :
    ∃ C : Matrix m n K, ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0 := by
  classical
  choose ℓ _ hℓ using fun i ↦ (H i).exists_dual_ker_eq_of_finrank_quotient_eq_one (hH i)
  refine ⟨LinearMap.toMatrix' (LinearMap.pi ℓ), fun i x ↦ ?_⟩
  rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix', LinearMap.pi_apply, ← hℓ i,
    LinearMap.mem_ker]

/-- A square matrix is invertible exactly when its row kernels intersect trivially. -/
theorem isUnit_iff_iInf_eq_bot_of_mulVec_apply_eq_zero
    (C : Matrix n n K) (H : n → Submodule K (n → K))
    (hH : ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0) : IsUnit C ↔ ⨅ i, H i = ⊥ := by
  rw [← mulVec_injective_iff_isUnit]
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot]
  have he : LinearMap.ker C.mulVecLin = ⨅ i, H i := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_iInf, funext_iff]
    simp only [hH, Pi.zero_apply, mulVecLin_apply]
  rw [he]

/-- Hyperplanes with trivial intersection are the row kernels of an invertible matrix. -/
theorem _root_.TauCeti.exists_gl_mem_iff_of_finrank_quotient_eq_one
    (H : n → Submodule K (n → K)) (hH : ∀ i, Module.finrank K ((n → K) ⧸ H i) = 1)
    (h : ⨅ i, H i = ⊥) :
    ∃ V : GL n K, ∀ i x, x ∈ H i ↔ (V.val *ᵥ x) i = 0 := by
  obtain ⟨C, hC⟩ := exists_matrix_mem_iff_of_finrank_quotient_eq_one H hH
  exact ⟨((isUnit_iff_iInf_eq_bot_of_mulVec_apply_eq_zero C _ hC).mpr h).unit, hC⟩

end Matrix
