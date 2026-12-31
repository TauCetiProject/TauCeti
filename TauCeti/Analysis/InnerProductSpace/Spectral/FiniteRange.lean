/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The spectral decomposition of a symmetric operator of finite rank

A symmetric continuous linear operator `T` of finite rank on an inner product space, which need not
be complete, is a finite combination `∑ᵢ cᵢ ⟪eᵢ, ·⟫ eᵢ` of rank-one projections with real
coefficients `cᵢ` and `e` orthonormal: `T` preserves its range, which is finite-dimensional, and
`e` is an orthonormal basis of eigenvectors of the restriction.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Spectral decomposition of a symmetric operator of finite rank**:
`T = ∑ᵢ cᵢ ⟪eᵢ, ·⟫ eᵢ` with `e` orthonormal and `c` real. -/
theorem exists_orthonormal_eq_sum_smul_rankOne {T : E →L[𝕜] E}
    (hT : (T : E →ₗ[𝕜] E).IsSymmetric) (hfin : (T : E →ₗ[𝕜] E).HasFiniteRange) :
    ∃ (n : ℕ) (e : Fin n → E) (c : Fin n → ℝ), Orthonormal 𝕜 e ∧
      T = ∑ i, (c i : 𝕜) • rankOne 𝕜 (e i) (e i) := by
  have : FiniteDimensional 𝕜 (T : E →ₗ[𝕜] E).range := Module.Finite.iff_fg.2 hfin
  have hmaps : ∀ x ∈ (T : E →ₗ[𝕜] E).range, (T : E →ₗ[𝕜] E) x ∈ (T : E →ₗ[𝕜] E).range :=
    fun x _ ↦ LinearMap.mem_range_self _ x
  have hS := hT.restrict_invariant hmaps
  let b := hS.eigenvectorBasis rfl
  refine ⟨_, fun i ↦ b i, hS.eigenvalues rfl,
    b.orthonormal.comp_linearIsometry (T : E →ₗ[𝕜] E).range.subtypeₗᵢ, ?_⟩
  have hb i : T (b i) = (hS.eigenvalues rfl i : 𝕜) • (b i : E) :=
    congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
  ext x
  have h := congrArg Subtype.val (b.sum_repr' ⟨T x, LinearMap.mem_range_self _ x⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h
  rw [← h, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hT (b i) x
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this, hb, inner_smul_left]
  simp [smul_smul]

end LinearMap.IsSymmetric
