/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-rank operators as sums of rank-one operators

A bounded operator `Y` of finite rank between Hilbert spaces is a finite sum of rank-one
operators `InnerProductSpace.rankOne 𝕜 (w i) (u i)` (`TauCeti.exists_eq_sum_rankOne_of_rank_le`).
The proof expands `Y x` in an orthonormal basis `(eᵢ)` of the range of `Y`, which gives
`Y = Σᵢ eᵢ ⊗ (Y† eᵢ)*`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Finite-rank operators are sums of rank-one operators.** A finite-rank operator between
Hilbert spaces is a finite sum of rank-one operators `w i ⊗ (u i)*`. -/
theorem exists_eq_sum_rankOne_of_rank_le {Y : E →L[𝕜] F} {k : ℕ} (hY : Y.rank ≤ k) :
    ∃ (n : ℕ) (w : Fin n → F) (u : Fin n → E),
      Y = ∑ i, InnerProductSpace.rankOne 𝕜 (w i) (u i) := by
  have : FiniteDimensional 𝕜 (LinearMap.range (Y : E →ₗ[𝕜] F)) :=
    Module.rank_lt_aleph0_iff.mp (hY.trans_lt Cardinal.natCast_lt_aleph0)
  let b := stdOrthonormalBasis 𝕜 (LinearMap.range (Y : E →ₗ[𝕜] F))
  refine ⟨_, fun i ↦ (b i : F), fun i ↦ ContinuousLinearMap.adjoint Y (b i), ?_⟩
  ext x
  have hx : Y x ∈ LinearMap.range (Y : E →ₗ[𝕜] F) := LinearMap.mem_range_self _ x
  calc Y x = ((⟨Y x, hx⟩ : LinearMap.range (Y : E →ₗ[𝕜] F)) : F) := rfl
    _ = ((∑ i, ⟪b i, ⟨Y x, hx⟩⟫_𝕜 • b i : LinearMap.range (Y : E →ₗ[𝕜] F)) : F) := by
        rw [b.sum_repr']
    _ = _ := by
        simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]

end TauCeti
