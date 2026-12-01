/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Elliptic operators from coercivity and an operator norm bound

An operator `M` on Euclidean space with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for every `ξ` and operator norm at most
`Λ` is elliptic with constant `λ` and bounded by `Λ`, that is, a member of
`TauCeti.PDE.ellipticCLMSet λ Λ` (`TauCeti.PDE.mem_ellipticCLMSet_of_le_inner_of_norm_le`). The
bilinear bound `|⟪η, M ξ⟫| ≤ Λ ‖η‖ ‖ξ‖` of `TauCeti.PDE.mem_ellipticCLMSet_iff` follows from the
operator norm bound by the Cauchy–Schwarz inequality. This is the form in which coefficient fields
bounded in operator norm enter the `W^{2,p}` estimates for coefficients of vanishing mean
oscillation.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.PDE

variable {n : Type*} [Fintype n]

/-- An operator with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for all `ξ` and operator norm at most `Λ` is elliptic with
constant `λ` and bounded by `Λ`. -/
theorem mem_ellipticCLMSet_of_le_inner_of_norm_le {lam Lam : ℝ}
    {M : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n} (hell : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ)
    (hM : ‖M‖ ≤ Lam) : M ∈ ellipticCLMSet lam Lam := by
  refine mem_ellipticCLMSet_iff.2 ⟨fun ξ => by rw [real_inner_comm]; exact hell ξ,
    fun η ξ => (abs_real_inner_le_norm _ _).trans ?_⟩
  calc ‖η‖ * ‖M ξ‖ ≤ ‖η‖ * (Lam * ‖ξ‖) := by gcongr; exact M.le_of_opNorm_le hM ξ
    _ = Lam * ‖η‖ * ‖ξ‖ := by ring

end TauCeti.PDE
