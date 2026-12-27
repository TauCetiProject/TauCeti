/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteDifference.Stencil
import TauCeti.NumericalAnalysis.FiniteDifference.Amplification

/-!
# The von Neumann criterion for stencil schemes on periodic grids

A two-level scheme `B uⁿ⁺¹ = A uⁿ` with constant coefficients is given by two stencils `b` and
`a`; on the periodic grid `ZMod N` its step matrix is `B⁻¹ A`, where `A` and `B` are the stencil
matrices of `a` and `b` and `B⁻¹` is Mathlib's matrix inverse (the zero matrix when `B` is
singular). Von Neumann's criterion says that the `ℓ²` operator norms of the powers `(B⁻¹ A) ^ n`
are bounded uniformly in the grid size `N ≥ 1` and in `n` exactly when `|ρ_a(θ)| ≤ |ρ_b(θ)|` for
every real `θ`.

If `ρ_b` has no zero, `B` is invertible on every grid
(`TauCeti.isUnit_stencilMatrix_of_forall_ne_zero`), the powers of `B⁻¹ A` are the solution
operators of the scheme, and the criterion characterizes its *stability on periodic grids*: the
amplification factor `ρ_a / ρ_b` has modulus at most one.

The criterion itself is proved under the weaker hypothesis `ρ_b(0) ≠ 0`, which allows `B` to be
singular on some grids. There `B⁻¹ A` is the zero matrix, so the bound says nothing about the
scheme, whose equation `B uⁿ⁺¹ = A uⁿ` does not determine `uⁿ⁺¹`. For example, if `a` and `b` both
have the coefficients `1, 1` at `0, 1`, then `ρ_b(0) = 2` and `|ρ_a| = |ρ_b|`, so the powers are
bounded, but on `ZMod 2` the alternating grid function is in the kernels of `A` and `B` and
the scheme lets its coefficient change arbitrarily at each step. In that generality the criterion
is a statement about the matrices `B⁻¹ A`, and about the scheme only on the grids where `B` is
invertible.

The hypothesis `ρ_b(0) ≠ 0` cannot be dropped: the frequency `0` lies on every grid, so if
`ρ_b(0) = 0` then `B` is singular on every grid and `(B⁻¹ A) ^ n = 0` for `n ≥ 1`, whatever `a` is.

## Main results

* `TauCeti.exists_forall_norm_pow_le_iff`: the von Neumann criterion for the matrices `B⁻¹ A` of
  two-level schemes.
* `TauCeti.exists_forall_norm_stencilMatrix_pow_le_iff`: the criterion for explicit schemes,
  `B = 1`: stability on periodic grids exactly when `|ρ_a| ≤ 1` everywhere.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996, Theorem 4.8, p. 166 (on `ℓ²(hℤ)` and with the weaker notion
  of stability `|g| ≤ 1 + O(k)`).
* I-L. Chern, *Finite Difference Methods for Solving Differential Equations*, lecture notes,
  2018, Theorem 2.2, p. 29 (the sufficient condition).
-/

public section

open Matrix Real Set

namespace TauCeti

/-- **The von Neumann criterion.** Let `A` and `B` be the matrices of the stencils `a` and `b` on
`ZMod N`. If the symbol of `b` does not vanish at `0`, the `ℓ²` operator norms of the powers of
`B⁻¹ A` are bounded uniformly in `N ≥ 1` and in the exponent exactly when `|ρ_a(θ)| ≤ |ρ_b(θ)|` for
every real `θ`.

This is stability on periodic grids of the two-level scheme `B uⁿ⁺¹ = A uⁿ` if the symbol of `b`
has no zero, because `B` is then invertible on every grid
(`TauCeti.isUnit_stencilMatrix_of_forall_ne_zero`). The hypothesis `hb` alone does not ensure this:
on a grid where `B` is singular, Mathlib's `B⁻¹` is `0`, and the bound says nothing about the
scheme. -/
theorem exists_forall_norm_pow_le_iff (a b : ℤ →₀ ℂ) (hb : stencilSymbol b 0 ≠ 0) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ)
        (((stencilMatrix b N)⁻¹ * stencilMatrix a N) ^ n)‖ ≤ K) ↔
      ∀ θ, ‖stencilSymbol a θ‖ ≤ ‖stencilSymbol b θ‖ := by
  rw [← exists_forall_norm_sampled_div_pow_le_iff_of_analyticOnNhd two_pi_pos
    (continuous_stencilSymbol a) (analyticOnNhd_stencilSymbol b) (stencilSymbol_periodic a)
    (stencilSymbol_periodic b) hb]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun N _ hreg n ↦ ?_⟩
    rw [← norm_toEuclideanCLM_inv_stencilMatrix_mul_stencilMatrix_pow a b hreg n]
    exact hK N n
  · rintro ⟨K, hK⟩
    -- On a regular grid the power is bounded by `K`; on a singular grid `B⁻¹ = 0` and the
    -- powers are `1, 0, 0, …`. Both are bounded by `max K 1`.
    refine ⟨max K 1, fun N _ n ↦ ?_⟩
    by_cases hreg : ∀ k : ZMod N, stencilSymbol b (2 * π * k.val / N) ≠ 0
    · rw [norm_toEuclideanCLM_inv_stencilMatrix_mul_stencilMatrix_pow a b hreg n]
      exact (hK N hreg n).trans (le_max_left _ _)
    · rw [← isUnit_stencilMatrix_iff, isUnit_iff_isUnit_det] at hreg
      rw [nonsing_inv_apply_not_isUnit _ hreg, zero_mul]
      rcases n with _ | n
      · rw [pow_zero, map_one]
        exact norm_one.le.trans (le_max_right _ _)
      · rw [zero_pow n.succ_ne_zero, map_zero, norm_zero]
        exact zero_le_one.trans (le_max_right _ _)

/-- **The von Neumann criterion for explicit schemes.** The `ℓ²` operator norms of the powers of
the stencil matrix of `a` on `ZMod N` are bounded uniformly in `N ≥ 1` and in the exponent
exactly when the symbol of `a` has modulus at most one everywhere. -/
theorem exists_forall_norm_stencilMatrix_pow_le_iff (a : ℤ →₀ ℂ) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix a N ^ n)‖ ≤ K) ↔
      ∀ θ, ‖stencilSymbol a θ‖ ≤ 1 := by
  simpa using exists_forall_norm_pow_le_iff a (Finsupp.single 0 1) (by simp)

end TauCeti
