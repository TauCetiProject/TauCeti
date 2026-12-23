/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Convergent choices of complex `k`-th roots

For `k > 0`: if `a t` tends to `z₀` and `c` is a `k`-th root of `z₀`, then `k`-th roots of
`a t` can be chosen to tend to `c`. Away from `z₀ = 0` they are the values of a local holomorphic
branch of the `k`-th root (`TauCeti.exists_analyticAt_pow_eq`); at `z₀ = 0` the principal root
`a t ^ (1 / k)` is used, since the principal power with exponent of positive real part is
continuous at `0`.

This lets one lift points of a coordinate projection of a hypersurface `xᵏ = a(y)`: for every
`y` near `y₀`, there is a point `(x, y)` on the hypersurface near a given point `(x₀, y₀)` on it.
-/

public section

open Filter Topology

namespace TauCeti

/-- If `a t → z₀` and `c ^ k = z₀` with `k ≠ 0`, then there are `k`-th roots `x t` of `a t` with
`x t → c`. -/
theorem exists_tendsto_pow_eq {α : Type*} {l : Filter α} {a : α → ℂ} {z₀ c : ℂ} {k : ℕ}
    (hk : k ≠ 0) (ha : Tendsto a l (𝓝 z₀)) (hc : c ^ k = z₀) :
    ∃ x : α → ℂ, (∀ t, x t ^ k = a t) ∧ Tendsto x l (𝓝 c) := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_pow hk] at hc
    subst hc
    refine ⟨fun t ↦ a t ^ ((k : ℂ)⁻¹), fun t ↦ Complex.cpow_nat_inv_pow _ hk, ?_⟩
    have hre : 0 < ((k : ℂ)⁻¹).re := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
    have := (Complex.continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) hre).tendsto.comp ha
    rwa [Complex.zero_cpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk))] at this
  · obtain ⟨f, hf, hf0, hfk⟩ := exists_analyticAt_pow_eq hk (hc ▸ pow_ne_zero k hc0) hc
    exact ⟨fun t ↦ f (a t), fun t ↦ hfk _, hf0 ▸ hf.continuousAt.tendsto.comp ha⟩

end TauCeti
