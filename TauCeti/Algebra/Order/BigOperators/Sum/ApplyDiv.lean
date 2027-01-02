/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Ring

/-!
# Weighted sums of a function at the arguments `D / k`

If `g(y) ≤ ε y` for every `y ≥ X`, then a sum `∑_{k ≤ K} a(k) g(D / k)` with nonnegative weights is
at most `ε D ∑_{k ≤ K} a(k) / k` as soon as `K X ≤ D`, because every argument `D / k` with `k ≤ K`
is then at least `X`. In the hyperbola method, `g` is the absolute value of a summatory function or
of a remainder term, and the weights are the absolute values of the coefficients.

## Main results

* `Finset.sum_Icc_mul_apply_div_le`: the inequality, over a linearly ordered semifield.
-/

public section

namespace Finset

/-- A linear bound `g(y) ≤ ε y` for `y ≥ X`, summed against nonnegative weights at the arguments
`D / k`: if `D ≥ 0` and `D ≥ K X`, then
`∑_{k ≤ K} a(k) g(D / k) ≤ ε D ∑_{k ≤ K} a(k) / k`. -/
theorem sum_Icc_mul_apply_div_le {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {a : ℕ → 𝕜} {g : 𝕜 → 𝕜} {ε X D : 𝕜} {K : ℕ} (ha : ∀ k ∈ Icc 1 K, 0 ≤ a k)
    (hg : ∀ y, X ≤ y → g y ≤ ε * y) (hD0 : 0 ≤ D) (hD : K * X ≤ D) :
    ∑ k ∈ Icc 1 K, a k * g (D / k) ≤ ε * D * ∑ k ∈ Icc 1 K, a k / k := by
  rw [mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨hk1, hkK⟩ := mem_Icc.mp hk
  have hX : X ≤ D / k := by
    rw [le_div_iff₀' (Nat.cast_pos.2 hk1)]
    rcases le_total 0 X with h | h
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkK) h).trans hD
    · exact (mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg h).trans hD0
  calc a k * g (D / k) ≤ a k * (ε * (D / k)) := mul_le_mul_of_nonneg_left (hg _ hX) (ha k hk)
    _ = ε * D * (a k / k) := by ring

end Finset
