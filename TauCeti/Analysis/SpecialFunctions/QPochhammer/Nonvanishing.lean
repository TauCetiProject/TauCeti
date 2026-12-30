/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Nonvanishing of infinite q-products

The finite denominator conditions for a basic hypergeometric series also suffice for
passing to the limit in reciprocal products, including at base zero.
-/

public section

open Filter Topology

namespace TauCeti

/-- On the open unit disc, the infinite q-product is nonzero exactly when all its
finite prefixes are nonzero. -/
theorem tprod_one_sub_mul_pow_ne_zero_iff {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    (∏' n : ℕ, (1 - z * q ^ n)) ≠ 0 ↔ ∀ n, qPochhammer z q n ≠ 0 := by
  constructor
  · intro h n
    rw [tprod_one_sub_mul_pow_eq_qPochhammer_mul hq z n] at h
    exact left_ne_zero_of_mul h
  · intro h
    simp only [sub_eq_add_neg]
    refine tprod_one_add_ne_zero_of_summable (fun n ↦ ?_) ?_
    · rw [← sub_eq_add_neg]
      exact right_ne_zero_of_mul (qPochhammer_succ z q n ▸ h (n + 1))
    · simpa [norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖z‖

/-- Reciprocal finite q-products converge to the reciprocal infinite product.
The finite products can be supplied by any sequence of units with the prescribed values. -/
theorem tendsto_inv_qPochhammer_units {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) {u : ℕ → 𝕜ˣ} (hu : ∀ n, (u n : 𝕜) = qPochhammer z q n) :
    Tendsto (fun n ↦ ↑((u n)⁻¹) : ℕ → 𝕜) atTop (𝓝 (∏' n : ℕ, (1 - z * q ^ n))⁻¹) := by
  simp only [Units.val_inv_eq_inv_val, hu]
  refine (tendsto_qPochhammer_atTop hq z).inv₀ ?_
  refine (tprod_one_sub_mul_pow_ne_zero_iff hq z).2 fun n ↦ ?_
  rw [← hu]
  exact (u n).ne_zero

end TauCeti
