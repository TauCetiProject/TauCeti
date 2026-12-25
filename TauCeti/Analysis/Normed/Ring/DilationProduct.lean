/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Products of a function along a geometric progression

For a function `L` with values in a normed ring, a bound for the products
`L(x) L(ax) ⋯ L(aʳ⁻¹x)` of `r` consecutive dilates that is uniform in `x` bounds the products
`L(x/a) L(x/a²) ⋯ L(x/aⁿ)` geometrically in the number `n / r` of blocks. This gives better growth
rates than bounding each factor by the supremum of `L`, for instance for the infinite products that
represent Fourier transforms of refinable functions.

## Main results

* `Finset.norm_prod_range_mul_div_pow_le`: the bound for `n = rq`.
-/

public section

namespace Finset

/-- If the products `L(x) L(ax) ⋯ L(aʳ⁻¹x)` are at most `D` in norm for every `x`, then
`∏_{1 ≤ k ≤ rq} L(x/aᵏ)` is at most `D^q` in norm. -/
theorem norm_prod_range_mul_div_pow_le {K A : Type*} [CommGroupWithZero K] [SeminormedCommRing A]
    [NormOneClass A] {L : K → A} {a : K} {r : ℕ} {D : ℝ}
    (hL : ∀ x, ‖∏ i ∈ range r, L (a ^ i * x)‖ ≤ D) (q : ℕ) (x : K) :
    ‖∏ k ∈ range (r * q), L (x / a ^ (k + 1))‖ ≤ D ^ q := by
  have hblock (j : ℕ) : ∏ i ∈ range r, L (x / a ^ (r * j + i + 1)) =
      ∏ i ∈ range r, L (a ^ i * (x / a ^ (r * j + r))) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    rw [show r * j + r = r * j + (r - 1 - i) + 1 + i by omega]
    rcases eq_or_ne a 0 with rfl | ha
    · simp [pow_succ, pow_add]
    · rw [pow_add _ _ i]
      field_simp
  rw [prod_range_mul_eq_prod_prod]
  calc _ ≤ ∏ j ∈ range q, ‖∏ i ∈ range r, L (x / a ^ (r * j + i + 1))‖ := norm_prod_le _ _
    _ ≤ ∏ _j ∈ range q, D :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ (hblock j).symm ▸ hL _
    _ = D ^ q := by rw [prod_const, card_range]

end Finset
