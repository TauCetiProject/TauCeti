/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Coefficients of elements of `ℓᵖ` in extended norms

For `0 < p < ∞`, a family of coefficients `a i ∈ E i` belongs to `ℓᵖ` exactly when the sum
`∑ᵢ ‖a i‖ₑ ^ p`, taken in `[0, ∞]`, is finite. For `1 ≤ p < ∞` the `p`-th root of the sum is then
the extended norm of the element `lp.ofCoeffs p a` of `ℓᵖ` with these coefficients.

## Main results

* `TauCeti.memℓp_iff_tsum_eNorm_rpow_ne_top`: membership in `ℓᵖ` as finiteness of a sum in
  `[0, ∞]`.
* `lp.eNorm_ofCoeffs`: the extended norm of an element of `ℓᵖ` given by its coefficients.
-/

public section

open scoped ENNReal

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- For `0 < p < ∞`, a family of coefficients belongs to `ℓᵖ` if and only if the sum of the `p`-th
powers of its extended norms is finite. -/
theorem TauCeti.memℓp_iff_tsum_eNorm_rpow_ne_top (hp : 0 < p.toReal) {a : ∀ i, E i} :
    Memℓp a p ↔ ∑' i, ‖a i‖ₑ ^ p.toReal ≠ ∞ := by
  rw [memℓp_gen_iff hp, ← ENNReal.tsum_ofReal_ne_top_iff fun i ↦ by positivity]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- For `1 ≤ p < ∞`, the extended norm of the element of `ℓᵖ` with coefficients `a` is the `p`-th
root of the sum of the `p`-th powers of the extended norms of the coefficients. -/
theorem lp.eNorm_ofCoeffs [Fact (1 ≤ p)] (hp : 0 < p.toReal) {a : ∀ i, E i} (ha : Memℓp a p) :
    ‖ofCoeffs p a‖ₑ = (∑' i, ‖a i‖ₑ ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [← ENNReal.rpow_rpow_inv hp.ne' ‖ofCoeffs p a‖ₑ, enorm_rpow_eq_tsum hp]
  simp only [ofCoeffs_apply ha]
