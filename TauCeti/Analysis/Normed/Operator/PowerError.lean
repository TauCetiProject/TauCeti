/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Ring.GeomSum

/-!
# Bounds for powers of an operator, and for the iterates of two operators along an orbit

Let `c` and `e` be bounded operators on a seminormed space and `x` a vector. If the powers
`c ^ k`, `k < n`, are bounded by `K` and the one-step error `c y - e y` is at most `δ` at every
point `y = e ^ k x`, `k < n`, of the `e`-orbit of `x`, then
`‖c ^ n x - e ^ n x‖ ≤ n K δ` (`ContinuousLinearMap.norm_pow_apply_sub_pow_apply_le`).

The proof applies each term of the telescoping identity
`c ^ n - e ^ n = ∑_{k < n} c ^ (n - 1 - k) * (c - e) * e ^ k`
(`TauCeti.sum_range_pow_mul_sub_mul_pow`) to `x`. Only the errors along the single orbit of `x`
enter, not the operator norm of `c - e`. For a time-stepping scheme `c = C τ` approximating the
exact step `e = S τ` of an evolution, this is the estimate that turns a bound on the local
(one-step) error into a bound on the global error after `n` steps.

The powers of a single operator with `‖c‖ ≤ K` satisfy `‖c ^ n‖ ≤ K ^ n` for every `n`, also on the
trivial space (`ContinuousLinearMap.norm_pow_le_pow`).

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, 1996, Theorem 4.2 (stated there without proof).
-/

public section

namespace ContinuousLinearMap

open Finset

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An operator with `‖S‖ ≤ c` satisfies `‖S ^ n‖ ≤ c ^ n` for every `n`, also on the trivial space,
where Mathlib's `norm_pow_le` does not apply. -/
theorem norm_pow_le_pow {S : E →L[𝕜] E} {c : ℝ} (hS : ‖S‖ ≤ c) (n : ℕ) : ‖S ^ n‖ ≤ c ^ n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [pow_zero, pow_zero, one_def]
    exact norm_id_le
  · exact (norm_pow_le' S hn).trans (pow_le_pow_left₀ (norm_nonneg S) hS n)

/-- **Accumulation of one-step errors.** If `‖c ^ k‖ ≤ K` for `k < n` and
`‖c (e ^ k x) - e (e ^ k x)‖ ≤ δ` for `k < n`, then `‖c ^ n x - e ^ n x‖ ≤ n * (K * δ)`. -/
theorem norm_pow_apply_sub_pow_apply_le (c e : E →L[𝕜] E) (x : E) (n : ℕ) {K δ : ℝ}
    (hc : ∀ k < n, ‖c ^ k‖ ≤ K) (he : ∀ k < n, ‖c ((e ^ k) x) - e ((e ^ k) x)‖ ≤ δ) :
    ‖(c ^ n) x - (e ^ n) x‖ ≤ n * (K * δ) := by
  have hterm : ∀ k ∈ range n, ‖(c ^ k * (c - e) * e ^ (n - 1 - k)) x‖ ≤ K * δ := fun k hk ↦ by
    have hk : k < n := mem_range.mp hk
    have hj : n - 1 - k < n := by omega
    calc ‖(c ^ k * (c - e) * e ^ (n - 1 - k)) x‖
        = ‖(c ^ k) (c ((e ^ (n - 1 - k)) x) - e ((e ^ (n - 1 - k)) x))‖ := by
          simp only [mul_apply_eq_comp, sub_apply]
      _ ≤ ‖c ^ k‖ * ‖c ((e ^ (n - 1 - k)) x) - e ((e ^ (n - 1 - k)) x)‖ := le_opNorm _ _
      _ ≤ K * δ := mul_le_mul (hc k hk) (he _ hj) (norm_nonneg _)
          ((norm_nonneg _).trans (hc k hk))
  calc ‖(c ^ n) x - (e ^ n) x‖ = ‖∑ k ∈ range n, (c ^ k * (c - e) * e ^ (n - 1 - k)) x‖ := by
        rw [← sum_apply, TauCeti.sum_range_pow_mul_sub_mul_pow, sub_apply]
    _ ≤ ∑ k ∈ range n, ‖(c ^ k * (c - e) * e ^ (n - 1 - k)) x‖ := norm_sum_le _ _
    _ ≤ n * (K * δ) := by
        simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hterm

end ContinuousLinearMap
