/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Log.ScaledExp

/-!
# Isolated vertices of `G(n, p)` near the threshold `log n / n`

The mean number `n (1 - p) ^ (n - 1)` of isolated vertices of the binomial random graph `G(V, p)` on
`n` vertices is of constant order when `p` is within `O(1 / n)` of `log n / n`, the threshold for
connectivity. The position of `p` in this window is measured by `n p - log n`. The graphs live on
finite vertex types `V i` indexed along any filter.

## Main results

* `SimpleGraph.tendsto_integral_isolatedCount_nhds_exp_neg`: if `n → ∞` and `n p - log n → c`, the
  mean tends to `e^(-c)`.

## References

* P. Erdős and A. Rényi, *On random graphs I*, Publicationes Mathematicae Debrecen 6 (1959),
  290–297.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped Topology

namespace SimpleGraph

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-- **The mean number of isolated vertices in the window.** If `n → ∞` and `n p - log n → c`, the
mean number of isolated vertices of `G(V, p)` tends to `e^(-c)`. -/
theorem tendsto_integral_isolatedCount_nhds_exp_neg {c : ℝ}
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l (𝓝 c)) :
    Tendsto (fun i ↦ ∫ G, (G.isolatedCount : ℝ) ∂G(V i, p i)) l (𝓝 (exp (-c))) := by
  simp_rw [integral_isolatedCount]
  -- The mean is close to `n e^(-n p)`, which is `e^(-(n p - log n))`.
  have hlim : Tendsto (fun i ↦ Fintype.card (V i) * exp (-(Fintype.card (V i) * p i))) l
      (𝓝 (exp (-c))) := by
    refine h.neg.rexp.congr' ?_
    filter_upwards [hV.eventually_gt_atTop 0] with i hi
    have hi' : (0 : ℝ) < Fintype.card (V i) := Nat.cast_pos.2 hi
    rw [← mul_div_cancel₀ (exp (-(_ - _))) hi'.ne', ← exp_neg_log_add hi', add_sub_cancel]
  have hx : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l atTop :=
    tendsto_atTop_of_isBoundedUnder_sub_log (tendsto_natCast_atTop_atTop.comp hV)
      h.isBoundedUnder_ge
  refine (tendsto_iff_of_dist ?_).2 hlim
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) (g := fun i ↦
    (2 * (Fintype.card (V i) * p i) + (Fintype.card (V i) * p i) ^ 2) *
      exp (-(Fintype.card (V i) * p i))) ?_
  · rw [Real.dist_eq]
    exact abs_mul_one_sub_pow_sub_mul_exp_neg_le (nonneg (p i)) (le_one (p i)) _
  · have h₁ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
    have h₂ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx
    simpa [Function.comp_def, add_mul, mul_assoc] using (h₁.const_mul 2).add h₂

end SimpleGraph
