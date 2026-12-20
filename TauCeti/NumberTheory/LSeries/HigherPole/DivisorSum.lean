/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

import TauCeti.NumberTheory.LSeries.HigherPole.Dirichlet
import TauCeti.NumberTheory.LSeries.Zeta.Pow

/-!
# The leading term of the sums of the generalized divisor function

For `k : ℕ` the Dirichlet-convolution power `ζ ^ (k + 1)` of the arithmetic function
`ArithmeticFunction.zeta` counts the ordered factorizations of `n` into `k + 1` factors. Its
Dirichlet series is the power `ζ(s) ^ (k + 1)` of the Riemann zeta function, which has a pole of
order `k + 1` at `s = 1` with leading coefficient `1`. Delange's theorem then gives
`∑_{n ≤ X} (ζ ^ (k + 1)) n ∼ X (log X) ^ k / k!`.

## Main results

* `ArithmeticFunction.tendsto_sum_Ioc_zeta_pow_succ_div`: the limit of the ratio, as the real
  number `X` tends to infinity.

## References

* H. Delange, *Généralisation du théorème de Ikehara*, Ann. Sci. École Norm. Sup. (3) **71**
  (1954), 213–242: Theorem III, §5.2.1, pp. 235–238.
-/

public section

open Filter Finset
open scoped ArithmeticFunction.zeta Topology

namespace ArithmeticFunction

/-- The sums of the `(k + 1)`-fold divisor function satisfy
`∑_{n ≤ X} (ζ ^ (k + 1)) n / (X (log X) ^ k) → 1 / k!` as `X → ∞`. -/
theorem tendsto_sum_Ioc_zeta_pow_succ_div (k : ℕ) :
    Tendsto (fun X : ℝ ↦ (∑ n ∈ Ioc 0 ⌊X⌋₊, ((ζ ^ (k + 1)) n : ℝ)) / (X * Real.log X ^ k)) atTop
      (𝓝 (k.factorial : ℝ)⁻¹) := by
  have h := TauCeti.HigherPoleTauberian.delangeDirichlet_positiveAbscissa
    (c := fun n ↦ ((ζ ^ (k + 1)) n : ℝ)) one_pos (.of_forall fun n ↦ Nat.cast_nonneg _)
    (fun s hs ↦ by simpa using LSeriesHasSum_zeta_pow (k + 1) hs)
    (TauCeti.HigherPoleTauberian.poleBoundary_riemannZeta_pow k)
  rw [one_mul, one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  rw [Real.rpow_one, TauCeti.summatory_apply]
  congr 1
  symm
  refine sum_subset_zero_on_sdiff (fun n hn ↦ ?_) (fun n hn ↦ ?_) fun n hn ↦
    (ite_eq_right (mem_Ioc.mp hn).1.ne').symm
  · rw [TauCeti.mem_normLE]
    exact (Nat.le_floor_iff hX).mp (mem_Ioc.mp hn).2
  · simp only [Finset.mem_sdiff, TauCeti.mem_normLE, ← Nat.le_floor_iff hX, mem_Ioc, not_and] at hn
    exact ite_eq_left (by_contra fun h0 ↦ hn.2 (Nat.pos_of_ne_zero h0) hn.1)

end ArithmeticFunction
