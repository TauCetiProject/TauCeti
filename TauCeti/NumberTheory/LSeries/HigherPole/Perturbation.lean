/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.Dirichlet
import TauCeti.Order.Northcott.Perturbation

/-!
# Dirichlet series perturbations dominated by a lower-order pole

A lower-order pole for a coefficientwise majorant makes the signed summatory error
negligible at a higher logarithmic scale. The majorant's growth bound comes from
`delangeDirichlet_positiveAbscissa`, and the transfer uses
`TauCeti.tendsto_summatory_div_rpow_mul_log_pow_of_abs_sub_le`.

The comparison is motivated by M. M. Wood, *Nonabelian Cohen–Lenstra moments* (2019),
§7, p. 417, where counts for a smaller group bound the contribution of non-surjective maps.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace TauCeti.HigherPoleTauberian

/-- Suppose the majorant for the absolute differences of two real coefficient sequences has
a Dirichlet series converging on `Re s > a`, with `a > 0` and boundary data
`PoleBoundary G a l B`. If `l < k`, convergence of the first summatory function divided by
`X ^ a * Real.log X ^ k` implies convergence to the same limit for the second.
Only positive indices enter the sums and the domination hypothesis. -/
theorem tendsto_summatory_div_rpow_mul_log_pow_of_lowerPole
    {c d b : ℕ → ℝ} {G : ℂ → ℂ} {a B C : ℝ} {l k : ℕ}
    (ha : 0 < a) (hlk : l < k) (hcd : ∀ n > 0, |d n - c n| ≤ b n)
    (hG : ∀ s : ℂ, a < s.re → LSeriesHasSum (fun n ↦ (b n : ℂ)) s (G s))
    (hboundary : PoleBoundary G a l B)
    (hc : Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C)) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else d n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
  have hb₀ : ∀ᶠ n in atTop, 0 ≤ b n :=
    (eventually_gt_atTop 0).mono fun n hn ↦ (abs_nonneg _).trans (hcd n hn)
  have hb := delangeDirichlet_positiveAbscissa ha hb₀ hG hboundary
  have hscale : ∀ᶠ X : ℝ in atTop, (X ^ a * Real.log X ^ l) ≠ 0 :=
    (eventually_gt_atTop 1).mono fun X hX ↦
      (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hX) a)
        (pow_pos (Real.log_pos hX) l)).ne'
  refine tendsto_summatory_div_rpow_mul_log_pow_of_abs_sub_le (fun n : ℕ ↦ n) hlk ?_
    (isBigO_of_div_tendsto_nhds (hscale.mono fun _ h hzero ↦ (h hzero).elim) _ hb) hc
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simpa only [ite_eq_right hn] using hcd n (Nat.pos_of_ne_zero hn)

end TauCeti.HigherPoleTauberian
