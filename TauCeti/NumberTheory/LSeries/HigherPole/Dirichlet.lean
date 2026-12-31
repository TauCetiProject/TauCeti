/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.LSeries.HigherPole.PoleBoundary
public import TauCeti.NumberTheory.LSeries.Summatory.Asymptotics
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.FiniteModification
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.HigherPole.Unsmoothing
import TauCeti.NumberTheory.LSeries.Summatory.Mellin

/-!
# Delange's higher-pole counting theorem for Dirichlet series

Let `a > 0`, let `c : ℕ → ℝ` be eventually nonnegative, and let `∑ c n n ^ (-s)` converge to
`F s` on `Re s > a`, where `PoleBoundary F a k A`. Then
`∑_{1 ≤ n ≤ X} c n / (X ^ a * (log X) ^ k) → A / (a * k!)` as `X → ∞`
(`TauCeti.HigherPoleTauberian.delangeDirichlet_positiveAbscissa`). At `a = 1` this reads
`∑_{1 ≤ n ≤ X} c n / (X * (log X) ^ k) → A / k!` (`TauCeti.HigherPoleTauberian.delangeDirichlet`).

The factor `1 / a` comes from the Laplace transform `F(s) / s` of `t ↦ S_c(exp t)`
(`TauCeti.hasLaplace_logSummatory_ofReal`), fed into `TauCeti.HigherPoleTauberian.delangeLaplace`.
Finitely many negative coefficients are absorbed by `LSeriesHasSum.congr_finset`, since the
finite Dirichlet polynomial correction is entire (`LSeries.differentiable_sum_term`), and by
`TauCeti.LSeries.tendsto_summatory_div_rpow_mul_log_pow_ite_lt_iff`.

## References

* H. Delange, *Généralisation du théorème de Ikehara*, Ann. Sci. École Norm. Sup. (3) **71**
  (1954), 213–242: Theorem III, §5.2.1, pp. 235–238.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.HigherPoleTauberian

/-- **Delange's higher-pole counting theorem at a positive abscissa.** Let `a > 0`, let `c : ℕ → ℝ`
be eventually nonnegative, and suppose `∑ c n n ^ (-s)` converges to `F s` for `Re s > a` with
`PoleBoundary F a k A`. Then
`∑_{1 ≤ n ≤ X} c n / (X ^ a * (log X) ^ k) → A / (a * k!)` as `X → ∞`.
No sign hypothesis on `A` is needed. See Delange (1954), Theorem III, §5.2.1. -/
theorem delangeDirichlet_positiveAbscissa {c : ℕ → ℝ} {F : ℂ → ℂ} {a A : ℝ} {k : ℕ}
    (ha : 0 < a) (hc : ∀ᶠ n in atTop, 0 ≤ c n)
    (hF : ∀ s : ℂ, a < s.re → LSeriesHasSum (fun n ↦ (c n : ℂ)) s (F s))
    (hboundary : PoleBoundary F a k A) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 (A / (a * k.factorial))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  let b : ℕ → ℝ := fun n ↦ if n < N then 0 else c n
  let P : ℂ → ℂ := fun s ↦
    ∑ n ∈ Finset.range N, LSeries.term ((fun n ↦ (b n : ℂ)) - fun n ↦ (c n : ℂ)) s n
  have hb0 : ∀ n > 0, 0 ≤ b n := fun n _ ↦ by
    by_cases hn : n < N
    · simp [b, hn]
    · simpa [b, hn] using hN n (not_lt.mp hn)
  have hPbd : PoleBoundary P a k 0 := poleBoundary_of_analyticOnNhd
    (fun s _ ↦ (LSeries.differentiable_sum_term _ (Finset.range N)).analyticAt s) k
  have hbd : PoleBoundary (fun s ↦ F s + P s) a k A := by
    simpa only [add_zero] using hboundary.add hPbd
  have hbF : ∀ s : ℂ, a < s.re → LSeriesHasSum (fun n ↦ (b n : ℂ)) s (F s + P s) :=
    fun s hs ↦ (hF s hs).congr_finset (Finset.range N) fun n _ hn ↦ by
      simp [b, Finset.mem_range.not.mp hn]
  -- Delange's Laplace theorem for `t ↦ S_b(exp t)`, whose transform is `(F + P)(s) / s`.
  have hlap : Tendsto (fun t : ℝ ↦ logSummatory b t / (Real.exp (a * t) * t ^ k))
      atTop (𝓝 ((A / a) / k.factorial)) :=
    delangeLaplace ((logSummatory_mono hb0).monotoneOn _) (fun t _ ↦ logSummatory_nonneg hb0 t)
      (fun s hs ↦ hasLaplace_logSummatory_ofReal (ha.trans hs) (hbF s hs)) (hbd.div_id ha)
  rw [div_div] at hlap
  refine (LSeries.tendsto_summatory_div_rpow_mul_log_pow_ite_lt_iff (f := fun _ ↦ 0) (Or.inl ha)
    N).mp ((hlap.comp Real.tendsto_log_atTop).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  have hupd : Function.update b 0 0 = fun n ↦ if n = 0 then 0 else if n < N then 0 else c n :=
    funext fun n ↦ Function.update_apply b 0 0 n
  simp only [Function.comp_apply]
  rw [logSummatory_log hX, hupd, mul_comm a, ← Real.rpow_def_of_pos hX]

/-- **Delange's higher-pole counting theorem at abscissa one.** Let `c : ℕ → ℝ` be eventually
nonnegative, and suppose `∑ c n n ^ (-s)` converges to `F s` for `Re s > 1` with
`PoleBoundary F 1 k A`. Then `∑_{1 ≤ n ≤ X} c n / (X * (log X) ^ k) → A / k!` as `X → ∞`.
This is the case `a = 1` of `delangeDirichlet_positiveAbscissa`, with the scale written
without `Real.rpow`. See Delange (1954), Theorem III, §5.2.1. -/
theorem delangeDirichlet {c : ℕ → ℝ} {F : ℂ → ℂ} {A : ℝ} {k : ℕ}
    (hc : ∀ᶠ n in atTop, 0 ≤ c n)
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (c n : ℂ)) s (F s))
    (hboundary : PoleBoundary F 1 k A) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X /
      (X * Real.log X ^ k)) atTop (𝓝 (A / k.factorial)) := by
  simpa only [Real.rpow_one, one_mul] using
    delangeDirichlet_positiveAbscissa one_pos hc hF hboundary

end TauCeti.HigherPoleTauberian
