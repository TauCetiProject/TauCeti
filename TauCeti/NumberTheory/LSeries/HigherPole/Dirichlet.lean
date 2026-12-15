/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.LSeries.HigherPole.PoleBoundary
public import TauCeti.Order.Northcott.Basic
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.FiniteModification
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.HigherPole.Unsmoothing
import TauCeti.NumberTheory.LSeries.Summatory.Asymptotics
import TauCeti.NumberTheory.LSeries.Summatory.Mellin
import TauCeti.NumberTheory.LSeries.Zeta.Pow
import TauCeti.Order.Northcott.Perturbation

/-!
# Delange's higher-pole Tauberian theorems for Dirichlet series

This file translates Delange's Laplace-transform Tauberian theorem
(`TauCeti.HigherPoleTauberian.delangeLaplace`) to partial sums of Dirichlet series, proves the
lower-pole perturbation principle, and tests the factorial normalisation on powers of the Riemann
zeta function.

Let `c : ℕ → ℝ` be eventually nonnegative, let `a > 0`, and suppose that the Dirichlet series
`∑ c n n ^ (-s)` converges to `F s` on the open half-plane `Re s > a`, where `F` satisfies
`PoleBoundary F a k A` (holomorphic continuation across `Re s = a` except for a pole of order at
most `k + 1` at `a` with leading coefficient `A`). Then the inclusive positive-index partial sums
`S_c(X) = ∑_{1 ≤ n ≤ X} c n` satisfy

  `S_c(X) / (X ^ a * (log X) ^ k) → A / (a * k!)` as `X → ∞`.

## Main results

* `TauCeti.HigherPoleTauberian.delangeDirichlet_positiveAbscissa`: higher-pole counting at any
  positive abscissa `a > 0`, for eventually nonnegative coefficients and any real leading
  coefficient `A`.
* `TauCeti.HigherPoleTauberian.delangeDirichlet`: specialization to abscissa `a = 1`.
* `TauCeti.HigherPoleTauberian.delangeDirichlet_positiveAbscissa_nat`: natural-cutoff form
  `(∑ n ∈ Finset.Icc 1 N, c n) / (N ^ a * (log N) ^ k) → A / (a * k!)` as `N → ∞` through `ℕ`.
* `TauCeti.HigherPoleTauberian.lowerPole_perturbation`: a signed perturbation eventually
  dominated coefficientwise by a sequence whose Dirichlet series has at most a pole of order
  `l + 1 < k + 1` at `a > 0` does not change the normalized asymptotic at scale
  `X ^ a (log X) ^ k`.
* `TauCeti.HigherPoleTauberian.zetaPow_counting`: for every `k : ℕ`, the partial sums of the
  `(k + 1)`-fold divisor function `d_(k+1) = ζ ^ (k + 1)` satisfy
  `S_{d_(k+1)}(X) / (X * (log X) ^ k) → 1 / k!`.

## Implementation notes

The factor `1 / a` comes from the ordinary Laplace transform `F(s) / s` of the logarithmic counting
function `t ↦ S_c(exp t)` (`TauCeti.hasLaplace_logSummatory_ofReal`). Finitely many negative
coefficients are absorbed via `LSeriesHasSum.congr_finset` (the finite Dirichlet polynomial
correction is entire by `LSeries.differentiable_sum_term`, leaving `PoleBoundary` unchanged) and
`TauCeti.LSeries.tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq`.

## References

* H. Delange, *Généralisation du théorème de Ikehara*, Ann. Sci. École Norm. Sup. (3) **71**
  (1954), 213–242: Theorem III, §5.2.1, pp. 235–238.
* M. M. Wood, *Nonabelian Cohen–Lenstra moments*, Duke Math. J. **168** (2019), 377–427: §7,
  pp. 416–417.
-/

public section

open Complex Filter Set
open scoped Topology

namespace TauCeti.HigherPoleTauberian

/-! ### Cutoff transfer and nonnegativity reduction -/

-- proof-specific: factors the three cutoff-below-N transfers in `delangeDirichlet_positiveAbscissa`
-- and `lowerPole_perturbation`, explicitly bridging `summatory (fun n : ℕ ↦ n)` to `summatory id`.
/-- For `a > 0`, replacing the coefficients below `N` by arbitrary values does not change whether
the positive-index summatory function divided by `X ^ a * (log X) ^ k` tends to `C`. -/
private theorem tendsto_summatory_ite_lt_iff {f g : ℕ → ℝ} {a C : ℝ} {k : ℕ}
    (ha : 0 < a) (N : ℕ) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else if n < N then f n else g n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C) ↔
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else g n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
  have hnorm (X : ℝ) : normLE (fun n : ℕ ↦ n) X = normLE id X := by
    ext n
    simp only [mem_normLE, id_eq]
  have hsum (w : ℕ → ℝ) (X : ℝ) :
      summatory (fun n : ℕ ↦ n) w X = summatory id w X := by
    rw [summatory_apply, summatory_apply, hnorm]
  have heq : (fun n ↦ if n < N then f n else g n) =ᶠ[cofinite] g := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [not_lt.mpr hn]
  constructor <;> intro h
  · exact (TauCeti.LSeries.tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq
      (Or.inl ha) heq (h.congr fun X ↦ by rw [hsum])).congr fun X ↦ by rw [← hsum]
  · exact (TauCeti.LSeries.tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq
      (Or.inl ha) heq.symm (h.congr fun X ↦ by rw [hsum])).congr fun X ↦ by rw [← hsum]

/-- The case of `delangeDirichlet_positiveAbscissa` in which `c n ≥ 0` at every positive index. -/
private theorem delangeDirichlet_positiveAbscissa_of_nonneg {c : ℕ → ℝ} {F : ℂ → ℂ}
    {a A : ℝ} {k : ℕ} (ha : 0 < a) (hc : ∀ n > 0, 0 ≤ c n)
    (hF : ∀ s : ℂ, a < s.re → LSeriesHasSum (fun n ↦ (c n : ℂ)) s (F s))
    (hboundary : PoleBoundary F a k A) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 (A / (a * k.factorial))) := by
  have hlap : Tendsto (fun t : ℝ ↦ logSummatory c t / (Real.exp (a * t) * t ^ k))
      atTop (𝓝 ((A / a) / k.factorial)) :=
    delangeLaplace ((logSummatory_mono hc).monotoneOn _) (fun t _ ↦ logSummatory_nonneg hc t)
      (fun s hs ↦ hasLaplace_logSummatory_ofReal (ha.trans hs) (hF s hs))
      (hboundary.div_id ha)
  have hcomp : Tendsto (fun X : ℝ ↦
      logSummatory c (Real.log X) / (Real.exp (a * Real.log X) * Real.log X ^ k))
      atTop (𝓝 (A / (a * k.factorial))) := by
    rw [← div_div]
    exact hlap.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  have hupd : Function.update c 0 0 = fun n ↦ if n = 0 then 0 else c n :=
    funext fun n ↦ Function.update_apply c 0 0 n
  rw [logSummatory_log hX, hupd, mul_comm a, ← Real.rpow_def_of_pos hX]

/-! ### Higher-pole Dirichlet counting theorems -/

/-- **Delange's higher-pole counting theorem at a positive abscissa.** Let `a > 0`, let `c : ℕ → ℝ`
be eventually nonnegative, and suppose `∑ c n n ^ (-s)` converges to `F s` for `Re s > a` with
`PoleBoundary F a k A`. Then
`∑_{1 ≤ n ≤ X} c n / (X ^ a * (log X) ^ k) → A / (a * k!)` as `X → ∞`.

No sign hypothesis on `A` is needed (`A = 0` corresponds to a pole of order at most `k`). See
Delange (1954), Theorem III, §5.2.1. -/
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
  have hPbd : PoleBoundary P a k 0 :=
    poleBoundary_of_analyticOnNhd
      (fun s _ ↦ (LSeries.differentiable_sum_term _ (Finset.range N)).analyticAt s) k
  have hbd : PoleBoundary (fun s ↦ F s + P s) a k A := by
    simpa only [add_zero] using hboundary.add hPbd
  have hbF : ∀ s : ℂ, a < s.re → LSeriesHasSum (fun n ↦ (b n : ℂ)) s (F s + P s) :=
    fun s hs ↦ (hF s hs).congr_finset (Finset.range N) fun n _ hn ↦ by
      simp [b, Finset.mem_range.not.mp hn]
  have hlim := delangeDirichlet_positiveAbscissa_of_nonneg ha hb0 hbF hbd
  exact (tendsto_summatory_ite_lt_iff ha N).mp hlim

/-- **Delange's higher-pole counting theorem at abscissa one.** Let `c : ℕ → ℝ` be eventually
nonnegative, and suppose `∑ c n n ^ (-s)` converges to `F s` for `Re s > 1` with
`PoleBoundary F 1 k A`. Then
`∑_{1 ≤ n ≤ X} c n / (X * (log X) ^ k) → A / k!` as `X → ∞`. -/
theorem delangeDirichlet {c : ℕ → ℝ} {F : ℂ → ℂ} {A : ℝ} {k : ℕ}
    (hc : ∀ᶠ n in atTop, 0 ≤ c n)
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (c n : ℂ)) s (F s))
    (hboundary : PoleBoundary F 1 k A) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X /
      (X * Real.log X ^ k)) atTop (𝓝 (A / k.factorial)) := by
  have h := delangeDirichlet_positiveAbscissa zero_lt_one hc hF hboundary
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards with X
  rw [Real.rpow_one]

/-- **Natural-cutoff form of Delange's counting theorem.** Under the hypotheses of
`delangeDirichlet_positiveAbscissa`,
`(∑ n ∈ Finset.Icc 1 N, c n) / (N ^ a * (log N) ^ k) → A / (a * k!)` as `N → ∞` through `ℕ`. -/
theorem delangeDirichlet_positiveAbscissa_nat {c : ℕ → ℝ} {F : ℂ → ℂ} {a A : ℝ} {k : ℕ}
    (ha : 0 < a) (hc : ∀ᶠ n in atTop, 0 ≤ c n)
    (hF : ∀ s : ℂ, a < s.re → LSeriesHasSum (fun n ↦ (c n : ℂ)) s (F s))
    (hboundary : PoleBoundary F a k A) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, c n) / ((N : ℝ) ^ a * Real.log N ^ k))
      atTop (𝓝 (A / (a * k.factorial))) := by
  have h := (delangeDirichlet_positiveAbscissa ha hc hF hboundary).comp tendsto_natCast_atTop_atTop
  refine h.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [summatory_id_eq_sum_Icc (w := fun n ↦ if n = 0 then 0 else c n) (by simp), Nat.floor_natCast]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp [Nat.ne_of_gt (Finset.mem_Icc.mp hn).1]

/-! ### Lower-pole perturbation -/

/-- **Lower-pole perturbation.** A signed perturbation `d` of `c` eventually dominated
coefficientwise by a sequence `b` whose Dirichlet series has at most a pole of order
`l + 1 < k + 1` at `a > 0` does not change the normalized asymptotic at scale
`X ^ a * (log X) ^ k`.

No sign hypothesis on `b` or `B` is needed (`B = 0` allows a pole of order at most `l`, or
analytic continuation across `Re s = a`). -/
theorem lowerPole_perturbation {c d b : ℕ → ℝ} {G : ℂ → ℂ} {a B C : ℝ} {k l : ℕ}
    (ha : 0 < a) (hlk : l < k)
    (hbound : ∀ᶠ n in atTop, |d n - c n| ≤ b n)
    (hG : ∀ s : ℂ, a < s.re → LSeriesHasSum (fun n ↦ (b n : ℂ)) s (G s))
    (hboundary : PoleBoundary G a l B)
    (hc : Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else c n) X / (X ^ a * Real.log X ^ k)) atTop (𝓝 C)) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else d n) X / (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  let d' : ℕ → ℝ := fun n ↦ if n < N then c n else d n
  let b' : ℕ → ℝ := fun n ↦ if n < N then 0 else b n
  have hb_nonneg : ∀ᶠ n in atTop, 0 ≤ b n := hbound.mono fun n hn ↦ (abs_nonneg _).trans hn
  have hb'_lim : Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else b' n) X / (X ^ a * Real.log X ^ l))
      atTop (𝓝 (B / (a * l.factorial))) :=
    (tendsto_summatory_ite_lt_iff ha N).mpr
      (delangeDirichlet_positiveAbscissa ha hb_nonneg hG hboundary)
  have hb'_bigO : summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else b' n)
      =O[atTop] fun X : ℝ ↦ X ^ a * Real.log X ^ l :=
    Asymptotics.isBigO_of_div_tendsto_nhds (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX hzero
      exact absurd hzero (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hX) a)
        (pow_pos (Real.log_pos hX) l)).ne') _ hb'_lim
  have hbd' : ∀ n : ℕ, |(if n = 0 then 0 else d' n) - (if n = 0 then 0 else c n)| ≤
      if n = 0 then 0 else b' n := fun n ↦ by
    by_cases hn0 : n = 0
    · simp [hn0]
    · by_cases hn : n < N
      · simp [hn0, d', b', hn]
      · simpa [hn0, d', b', hn] using hN n (not_lt.mp hn)
  have hd'_lim := tendsto_summatory_div_rpow_mul_log_pow_of_abs_sub_le (fun n : ℕ ↦ n)
    hlk hbd' hb'_bigO hc
  exact (tendsto_summatory_ite_lt_iff ha N).mp hd'_lim

/-! ### Zeta-power divisor-sum asymptotics -/

/-- **Divisor-sum asymptotic from powers of `ζ`.** For every `k : ℕ`, the partial sums of the
`(k + 1)`-fold divisor function `d_(k+1) = ζ ^ (k + 1)` satisfy
`∑_{1 ≤ n ≤ X} d_(k+1)(n) / (X * (log X) ^ k) → 1 / k!` as `X → ∞`.

At `k = 1`, `d_2 = ζ ^ 2` equals the divisor-count function `σ 0`
(`ArithmeticFunction.zeta_mul_pow_eq_sigma`, `ArithmeticFunction.sigma_zero_apply`), so
`zetaPow_counting 1` gives the leading asymptotic `∑_{1 ≤ n ≤ X} d_2(n) / (X * log X) → 1`.
Combined with `poleBoundary_riemannZeta_pow`, this verifies the factorial normalisation of
`delangeDirichlet` on `ζ(s) ^ (k + 1)`. -/
theorem zetaPow_counting (k : ℕ) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ ((ArithmeticFunction.zeta ^ (k + 1) : ArithmeticFunction ℕ) n : ℝ)) X /
      (X * Real.log X ^ k)) atTop (𝓝 (1 / k.factorial)) := by
  have h := delangeDirichlet
    (c := fun n ↦ ((ArithmeticFunction.zeta ^ (k + 1) : ArithmeticFunction ℕ) n : ℝ))
    (Eventually.of_forall fun n ↦ Nat.cast_nonneg _)
    (fun s hs ↦ by
      simpa only [Complex.ofReal_natCast] using
        ArithmeticFunction.LSeriesHasSum_zeta_pow (k + 1) hs)
    (poleBoundary_riemannZeta_pow k)
  refine h.congr fun X ↦ ?_
  have hzero : (fun n ↦ if n = 0 then (0 : ℝ) else
      ((ArithmeticFunction.zeta ^ (k + 1) : ArithmeticFunction ℕ) n : ℝ)) =
      fun n ↦ ((ArithmeticFunction.zeta ^ (k + 1) : ArithmeticFunction ℕ) n : ℝ) := by
    funext n
    by_cases hn : n = 0 <;> simp [hn]
  rw [hzero]

end TauCeti.HigherPoleTauberian
