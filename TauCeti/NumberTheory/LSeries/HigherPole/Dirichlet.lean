/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.LSeries.HigherPole.PoleBoundary
public import TauCeti.Order.Northcott.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.LSeries.HigherPole.Unsmoothing
import TauCeti.NumberTheory.LSeries.Summatory.Asymptotics
import TauCeti.NumberTheory.LSeries.Summatory.Mellin
import TauCeti.NumberTheory.LSeries.Zeta.Pow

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

The factor `1 / a` comes from the ordinary Laplace transform `F(s) / s` of the logarithmic counting
function `t ↦ S_c(exp t)` (`TauCeti.hasLaplace_logSummatory_ofReal`). Finitely many negative
coefficients are absorbed by subtracting a finite Dirichlet polynomial (which is entire and leaves
`PoleBoundary` unchanged) and applying
`TauCeti.LSeries.tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq`.

## Main results

* `TauCeti.HigherPoleTauberian.delangeDirichlet_positiveAbscissa`: higher-pole counting at any
  positive abscissa `a > 0`, for eventually nonnegative coefficients and any real leading
  coefficient `A`.
* `TauCeti.HigherPoleTauberian.delangeDirichlet`: specialization to abscissa `a = 1`.
* `TauCeti.HigherPoleTauberian.delangeDirichlet_positiveAbscissa_nat`: natural-cutoff form
  `∑ n ∈ Finset.Icc 1 N, c n ~ (A / (a * k!)) N ^ a (log N) ^ k`.
* `TauCeti.HigherPoleTauberian.lowerPole_perturbation`: a signed perturbation eventually dominated
  by a Dirichlet series with a pole of strictly lower order `l < k` does not change the normalized
  asymptotic at scale `X ^ a (log X) ^ k`.
* `TauCeti.HigherPoleTauberian.zetaPow_counting`: for every `k : ℕ`, the partial sums of the
  `(k + 1)`-fold divisor function `d_(k+1) = ζ ^ (k + 1)` satisfy
  `S_{d_(k+1)}(X) / (X * (log X) ^ k) → 1 / k!`.
* `TauCeti.HigherPoleTauberian.tendsto_sum_Icc_card_divisors_div`: the `k = 1` divisor-sum test
  `(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (n.divisors.card : ℝ)) / (X * log X) → 1`.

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

/-! ### Finite Dirichlet polynomials and nonnegativity reduction -/

/-- A finite Dirichlet polynomial `s ↦ ∑_{n < N} LSeries.term c s n` is entire. -/
private theorem analyticOnNhd_dirichletPoly (c : ℕ → ℝ) (N : ℕ) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∑ n ∈ Finset.range N, LSeries.term (fun n ↦ (c n : ℂ)) s n) univ := by
  refine fun s _ ↦ Finset.analyticAt_fun_sum (Finset.range N) fun n _ ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [LSeries.term_zero] using analyticAt_const
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hterm : (fun z : ℂ ↦ LSeries.term (fun m ↦ (c m : ℂ)) z n) =
        fun z : ℂ ↦ (c n : ℂ) * Complex.exp (-(Complex.log (n : ℂ) * z)) := by
      funext z
      rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hn', div_eq_mul_inv,
        Complex.exp_neg]
    rw [hterm]
    exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).neg.cexp)

/-- Zeroing out the coefficients below `N` subtracts the corresponding finite Dirichlet polynomial
from the sum of the series. -/
private theorem LSeriesHasSum_ite_lt (c : ℕ → ℝ) (N : ℕ) {s F : ℂ}
    (hF : LSeriesHasSum (fun n ↦ (c n : ℂ)) s F) :
    LSeriesHasSum (fun n ↦ ((if n < N then (0 : ℝ) else c n : ℝ) : ℂ)) s
      (F - ∑ n ∈ Finset.range N, LSeries.term (fun n ↦ (c n : ℂ)) s n) := by
  let P : ℂ := ∑ n ∈ Finset.range N, LSeries.term (fun n ↦ (c n : ℂ)) s n
  have hP : HasSum (fun n ↦ if n < N then LSeries.term (fun n ↦ (c n : ℂ)) s n else 0) P := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (s := Finset.range N)
      (f := fun n ↦ if n < N then LSeries.term (fun n ↦ (c n : ℂ)) s n else 0)
      fun n hn ↦ by simp [Finset.mem_range.not.mp hn]
    have hsum : ∑ n ∈ Finset.range N,
        (if n < N then LSeries.term (fun n ↦ (c n : ℂ)) s n else 0) = P :=
      Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
    rwa [hsum] at h
  refine (hF.sub hP).congr_fun fun n ↦ ?_
  by_cases hn : n < N <;> simp [hn, LSeries.term_def]

/-- Nonnegative-coefficient core of `delangeDirichlet_positiveAbscissa`: pass from `LSeriesHasSum`
and `PoleBoundary` to `delangeLaplace` via `hasLaplace_logSummatory_ofReal` and
`PoleBoundary.div_id`, then substitute `t = log X`. -/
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
  have hupd : Function.update c 0 0 = fun n ↦ if n = 0 then 0 else c n := by
    funext n
    by_cases hn : n = 0 <;> simp [hn]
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
  let P : ℂ → ℂ := fun s ↦ ∑ n ∈ Finset.range N, LSeries.term (fun n ↦ (c n : ℂ)) s n
  have hb0 : ∀ n > 0, 0 ≤ b n := fun n _ ↦ by
    by_cases hn : n < N
    · simp [b, hn]
    · simpa [b, hn] using hN n (not_lt.mp hn)
  have hPbd : PoleBoundary P a k 0 :=
    poleBoundary_of_analyticOnNhd ((analyticOnNhd_dirichletPoly c N).mono (subset_univ _)) k
  have hbd : PoleBoundary (fun s ↦ F s - P s) a k A := by
    simpa only [sub_zero] using hboundary.sub hPbd
  have hlim := delangeDirichlet_positiveAbscissa_of_nonneg ha hb0
    (fun s hs ↦ LSeriesHasSum_ite_lt c N (hF s hs)) hbd
  have hbc : b =ᶠ[cofinite] c := by
    refine Nat.cofinite_eq_atTop.symm ▸ eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    simp [b, not_lt.mpr hn]
  exact TauCeti.LSeries.tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq
    (Or.inl ha) hbc hlim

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

/-- A sequence whose partial sums are `O(X ^ a * (log X) ^ l)` contributes `o(X ^ a * (log X) ^ k)`
whenever `l < k`, so dominating `|d n - c n|` everywhere at positive indices preserves a limit at
scale `X ^ a * (log X) ^ k`. -/
private theorem lowerPole_perturbation_of_forall {c d b : ℕ → ℝ} {a B C : ℝ} {k l : ℕ}
    (hlk : l < k) (hbound : ∀ n > 0, |d n - c n| ≤ b n)
    (hb : Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else b n) X / (X ^ a * Real.log X ^ l)) atTop (𝓝 B))
    (hc : Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else c n) X / (X ^ a * Real.log X ^ k)) atTop (𝓝 C)) :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else d n) X / (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
  have hlog_inv : Tendsto (fun X : ℝ ↦ (Real.log X ^ (k - l))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hlk)).comp Real.tendsto_log_atTop)
  have hb_zero : Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else b n) X / (X ^ a * Real.log X ^ k)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun X : ℝ ↦ (summatory (fun n : ℕ ↦ n)
        (fun n ↦ if n = 0 then 0 else b n) X / (X ^ a * Real.log X ^ l)) *
        (Real.log X ^ (k - l))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb.mul hlog_inv
    refine hmul.congr' ?_
    filter_upwards with X
    rw [← div_eq_mul_inv, div_div, mul_assoc, ← pow_add, Nat.add_sub_of_le hlk.le]
  have hdiff_zero : Tendsto (fun X : ℝ ↦
      (summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else d n) X -
        summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X) /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb_zero
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hden : 0 < X ^ a * Real.log X ^ k :=
      mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hX) a) (pow_pos (Real.log_pos hX) k)
    rw [norm_div, Real.norm_of_nonneg hden.le]
    refine div_le_div_of_nonneg_right ?_ hden.le
    refine norm_summatory_sub_le (fun n : ℕ ↦ n) (fun n ↦ ?_) X
    by_cases hn0 : n = 0
    · simp [hn0]
    · simpa only [hn0, ↓reduceIte, Real.norm_eq_abs] using hbound n (Nat.pos_of_ne_zero hn0)
  have hadd : Tendsto (fun X : ℝ ↦
      summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X /
        (X ^ a * Real.log X ^ k) +
      (summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else d n) X -
        summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X) /
        (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
    simpa only [add_zero] using hc.add hdiff_zero
  exact hadd.congr fun X ↦ by rw [← add_div, add_sub_cancel]

/-- **Lower-pole perturbation.** A signed perturbation `d` of `c` eventually dominated
coefficientwise by a sequence `b` whose Dirichlet series has a pole of strictly lower order
`l + 1 < k + 1` at `a > 0` does not change the normalized asymptotic at scale
`X ^ a * (log X) ^ k`.

Nonnegativity of `b` is eventually derived from `|d n - c n| ≤ b n`, and no sign condition on `B`
is needed. -/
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
  have hbb' : b =ᶠ[cofinite] b' := Nat.cofinite_eq_atTop.symm ▸
    eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [b', not_lt.mpr hn]⟩
  have hb'_lim : Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else b' n) X / (X ^ a * Real.log X ^ l))
      atTop (𝓝 (B / (a * l.factorial))) :=
    TauCeti.LSeries.tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq (Or.inl ha) hbb'
      (delangeDirichlet_positiveAbscissa ha hb_nonneg hG hboundary)
  have hbd' : ∀ n > 0, |d' n - c n| ≤ b' n := fun n _ ↦ by
    by_cases hn : n < N
    · simp [d', b', hn]
    · simpa [d', b', hn] using hN n (not_lt.mp hn)
  have hd'_lim := lowerPole_perturbation_of_forall hlk hbd' hb'_lim hc
  have hd'd : d' =ᶠ[cofinite] d := Nat.cofinite_eq_atTop.symm ▸
    eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [d', not_lt.mpr hn]⟩
  exact TauCeti.LSeries.tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq
    (Or.inl ha) hd'd hd'_lim

/-! ### Zeta-power divisor-sum asymptotics -/

/-- **Divisor-sum asymptotic from powers of `ζ`.** For every `k : ℕ`, the partial sums of the
`(k + 1)`-fold divisor function `d_(k+1) = ζ ^ (k + 1)` satisfy
`∑_{1 ≤ n ≤ X} d_(k+1)(n) / (X * (log X) ^ k) → 1 / k!` as `X → ∞`.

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

/-- **Divisor-sum asymptotic (`k = 1`).** The number of divisors summed over `1 ≤ n ≤ X` satisfies
`(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (n.divisors.card : ℝ)) / (X * log X) → 1` as `X → ∞`. -/
theorem tendsto_sum_Icc_card_divisors_div :
    Tendsto (fun X : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (n.divisors.card : ℝ)) / (X * Real.log X)) atTop (𝓝 1) := by
  have h := zetaPow_counting 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  refine h.congr fun X ↦ ?_
  rw [summatory_id_eq_sum_Icc (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsq : (ArithmeticFunction.zeta ^ 2 : ArithmeticFunction ℕ) n = n.divisors.card := by
    rw [sq, show (ArithmeticFunction.zeta : ArithmeticFunction ℕ) * ArithmeticFunction.zeta =
        ArithmeticFunction.sigma 0 by
      simpa only [ArithmeticFunction.pow_zero_eq_zeta] using
        (ArithmeticFunction.zeta_mul_pow_eq_sigma (k := 0)),
      ArithmeticFunction.sigma_zero_apply]
  exact_mod_cast hsq

end TauCeti.HigherPoleTauberian
