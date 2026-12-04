/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Consequences of Abel summation for partial sums

Mathlib's `Mathlib/NumberTheory/AbelSummation.lean` proves the summation-by-parts identity
`∑_{k ≤ x} f k c k = f x ∑_{k ≤ x} c k - ∫ f' (t) ∑_{k ≤ t} c k dt` and derives convergence
criteria from it. This file records the elementary properties of the partial-sum step function
`t ↦ ∑_{1 ≤ k ≤ t} c k` that such arguments need, and draws further consequences from growth
hypotheses on partial sums; those at the end of the file, for the weight `1 / log t` and for the
tilted weight `t ^ (1 / log z) / log t`, start their partial sums at `k = 2`, where `log k > 0`.

* **The step function.** It vanishes for `t < 1`, hence is `O(g)` near `0` for every `g`, and it
  is locally integrable on `[0, ∞)`. Together with a bound `O(t ^ r)` at infinity (see
  `Asymptotics.IsBigO.comp_natFloor_rpow`) these are the hypotheses of Mathlib's Mellin-transform
  criteria, through which the partial-summation integral of an `L`-series is studied.
* **Bounded partial sums.** For a weight that tends to zero with integrable derivative, the
  norm of the weighted sum is at most the partial-sum bound times the integral of the absolute
  derivative. The weight need not be monotone.
* **A logarithmic weight.** Mathlib's `summable_mul_of_bigO_atTop'` converts a bound on the partial
  sums of a sequence into the convergence of a weighted series, provided the weight is
  differentiable and the derivative of the weight against the partial sums admits an integrable
  majorant. This file performs that conversion once, for the weight `(t (1 + log t) ^ 3)⁻¹` and
  partial sums growing like `t log t`. The weight is written with `1 + log t` rather than `log t`
  so that it stays positive and smooth at `t = 1`, where Abel summation starts. Its derivative
  against an `O(t log t)` partial sum is `O((t (1 + log t) ^ 2)⁻¹)`, which is integrable at
  infinity by comparison with Mathlib's log-Cauchy density
  `integrableOn_Ioi_zero_inv_mul_one_add_log_sq`.
* **A power weight.** If the partial sums grow like `κ x`, then the partial sums weighted by
  `n ^ τ`, for an exponent `τ > -1`, grow like `κ x ^ (τ + 1) / (τ + 1)`. This is the step that
  moves a Tauberian conclusion for the coefficients `a n n ^ (1 - σ)` back to the coefficients
  `a n`.
* **The weight `1 / log t`.** If the partial sums `∑_{2 ≤ k ≤ t} c k` are `log t + O(1)`, with
  error at most `C` on `t ≥ 2`, then `∑_{2 ≤ k ≤ x} c k / log k = log log x + B + O(1 / log x)` for
  a constant `B`, with error at most `2 C / log x` on `x ≥ 2`. This is the partial-summation step
  from Mertens' first theorem to his second, for the coefficients `log p / p` on the primes as for
  the von Mangoldt coefficients `Λ(n) / n`. Writing `S(t) = log t + R(t)`, the main part `log t`
  integrates against `1 / (t log² t)` to `log log x`, the integral of `R(t) / (t log² t)` over
  `[2, ∞)` converges absolutely and enters `B`, and its tail beyond `x` is at most `C / log x`.
  This estimate is stated for an arbitrary measurable `S`, so that the same argument serves the
  partial sums over `ℕ` here and those over the prime ideals of a number field in
  `TauCeti.NumberTheory.LFunctions.Mertens`.
* **One-sided bounds for the weight `1 / log t`.** If the partial sums `∑_{2 ≤ k ≤ t} c k` are
  only bounded above, by `κ log t + C`, then `∑_{2 ≤ k ≤ x} c k / log k ≤ κ log log x + O(1)`, with
  an explicit constant and no sign condition on `c`, `κ` or `C`. The same holds for the tilted
  weight `t ^ (1 / log z) / log t` on `2 ≤ t ≤ z`, which is the weight of Rankin's trick at the
  exponent `1 / log z`: it is nonnegative and antitone, so Abel's inequality compares the sum with
  that of a model sequence whose partial sums are exactly `κ log n + C`, and it exceeds `1 / log t`
  by at most `2 / log z`.

## Main declarations

* `TauCeti.sum_Icc_one_natFloor_eq_zero`: `∑_{1 ≤ k ≤ t} c k = 0` for `t < 1`.
* `TauCeti.abs_sum_Icc_one_natFloor_le`: the trivial bound `|∑_{1 ≤ k ≤ t} c k| ≤ t` for
  `t ≥ 0` when `|c k| ≤ 1`.
* `TauCeti.isBigO_sum_Icc_natFloor_nhdsGT_zero`: the step function is `O(g)` as `t → 0⁺`.
* `TauCeti.locallyIntegrableOn_sum_Icc_natFloor`: the step function is locally integrable on
  `[0, ∞)`.
* `TauCeti.intervalIntegrable_mul_sum_Icc`: weighted by a function locally integrable on
  `[1, ∞)`, the step function is interval integrable between any two reals.
* `TauCeti.intervalIntegrable_natFloor_div`: `u ↦ ⌊u⌋₊ / u` is interval integrable between any
  two reals.
* `TauCeti.integral_natFloor_div`: `∫_1^y ⌊u⌋₊ / u du = ⌊y⌋₊ log y - ∑_{1 ≤ m ≤ y} log m`.
* `TauCeti.intervalIntegrable_sum_Icc_div_mul`, `TauCeti.integral_sum_Icc_div_mul`,
  `TauCeti.integral_sum_Icc_div_mul_eq_sum`,
  `TauCeti.integral_sum_Icc_div_mul_of_hasDerivAt_off_countable`: step-function integral exchange
  for `(∑_{1 ≤ n ≤ x / t} c n) * w t`.
* `TauCeti.exists_tendsto_sum_mul_and_norm_le`: the limit and norm bound for a decaying weight
  with integrable derivative against bounded coefficient partial sums.
* `TauCeti.sum_mul_eq_sub_sub_integral_mul_of_hasDerivAt`: Abel summation for weights that are
  continuous on the closed interval and have an integrable derivative in its interior.
* `TauCeti.summable_div_mul_one_add_log_cube`: if the partial sums `∑_{1 ≤ k ≤ t} u k` of a
  nonnegative sequence are `O(t log t)`, then `∑ u n / (n (1 + log n) ^ 3)` converges.
* `TauCeti.sum_Icc_rpow_mul_eq`: the exact Abel-summation identity for the weight `t ^ τ`.
* `TauCeti.tendsto_rpow_inv_mul_sum_Icc_rpow_mul`: if `x⁻¹ ∑_{1 ≤ n ≤ x} c n → κ`, then
  `(x ^ (τ + 1))⁻¹ ∑_{1 ≤ n ≤ x} n ^ τ c n → κ / (τ + 1)` for `τ > -1`.
* `TauCeti.sum_Icc_div_log_eq`: the exact Abel-summation identity for the weight `1 / log t`.
* `TauCeti.exists_abs_div_log_add_integral_sub_log_log_sub_le`: if a measurable `S` satisfies
  `S(t) = log t + O(1)`, then `S(x) / log x + ∫_2^x S(t) / (t log² t) dt` is
  `log log x + B + O(1 / log x)`.
* `TauCeti.exists_abs_sum_Icc_div_log_sub_log_log_sub_le`: if `∑_{2 ≤ k ≤ t} c k = log t + O(1)`,
  then `∑_{2 ≤ k ≤ x} c k / log k = log log x + B + O(1 / log x)`.
* `TauCeti.sum_Icc_div_log_le_of_forall_sum_Icc_le`: the one-sided form, for a real `x ≥ 2`: if
  `∑_{2 ≤ k ≤ t} c k ≤ κ log t + C` for all real `2 ≤ t ≤ x`, then
  `∑_{2 ≤ k ≤ x} c k / log k ≤ κ log log x + (κ - κ log log 2 + C / log 2)`, with no sign
  condition on `c`, `κ` or `C`.
* `TauCeti.sum_Icc_mul_rpow_div_log_le_of_forall_sum_Icc_le`: the one-sided form for the tilted
  weight, for a real `z ≥ 2`: if `∑_{2 ≤ k ≤ n} c k ≤ κ log n + C` for all natural `2 ≤ n ≤ z`,
  then `∑_{2 ≤ k ≤ z} c k k ^ (1 / log z) / log k ≤ κ log log z + A` with
  `A = κ - κ log log 2 + C / log 2 + 2 (|κ| + max C 0 / log 2)`, with no sign condition on `c`,
  `κ` or `C`.

## References

* D. Koukoulopoulos, *The Distribution of Prime Numbers*, proof of Theorem 3.4(b), pp. 40–41.
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory Set
open scoped Topology

variable {t : ℝ}

/-! ### The partial-sum step function -/

/-- The partial-sum step function `t ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, c k` vanishes below `1`. -/
theorem sum_Icc_one_natFloor_eq_zero {M : Type*} [AddCommMonoid M] (c : ℕ → M) (ht : t < 1) :
    ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = 0 := by
  simp [Nat.floor_eq_zero.mpr ht]

/-- The trivial bound on the partial-sum step function: if `|c k| ≤ 1` for every `k`, then
`|∑ k ∈ Icc 1 ⌊t⌋₊, c k| ≤ t` for `t ≥ 0`. -/
theorem abs_sum_Icc_one_natFloor_le {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) (ht : 0 ≤ t) :
    |∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k| ≤ t := by
  calc |∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k| ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, |c k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hc k
    _ ≤ t := by simpa using Nat.floor_le ht

/-- The partial-sum step function `t ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, c k` vanishes near `0`, so it is `O(g)`
as `t → 0⁺` for every `g`. -/
theorem isBigO_sum_Icc_natFloor_nhdsGT_zero {E F : Type*} [SeminormedAddCommGroup E] [Norm F]
    (c : ℕ → E) (g : ℝ → F) :
    (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) =O[𝓝[>] 0] g := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (sum_Icc_one_natFloor_eq_zero c ht.2).symm

/-- The partial-sum step function `t ↦ ∑ k ∈ Icc m ⌊t⌋₊, c k` is locally integrable on
`[0, ∞)`. -/
theorem locallyIntegrableOn_sum_Icc_natFloor {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) (m : ℕ) :
    LocallyIntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.Icc m ⌊t⌋₊, c k) (Ici 0) := by
  simpa using locallyIntegrableOn_mul_sum_Icc c le_rfl (m := m) (locallyIntegrableOn_const 1)

/-- The partial-sum step function `t ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, c k`, weighted by a function locally
integrable on `[1, ∞)`, is interval integrable between any two reals: it vanishes below `1`. -/
theorem intervalIntegrable_mul_sum_Icc {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) {f : ℝ → 𝕜}
    (hf : LocallyIntegrableOn f (Ici 1)) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ f t * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) volume a b := by
  have key (b : ℝ) :
      IntervalIntegrable (fun t ↦ f t * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) volume 1 b := by
    rcases le_or_gt 1 b with hb | hb
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr <|
        integrableOn_mul_sum_Icc c zero_le_one
          (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
    · refine IntervalIntegrable.symm ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr ?_)
      exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr <|
        integrableOn_zero.congr_fun (fun t ht ↦ by simp [Nat.floor_eq_zero.mpr ht.2])
          measurableSet_Ioo
  exact (key a).symm.trans (key b)

/-- The function `u ↦ ⌊u⌋₊ / u` is interval integrable between any two reals (it vanishes for
`u < 1`). -/
theorem intervalIntegrable_natFloor_div (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (⌊u⌋₊ : ℝ) / u) volume a b := by
  have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ici 1) :=
    continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (zero_lt_one.trans_le ht)
  have hbase := intervalIntegrable_mul_sum_Icc (fun _ : ℕ ↦ (1 : ℝ))
    (hc.locallyIntegrableOn measurableSet_Ici) a b
  refine (intervalIntegrable_congr fun t _ ↦ ?_).mp hbase
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [div_eq_inv_mul]

/-- Integral of `⌊u⌋₊ / u` via Abel summation: for every `y : ℝ`,
`∫_1^y ⌊u⌋₊ / u du = ⌊y⌋₊ log y - ∑_{1 ≤ m ≤ y} log m`. -/
theorem integral_natFloor_div (y : ℝ) :
    ∫ u in (1 : ℝ)..y, (⌊u⌋₊ : ℝ) / u =
      (⌊y⌋₊ : ℝ) * Real.log y - ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, Real.log m := by
  rcases le_or_gt 1 y with hy | hy
  · let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    have hc_sum (n : ℕ) : ∑ k ∈ Finset.Icc 0 n, c k = n := by
      rw [Finset.sum_Icc_zero_eq_sum_Icc_one (f := c) (by simp [c])]
      have : ∑ m ∈ Finset.Icc 1 n, c m = ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_congr rfl fun m hm ↦ by
          simp [c, Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1]
      rw [this]
      simp
    have habel := sum_mul_eq_sub_integral_mul₀ c rfl y
      (fun t ht ↦ Real.differentiableAt_log (by linarith [ht.1]))
      (by
        rw [Real.deriv_log']
        exact (continuousOn_inv₀.mono fun t ht ↦
          ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)).integrableOn_Icc)
    have hsum1 : ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, Real.log k * c k =
        ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, Real.log m := by
      rw [Finset.sum_Icc_zero_eq_sum_Icc_one (f := fun k ↦ Real.log k * c k) (by simp [c])]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
      simp [c, hm0]
    rw [hsum1, hc_sum ⌊y⌋₊, Real.deriv_log'] at habel
    have hint :
        ∫ u in (1 : ℝ)..y, (⌊u⌋₊ : ℝ) / u =
          ∫ t in Ioc 1 y, t⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
      rw [intervalIntegral.integral_of_le hy]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [hc_sum ⌊t⌋₊]
      ring
    rw [hint]
    linarith
  · rw [intervalIntegral.integral_symm y 1, intervalIntegral.integral_of_le hy.le,
      integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        simp [Nat.floor_eq_zero.mpr hu.2]]
    simp [Nat.floor_eq_zero.mpr hy]

/-! ### Step-function integral exchange for reciprocal arguments -/

/-- On `(1, x]`, `(∑_{1 ≤ n ≤ x / t} c n) * w t` agrees with the finite sum of
indicator-weighted copies `∑_{1 ≤ n ≤ x} c n * (Iic (x / n)).indicator w t`. -/
private theorem eqOn_sum_Icc_div_mul {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) {x : ℝ}
    (hx : 1 ≤ x) (w : ℝ → 𝕜) :
    Set.EqOn (fun t ↦ (∑ n ∈ Finset.Icc 1 ⌊x / t⌋₊, c n) * w t)
      (fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * (Set.Iic (x / n)).indicator w t)
      (Set.Ioc 1 x) := by
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1.le
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hfloor : ⌊x / t⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self hx0 ht.1.le)
  dsimp only
  rw [Finset.sum_mul]
  symm
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * (Set.Iic (x / n)).indicator w t
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n ≤ ⌊x / t⌋₊ then c n * w t else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hmem : t ∈ Set.Iic (x / n) ↔ n ≤ ⌊x / t⌋₊ := by
          rw [Set.mem_Iic, le_div_iff₀ hn0, mul_comm t (n : ℝ), ← le_div_iff₀ ht0,
            ← Nat.le_floor_iff (div_nonneg hx0 ht0.le)]
        by_cases h : t ∈ Set.Iic (x / n)
        · simp [h, hmem.mp h]
        · simp [h, mt hmem.mpr h]
    _ = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ≤ ⌊x / t⌋₊), c n * w t := by
        rw [Finset.sum_filter]
    _ = ∑ n ∈ Finset.Icc 1 ⌊x / t⌋₊, c n * w t := by
        congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hfloor⟩, h.2⟩⟩

private theorem integrableOn_sum_Icc_indicator {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) {x : ℝ}
    (hx : 1 ≤ x) {w : ℝ → 𝕜} (hw : IntervalIntegrable w volume 1 x) :
    ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      IntegrableOn (fun t ↦ c n * (Set.Iic (x / n)).indicator w t) (Set.Ioc 1 x) :=
  fun _ _ ↦ (((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hw).indicator
    measurableSet_Iic).const_mul _

/-- If `w` is interval integrable on `1..x`, then so is `t ↦ (∑_{1 ≤ n ≤ x / t} c n) * w t`. -/
theorem intervalIntegrable_sum_Icc_div_mul {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) {x : ℝ}
    (hx : 1 ≤ x) {w : ℝ → 𝕜} (hw : IntervalIntegrable w volume 1 x) :
    IntervalIntegrable (fun t ↦ (∑ n ∈ Finset.Icc 1 ⌊x / t⌋₊, c n) * w t) volume 1 x :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr <|
    IntegrableOn.congr_fun
      (integrable_finsetSum (Finset.Icc 1 ⌊x⌋₊) (integrableOn_sum_Icc_indicator c hx hw))
      (eqOn_sum_Icc_div_mul c hx w).symm measurableSet_Ioc

/-- Integrating `(∑_{1 ≤ n ≤ x / t} c n) * w t` over `[1, x]` swaps with the sum:
`∫_1^x (∑_{1 ≤ n ≤ x / t} c n) * w t dt = ∑_{1 ≤ n ≤ x} c n * ∫_1^{x / n} w t dt`. -/
theorem integral_sum_Icc_div_mul {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) {x : ℝ}
    (hx : 1 ≤ x) {w : ℝ → 𝕜} (hw : IntervalIntegrable w volume 1 x) :
    ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊x / t⌋₊, c n) * w t =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * ∫ t in (1 : ℝ)..(x / n), w t := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [intervalIntegral.integral_of_le hx,
    setIntegral_congr_fun measurableSet_Ioc (eqOn_sum_Icc_div_mul c hx w)]
  have hswap :
      ∫ t in Set.Ioc 1 x,
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * (Set.Iic (x / n)).indicator w t =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ∫ t in Set.Ioc 1 x, c n * (Set.Iic (x / n)).indicator w t :=
    integral_finsetSum (Finset.Icc 1 ⌊x⌋₊) (integrableOn_sum_Icc_indicator c hx hw)
  rw [hswap]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnx : (n : ℝ) ≤ x :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hx0.le)
  have h1xn : 1 ≤ x / n := (one_le_div (by exact_mod_cast hn1)).mpr hnx
  have hxn_le : x / n ≤ x := div_le_self hx0.le (by exact_mod_cast hn1)
  rw [integral_const_mul, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic,
    min_eq_right hxn_le, intervalIntegral.integral_of_le h1xn]

/-- If `f` is interval integrable on `1..x` and has primitive `F` on `[1, x]` (`∫_1^y f = F y`),
then `∫_1^x (∑_{1 ≤ n ≤ x / t} c n) * f t dt = ∑_{1 ≤ n ≤ x} c n * F (x / n)`. -/
theorem integral_sum_Icc_div_mul_eq_sum {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) {x : ℝ}
    (hx : 1 ≤ x) {f F : ℝ → 𝕜} (hf : IntervalIntegrable f volume 1 x)
    (hF : ∀ y ∈ Set.Icc 1 x, ∫ t in (1 : ℝ)..y, f t = F y) :
    ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊x / t⌋₊, c n) * f t =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * F (x / n) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [integral_sum_Icc_div_mul c hx hf]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hx0)
  rw [hF (x / n) ⟨(one_le_div (by exact_mod_cast hn1)).mpr hnx,
    div_le_self hx0 (by exact_mod_cast hn1)⟩]

/-- FTC version of `integral_sum_Icc_div_mul_eq_sum`: if `F` is continuous on `[1, x]`, vanishes
at `1`, and has derivative `f` away from a countable set `s`, with `f` interval integrable on
`1..x`, then `∫_1^x (∑_{1 ≤ n ≤ x / t} c n) * f t dt = ∑_{1 ≤ n ≤ x} c n * F (x / n)`. -/
theorem integral_sum_Icc_div_mul_of_hasDerivAt_off_countable {𝕜 : Type*} [RCLike 𝕜]
    (c : ℕ → 𝕜) {x : ℝ} (hx : 1 ≤ x) {s : Set ℝ} (hs : s.Countable) {F f : ℝ → 𝕜}
    (hFc : ContinuousOn F (Set.Icc 1 x)) (hF1 : F 1 = 0)
    (hFd : ∀ t ∈ Set.Ioo 1 x \ s, HasDerivAt F (f t) t)
    (hf : IntervalIntegrable f volume 1 x) :
    ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊x / t⌋₊, c n) * f t =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * F (x / n) := by
  refine integral_sum_Icc_div_mul_eq_sum c hx hf fun y hy ↦ ?_
  have hsub : Set.uIcc 1 y ⊆ Set.Icc 1 x := by
    rw [Set.uIcc_of_le hy.1]
    exact Set.Icc_subset_Icc_right hy.2
  have hftc := integral_eq_of_hasDerivAt_off_countable F f hs
    (hFc.mono hsub)
    (fun t ht ↦ hFd t ⟨⟨(min_eq_left hy.1 ▸ ht.1.1),
      (max_eq_right hy.1 ▸ ht.1.2).trans_le hy.2⟩, ht.2⟩)
    (hf.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hx]; exact hy)))
  simpa [hF1] using hftc

/-! ### Bounded partial sums -/

open Finset in
/-- For a weight tending to zero at infinity, a bound on the coefficient partial sums times the
integral of the norm of the weight's derivative bounds the norm of the weighted sum. -/
theorem exists_tendsto_sum_mul_and_norm_le {𝕜 : Type*} [RCLike 𝕜] {c : ℕ → 𝕜} {f : ℝ → 𝕜}
    {B : ℝ} (hc : ∀ n, ‖∑ k ∈ Icc 0 n, c k‖ ≤ B)
    (hf : ∀ t ∈ Set.Ici 0, DifferentiableAt ℝ f t)
    (hdf : IntegrableOn (deriv f) (Set.Ici 0)) (hlim : Tendsto f atTop (𝓝 0)) :
    ∃ L, Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, c k * f k) atTop (𝓝 L) ∧
      ‖L‖ ≤ B * ∫ t in Ioi 0, ‖deriv f t‖ := by
  have hzero : Tendsto (fun n : ℕ ↦ f n * ∑ k ∈ Icc 0 n, c k) atTop (𝓝 0) := by
    refine (hlim.comp tendsto_natCast_atTop_atTop).op_zero_isBoundedUnder_le
      (isBoundedUnder_of ⟨B, hc⟩) (· * ·) norm_mul_le
  have hbound (t : ℝ) : ‖deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k‖ ≤ B * ‖deriv f t‖ := by
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)
  have hbig : (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =O[atTop] deriv f :=
    IsBigO.of_bound B (Eventually.of_forall hbound)
  have hsum := tendsto_sum_mul_atTop_nhds_one_sub_integral c hf hdf.locallyIntegrableOn
    hzero hbig (integrableAtFilter_atTop_iff.mpr ⟨0, hdf⟩)
  simp_rw [mul_comm (f _) (c _)] at hsum
  refine ⟨_, hsum, ?_⟩
  rw [zero_sub, norm_neg, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hdf.mono_set Ioi_subset_Ici_self).norm.const_mul B)
    (Eventually.of_forall hbound)

/-! ### Abel summation with interior derivatives -/

open Finset in
/-- Abel summation for arbitrary coefficients and a weight that is continuous on `[a, b]`
with an integrable derivative on its interior. This version of Mathlib's
`sum_mul_eq_sub_sub_integral_mul` allows the derivative to be singular at either endpoint. -/
theorem sum_mul_eq_sub_sub_integral_mul_of_hasDerivAt {𝕜 : Type*} [RCLike 𝕜]
    (c : ℕ → 𝕜) {g g' : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Set.Icc a b)) (hg : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume a b) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, g k * c k =
      g b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - g a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k) -
        ∫ t in a..b, g' t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
  let S := Finset.Icc 0 ⌊b⌋₊
  -- The natural floor includes the term at index 0 even at negative arguments.
  let cutoff (k : ℕ) : ℝ := if k = 0 then a else k
  let F (k : ℕ) := (Ici (cutoff k)).indicator (fun t ↦ g' t * c k)
  have hcut (k : ℕ) {t : ℝ} (ht : a ≤ t) : cutoff k ≤ t ↔ k ≤ ⌊t⌋₊ := by
    by_cases hk : k = 0
    · simp [cutoff, hk, ht]
    · simpa only [cutoff, ite_eq_right hk] using (Nat.le_floor_iff' hk).symm
  have hprefix (n : ℕ) (hn : n ≤ ⌊b⌋₊) : S.filter (· ≤ n) = Finset.Icc 0 n := by
    ext k
    simp only [S, mem_filter, Finset.mem_Icc, zero_le, true_and]
    omega
  have hsum (t : ℝ) (ht : t ∈ uIcc a b) :
      g' t * (∑ k ∈ Icc 0 ⌊t⌋₊, c k) = ∑ k ∈ S, F k t := by
    have ht' : t ∈ Set.Icc a b := uIcc_of_le hab ▸ ht
    rw [← hprefix _ (Nat.floor_le_floor ht'.2), mul_sum, sum_filter]
    exact sum_congr rfl fun k _ ↦ by simp only [F, indicator_apply, Set.mem_Ici, hcut k ht'.1]
  have hF (k : ℕ) (_ : k ∈ S) : IntervalIntegrable (F k) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg').mul_const
        (c k) |>.indicator measurableSet_Ici)
  have hlate : S.filter (⌊a⌋₊ < ·) = Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext k
    simp only [S, mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
    omega
  rw [intervalIntegral.integral_congr hsum, intervalIntegral.integral_finsetSum hF,
    ← hlate, ← hprefix _ (Nat.floor_le_floor hab)]
  simp only [mul_sum, sum_filter]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkb := (hcut k hab).mpr (Finset.mem_Icc.mp hk).2
  have hsub : Set.Icc (max a (cutoff k)) b ⊆ Set.Icc a b := Icc_subset_Icc_left (le_max_left ..)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (max_le hab hkb)
    (hc.mono hsub) (fun t ht ↦ hg t ⟨(le_max_left ..).trans_lt ht.1, ht.2⟩)
    (hg'.mono_set (by simpa only [uIcc_of_le hab, uIcc_of_le (max_le hab hkb)] using hsub))
  rw [intervalIntegral.integral_indicator_Ici_eq_integral_max hab hkb (.inr (measure_singleton _)),
    intervalIntegral.integral_mul_const, hFTC]
  by_cases hk' : k ≤ ⌊a⌋₊
  · simp only [max_eq_left ((hcut k le_rfl).mpr hk'), hk', not_lt_of_ge hk', ite_false, ite_true]
    ring
  · have hak : a < cutoff k := lt_of_not_ge fun h ↦ hk' ((hcut k le_rfl).mp h)
    have hk₀ : k ≠ 0 := fun h ↦ hk' (h ▸ Nat.zero_le _)
    rw [max_eq_right hak.le]
    simp only [cutoff, ite_eq_right hk₀, hk', lt_of_not_ge hk', ite_true, ite_false]
    ring

/-! ### The comparison weight -/

/-- The weight `(t (1 + log t) ^ 3)⁻¹` against which a partial-sum bound is summed. -/
private noncomputable def decayWeight (t : ℝ) : ℝ := (t * (1 + Real.log t) ^ 3)⁻¹

/-- `1 + log t` is positive to the right of `exp (-1)`, so the comparison weight is positive on a
neighbourhood of `Ici 1`. -/
private lemma one_add_log_pos (ht : Real.exp (-1) < t) : 0 < 1 + Real.log t := by
  have h := Real.log_lt_log (Real.exp_pos _) ht
  rw [Real.log_exp] at h
  linarith

private lemma exp_neg_one_lt_one : Real.exp (-1) < 1 :=
  Real.exp_lt_one_iff.2 (by norm_num)

private lemma decayWeight_pos (ht : Real.exp (-1) < t) : 0 < decayWeight t := by
  have h := one_add_log_pos ht
  have ht0 : (0 : ℝ) < t := lt_trans (Real.exp_pos _) ht
  exact inv_pos.2 (by positivity)

private lemma hasDerivAt_decayWeight (ht : Real.exp (-1) < t) :
    HasDerivAt decayWeight
      (-(((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) /
        (t * (1 + Real.log t) ^ 3) ^ 2)) t := by
  have hlog := one_add_log_pos ht
  have ht0 : (0 : ℝ) < t := lt_trans (Real.exp_pos _) ht
  have ht0' : t ≠ 0 := ht0.ne'
  have hlog' : (1 : ℝ) + Real.log t ≠ 0 := hlog.ne'
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.log u) t⁻¹ t :=
    (Real.hasDerivAt_log ht0').const_add 1
  refine ((hasDerivAt_id' (x := t)).fun_mul (h1.fun_pow 3) |>.inv
    (by positivity)).congr_deriv ?_
  push_cast
  field_simp

/-- On a neighbourhood of `Ici 1` the comparison weight is positive, so taking its norm changes
nothing. -/
private lemma norm_decayWeight_eventuallyEq (ht : 1 ≤ t) :
    (fun u : ℝ ↦ ‖decayWeight u‖) =ᶠ[𝓝 t] decayWeight := by
  have hmem : t ∈ Ioi (Real.exp (-1)) := lt_of_lt_of_le exp_neg_one_lt_one ht
  filter_upwards [isOpen_Ioi.mem_nhds hmem] with u hu
  exact Real.norm_of_nonneg (decayWeight_pos hu).le

private lemma differentiableAt_norm_decayWeight (ht : 1 ≤ t) :
    DifferentiableAt ℝ (fun u : ℝ ↦ ‖decayWeight u‖) t :=
  (norm_decayWeight_eventuallyEq ht).differentiableAt_iff.2
    (hasDerivAt_decayWeight (lt_of_lt_of_le exp_neg_one_lt_one ht)).differentiableAt

private lemma deriv_norm_decayWeight (ht : 1 ≤ t) :
    deriv (fun u : ℝ ↦ ‖decayWeight u‖) t =
      -(((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) /
        (t * (1 + Real.log t) ^ 3) ^ 2) := by
  rw [(norm_decayWeight_eventuallyEq ht).deriv_eq]
  exact (hasDerivAt_decayWeight (lt_of_lt_of_le exp_neg_one_lt_one ht)).deriv

private lemma locallyIntegrableOn_deriv_norm_decayWeight :
    LocallyIntegrableOn (deriv fun u : ℝ ↦ ‖decayWeight u‖) (Ici 1) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
  have hne : ∀ u ∈ Ici (1 : ℝ), u ≠ 0 := fun u hu ↦ by
    have : (1 : ℝ) ≤ u := hu
    linarith
  have hlog : ∀ u ∈ Ici (1 : ℝ), 1 + Real.log u ≠ 0 := fun u hu ↦ by
    have : (1 : ℝ) ≤ u := hu
    exact (one_add_log_pos (lt_of_lt_of_le exp_neg_one_lt_one this)).ne'
  refine ContinuousOn.congr (f := fun u : ℝ ↦
    -(((1 + Real.log u) ^ 3 + 3 * (1 + Real.log u) ^ 2) / (u * (1 + Real.log u) ^ 3) ^ 2)) ?_
    fun u hu ↦ deriv_norm_decayWeight hu
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 + Real.log u) (Ici 1) :=
    continuousOn_const.add (Real.continuousOn_log.comp continuousOn_id fun u hu ↦ hne u hu)
  refine (((hcont.pow 3).add ((hcont.pow 2).const_smul (3 : ℝ))).div
    ((continuousOn_id.mul (hcont.pow 3)).pow 2) fun u hu ↦ ?_).neg.congr fun _ _ ↦ by
      simp [smul_eq_mul]
  exact pow_ne_zero 2 (mul_ne_zero (hne u hu) (pow_ne_zero 3 (hlog u hu)))

/-! ### The hypotheses of Abel summation -/

/-- The boundedness hypothesis of Abel summation: an `O(t log t)` partial sum times the comparison
weight is bounded, because `log t ≤ (1 + log t) ^ 3` for `t ≥ 1`. -/
private lemma decayWeight_mul_le {C S : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hS : S ≤ C * t * Real.log t) : decayWeight t * S ≤ C := by
  have hL : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht
  have hu : (0 : ℝ) < 1 + Real.log t := by linarith
  have hkey : (t * (1 + Real.log t) ^ 3)⁻¹ * (C * t * Real.log t) =
      C * (Real.log t / (1 + Real.log t) ^ 3) := by
    field_simp
  have hratio : Real.log t / (1 + Real.log t) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [pow_pos hu 3, pow_pos hu 2, sq_nonneg (Real.log t)]
  rw [decayWeight]
  calc (t * (1 + Real.log t) ^ 3)⁻¹ * S
      ≤ (t * (1 + Real.log t) ^ 3)⁻¹ * (C * t * Real.log t) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = C * (Real.log t / (1 + Real.log t) ^ 3) := hkey
    _ ≤ C := by nlinarith

/-- The majorant hypothesis of Abel summation: the derivative of the comparison weight times an
`O(t log t)` partial sum is `O((t (1 + log t) ^ 2)⁻¹)`, because
`log t (4 + log t) ≤ 4 (1 + log t) ^ 2`. -/
private lemma norm_deriv_decayWeight_mul_le {C S : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C) (hS0 : 0 ≤ S)
    (hS : S ≤ C * t * Real.log t) :
    ‖-(((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) /
        (t * (1 + Real.log t) ^ 3) ^ 2) * S‖ ≤
      4 * C * ‖(t * (1 + Real.log t) ^ 2)⁻¹‖ := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  have hL : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht
  have hu : (0 : ℝ) < 1 + Real.log t := by linarith
  have hX : (0 : ℝ) < (1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2 := by
    have h3 := pow_pos hu 3
    have h2 := pow_pos hu 2
    linarith
  have hY : (0 : ℝ) < (t * (1 + Real.log t) ^ 3) ^ 2 :=
    pow_pos (mul_pos ht0 (pow_pos hu 3)) 2
  have hdiv : (0 : ℝ) ≤ ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) /
      (t * (1 + Real.log t) ^ 3) ^ 2 := le_of_lt (div_pos hX hY)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hdiv,
    abs_of_nonneg hS0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t * (1 + Real.log t) ^ 2)⁻¹)]
  have hkey : ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) /
      (t * (1 + Real.log t) ^ 3) ^ 2 * (C * t * Real.log t) =
        C * Real.log t * (4 + Real.log t) / (t * (1 + Real.log t) ^ 4) := by
    field_simp
    ring
  have hgoal : 4 * C * (t * (1 + Real.log t) ^ 2)⁻¹ =
      4 * C * (1 + Real.log t) ^ 2 / (t * (1 + Real.log t) ^ 4) := by
    field_simp
  calc ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) /
        (t * (1 + Real.log t) ^ 3) ^ 2 * S
      ≤ ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) /
          (t * (1 + Real.log t) ^ 3) ^ 2 * (C * t * Real.log t) :=
        mul_le_mul_of_nonneg_left hS hdiv
    _ = C * Real.log t * (4 + Real.log t) / (t * (1 + Real.log t) ^ 4) := hkey
    _ ≤ 4 * C * (1 + Real.log t) ^ 2 / (t * (1 + Real.log t) ^ 4) := by
        gcongr ?_ / _
        nlinarith [mul_nonneg hC hL, mul_nonneg hC (mul_nonneg hL hL)]
    _ = 4 * C * (t * (1 + Real.log t) ^ 2)⁻¹ := hgoal.symm

/-! ### The weighted series -/

/-- **Abel summation turns an `O(t log t)` growth bound into a convergent series.** If the partial
sums of a nonnegative sequence `u` satisfy `∑_{1 ≤ k ≤ t} u k = O(t log t)`, then
`∑ u n / (n (1 + log n) ^ 3)` converges: summation by parts against the weight
`(t (1 + log t) ^ 3)⁻¹` leaves the integrable majorant `(t (1 + log t) ^ 2)⁻¹`. -/
theorem summable_div_mul_one_add_log_cube {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hgrowth : (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, u k) =O[atTop] fun t : ℝ ↦ t * Real.log t) :
    Summable fun n : ℕ ↦ u n / (n * (1 + Real.log n) ^ 3) := by
  have hnorm : ∀ k : ℕ, ‖u k‖ = u k := fun k ↦ Real.norm_of_nonneg (hu k)
  obtain ⟨C, hC⟩ := hgrowth.bound
  have hbound : ∀ᶠ v : ℝ in atTop,
      ∑ k ∈ Finset.Icc 1 ⌊v⌋₊, u k ≤ max C 0 * v * Real.log v := by
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with v hv hv1
    have h0 : (0 : ℝ) ≤ Real.log v := Real.log_nonneg hv1
    have hle : ∑ k ∈ Finset.Icc 1 ⌊v⌋₊, u k ≤ C * (v * Real.log v) := by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hu k),
        Real.norm_of_nonneg (by positivity)] at hv
      exact hv
    nlinarith [le_max_left C 0, mul_nonneg (by linarith : (0 : ℝ) ≤ v) h0]
  have hbdd : (fun n : ℕ ↦ ‖decayWeight n‖ * ∑ k ∈ Finset.Icc 1 n, ‖u k‖) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
    refine .of_bound (max C 0) ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hbound,
      eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [Nat.floor_natCast] at hn
    simp only [hnorm, norm_one, mul_one]
    rw [Real.norm_of_nonneg (le_of_lt (decayWeight_pos
      (lt_of_lt_of_le exp_neg_one_lt_one hn1')))]
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (decayWeight_pos
      (lt_of_lt_of_le exp_neg_one_lt_one hn1'))) (Finset.sum_nonneg fun k _ ↦ hu k))]
    exact decayWeight_mul_le hn1' (le_max_right C 0) (by linarith [hn])
  have hg1 : (fun v : ℝ ↦ deriv (fun w : ℝ ↦ ‖decayWeight w‖) v *
      ∑ k ∈ Finset.Icc 1 ⌊v⌋₊, ‖u k‖) =O[atTop]
        fun v : ℝ ↦ (v * (1 + Real.log v) ^ 2)⁻¹ := by
    refine .of_bound (4 * max C 0) ?_
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with v hv hv1
    simp only [hnorm]
    rw [deriv_norm_decayWeight hv1]
    exact norm_deriv_decayWeight_mul_le hv1 (le_max_right C 0)
      (Finset.sum_nonneg fun k _ ↦ hu k) hv
  have habel : Summable fun n : ℕ ↦ decayWeight n * u n :=
    summable_mul_of_bigO_atTop' (f := decayWeight) u
      (fun v hv ↦ differentiableAt_norm_decayWeight hv)
      locallyIntegrableOn_deriv_norm_decayWeight hbdd hg1
      integrableAtFilter_inv_mul_one_add_log_sq
  refine habel.congr fun n ↦ ?_
  rw [decayWeight, inv_mul_eq_div]

/-! ### Partial sums against a power weight -/

/-- Restricting a sequence to `n ≥ 1` does not change its sums over `Icc 0 m` against a weight,
provided the weight is read from `Icc 1 m`. -/
private lemma sum_Icc_zero_mul_ite (g c : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 0 m, g k * (if k = 0 then 0 else c k) =
      ∑ n ∈ Finset.Icc 1 m, g n * c n := by
  rw [Finset.sum_Icc_zero_eq_sum_Icc_one (by simp)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp [hn0]

/-- The Abel-summation identity `sum_mul_eq_sub_integral_mul₀` for the weight `t ^ τ`:
`∑_{1 ≤ n ≤ x} n ^ τ c n = x ^ τ S(x) - τ ∫ t in 1..x, t ^ (τ - 1) S(t)`, where
`S(t) = ∑_{1 ≤ n ≤ t} c n`. For `x < 1` both sides are `0`. -/
theorem sum_Icc_rpow_mul_eq (c : ℕ → ℝ) (τ : ℝ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ τ * c n =
      x ^ τ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n -
        τ * ∫ t in (1 : ℝ)..x, t ^ (τ - 1) * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n := by
  rcases lt_or_ge x 1 with hx | hx
  · -- the sums are empty and the integrand vanishes off the single point `1`
    have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx
    have hint : ∫ t in (1 : ℝ)..x, t ^ (τ - 1) * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
      filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem MeasureTheory.volume] with t ht
        ht'
      rw [Set.uIoc_of_ge hx.le] at ht'
      have ht1 : t < 1 := lt_of_le_of_ne ht'.2 ht
      simp [Nat.floor_eq_zero.2 ht1]
    simp [h0, hint]
  have hderiv : deriv (fun u : ℝ ↦ u ^ τ) = fun t ↦ τ * t ^ (τ - 1) :=
    funext fun t ↦ Real.deriv_rpow_const t τ
  have habel := sum_mul_eq_sub_integral_mul₀ (f := fun u : ℝ ↦ u ^ τ)
    (fun n ↦ if n = 0 then 0 else c n) (by simp) x
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc (fun t ht ↦ ?_)
      rw [hderiv]
      exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).const_mul
        τ).continuousWithinAt)
  have hsum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k = 0 then 0 else c k) =
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n := by
    simpa using sum_Icc_zero_mul_ite (fun _ ↦ 1) c ⌊t⌋₊
  simp only [sum_Icc_zero_mul_ite, hsum, hderiv] at habel
  rw [habel, intervalIntegral.integral_of_le hx, ← integral_const_mul]
  congr 2
  funext t
  ring

/-- The partial sums of `c`, minus a linear function, are interval integrable from `1` to any
`x`, being a step function minus a continuous function. -/
theorem intervalIntegrable_sum_Icc_sub_mul (c : ℕ → ℝ) (κ x : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n - κ * t) volume 1 x := by
  have hS_int : IntervalIntegrable (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n) volume 1 x := by
    simpa using intervalIntegrable_mul_sum_Icc c (f := fun _ ↦ (1 : ℝ))
      (locallyIntegrableOn_const 1) 1 x
  exact hS_int.sub ((continuous_const.mul continuous_id).intervalIntegrable 1 x)

/-- The Abel-summation identity `sum_Icc_rpow_mul_eq`, with the partial sums `S t` split as
`(S t - κ t) + κ t` inside the integral and everything divided by `x ^ (τ + 1)`. It holds for
every exponent `τ ≠ -1`. -/
theorem sum_Icc_rpow_mul_eq_div_add_integral_sub_mul {c : ℕ → ℝ} {κ τ : ℝ} (hτ : τ ≠ -1)
    {x : ℝ} (hx : 1 ≤ x) :
    x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n -
        τ * ((∫ t in (1 : ℝ)..x, t ^ (τ - 1) *
          (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n - κ * t)) / x ^ (τ + 1)) -
        τ * κ / (τ + 1) + τ * κ / (τ + 1) * (x ^ (τ + 1))⁻¹ =
      (x ^ (τ + 1))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ τ * c n := by
  have hE_int := intervalIntegrable_sum_Icc_sub_mul c κ x
  set S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n
  set E : ℝ → ℝ := fun t ↦ S t - κ * t with hE
  have hτ1 : τ + 1 ≠ 0 := fun h ↦ hτ (by linarith)
  have hx0 : 0 < x := by linarith
  have h0 : (0 : ℝ) ∉ uIcc 1 x := by
    rw [uIcc_of_le hx]
    exact fun h ↦ by linarith [h.1]
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (τ - 1)) (uIcc 1 x) := fun t ht ↦ by
    rw [uIcc_of_le hx] at ht
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hsplit : ∫ t in (1 : ℝ)..x, t ^ (τ - 1) * S t =
      (∫ t in (1 : ℝ)..x, t ^ (τ - 1) * E t) + κ * ((x ^ (τ + 1) - 1) / (τ + 1)) := by
    have hκ : ∫ t in (1 : ℝ)..x, t ^ τ = (x ^ (τ + 1) - 1) / (τ + 1) := by
      rw [integral_rpow (Or.inr ⟨hτ, h0⟩), Real.one_rpow]
    rw [← hκ, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hE_int.continuousOn_mul hcont)
        ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul κ)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [hE]
    rw [Real.rpow_sub_one ht0.ne']
    field_simp
    ring
  rw [sum_Icc_rpow_mul_eq c τ x, hsplit, Real.rpow_add_one hx0.ne']
  field_simp
  ring

/-- **Partial sums weighted by a power.** If the partial sums of `c` grow like `κ x`, that is
`x⁻¹ ∑_{1 ≤ n ≤ x} c n → κ`, then for every exponent `τ > -1` the partial sums weighted by `n ^ τ`
grow like `κ x ^ (τ + 1) / (τ + 1)`:
`(x ^ (τ + 1))⁻¹ ∑_{1 ≤ n ≤ x} n ^ τ c n → κ / (τ + 1)`. No sign condition on `c` is needed. -/
theorem tendsto_rpow_inv_mul_sum_Icc_rpow_mul {c : ℕ → ℝ} {κ τ : ℝ} (hτ : -1 < τ)
    (h : Tendsto (fun x : ℝ ↦ x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n) atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ ↦ (x ^ (τ + 1))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ τ * c n) atTop
      (𝓝 (κ / (τ + 1))) := by
  have hτ1 : 0 < τ + 1 := by linarith
  have hI := (isLittleO_integral_rpow_sub_one_mul hτ
    (fun x _ ↦ intervalIntegrable_sum_Icc_sub_mul c κ x)
    ((isLittleO_sub_mul_iff_tendsto_div (eventually_ne_atTop 0)).mpr
      (by simpa [div_eq_mul_inv, mul_comm] using h))).tendsto_div_nhds_zero
  have hpow : Tendsto (fun x : ℝ ↦ (x ^ (τ + 1))⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop hτ1).inv_tendsto_atTop
  have hlim := ((h.sub (hI.const_mul τ)).sub_const (τ * κ / (τ + 1))).add
    (hpow.const_mul (τ * κ / (τ + 1)))
  have hval : κ - τ * 0 - τ * κ / (τ + 1) + τ * κ / (τ + 1) * 0 = κ / (τ + 1) := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact sum_Icc_rpow_mul_eq_div_add_integral_sub_mul hτ.ne' hx

/-! ### The weight `1 / log t` -/

/-- Restricting a sequence to `k ≥ 2` turns sums over `Icc 0 n` into sums over `Icc 2 n`. -/
private lemma sum_Icc_zero_ite_two_le (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (if 2 ≤ k then g k else 0) = ∑ k ∈ Finset.Icc 2 n, g k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- The Abel-summation identity `sum_mul_eq_sub_integral_mul₁` for the weight `1 / log t`:
`∑_{2 ≤ k ≤ x} c k / log k = S(x) / log x + ∫_2^x S(t) / (t log² t) dt`, where
`S(t) = ∑_{2 ≤ k ≤ t} c k`. For `x < 2` both sides are `0`. -/
theorem sum_Icc_div_log_eq (c : ℕ → ℝ) (x : ℝ) :
    ∑ k ∈ Finset.Icc 2 ⌊x⌋₊, c k / Real.log k =
      (∑ k ∈ Finset.Icc 2 ⌊x⌋₊, c k) / Real.log x +
        ∫ t in Ioc 2 x, (∑ k ∈ Finset.Icc 2 ⌊t⌋₊, c k) * (t⁻¹ / Real.log t ^ 2) := by
  have hIcc : Icc (2 : ℝ) x ⊆ Ioi 1 := fun t ht ↦ one_lt_two.trans_le ht.1
  have habel := sum_mul_eq_sub_integral_mul₁ (f := fun t ↦ (Real.log t)⁻¹)
    (fun k ↦ if 2 ≤ k then c k else 0) (by simp) (by simp) x
    (fun t ht ↦ Real.differentiableOn_inv_log.differentiableAt (Ioi_mem_nhds (hIcc ht)))
    (by
      rw [Real.deriv_inv_log]
      refine ContinuousOn.integrableOn_Icc ?_
      simpa only [neg_div] using ((Real.continuousOn_inv_div_log_pow 2).mono hIcc).fun_neg)
  have hsum (n : ℕ) : ∑ k ∈ Finset.Icc 0 n, (Real.log k)⁻¹ * (if 2 ≤ k then c k else 0) =
      ∑ k ∈ Finset.Icc 2 n, c k / Real.log k := by
    simp_rw [mul_ite, mul_zero, sum_Icc_zero_ite_two_le, div_eq_inv_mul]
  simp only [hsum, sum_Icc_zero_ite_two_le, Real.deriv_inv_log] at habel
  rw [habel, sub_eq_add_neg, ← integral_neg]
  congr 1
  · ring
  · refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    ring

/-- If `S` differs from `log t` by at most `C` for `t ≥ 2`, then the error weighted by
`1 / (t log² t)` is integrable on `(a, ∞)` for `a ≥ 2`, and its integral there is at most
`C / log a`. -/
private lemma integrableOn_Ioi_sub_log_mul {S : ℝ → ℝ} {C a : ℝ} (hS : Measurable S)
    (h : ∀ t : ℝ, 2 ≤ t → |S t - Real.log t| ≤ C) (ha : 2 ≤ a) :
    IntegrableOn (fun t ↦ (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2)) (Ioi a) ∧
      |∫ t in Ioi a, (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2)| ≤ C / Real.log a := by
  have ha1 : (1 : ℝ) < a := by linarith
  -- The integrand is dominated by `C / (t log² t)`, which is integrable at infinity.
  have hle : ∀ᵐ t ∂volume.restrict (Ioi a),
      ‖(S t - Real.log t) * (t⁻¹ / Real.log t ^ 2)‖ ≤ C * (t⁻¹ / Real.log t ^ 2) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : a < t) ↦ ?_
    have hw : 0 ≤ t⁻¹ / Real.log t ^ 2 := div_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (h t (ha.trans ht.le)) hw
  refine ⟨((integrableOn_inv_div_log_sq_Ioi ha1).const_mul C).mono'
    ((hS.sub Real.measurable_log).mul
      (measurable_inv.div (Real.measurable_log.pow_const 2))).aestronglyMeasurable hle, ?_⟩
  rw [div_eq_mul_inv, ← integral_inv_div_log_sq_Ioi ha1, ← integral_const_mul,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((integrableOn_inv_div_log_sq_Ioi ha1).const_mul C) hle

/-- **The right-hand side of partial summation against `1 / log`.** If a measurable `S` differs
from `log t` by at most `C` for every `t ≥ 2`, then there is a constant `B` with
`|S(x) / log x + ∫_2^x S(t) / (t log² t) dt - log log x - B| ≤ 2 C / log x` for every `x ≥ 2`.
When `S` is the partial-sum function of a sequence `c`, the left-hand expression is
`∑_{2 ≤ k ≤ x} c k / log k` by Abel summation (`sum_Icc_div_log_eq` over `ℕ`,
`primeSummatory_div_log_eq_div_log_add_integral` over the prime ideals of a number field). -/
theorem exists_abs_div_log_add_integral_sub_log_log_sub_le {S : ℝ → ℝ} {C : ℝ}
    (hS : Measurable S) (h : ∀ t : ℝ, 2 ≤ t → |S t - Real.log t| ≤ C) :
    ∃ B, ∀ x : ℝ, 2 ≤ x →
      |S x / Real.log x + (∫ t in Ioc 2 x, S t * (t⁻¹ / Real.log t ^ 2)) -
        Real.log (Real.log x) - B| ≤ 2 * C / Real.log x := by
  set R : ℝ → ℝ := fun t ↦ (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2)
  have hRint {a : ℝ} (ha : 2 ≤ a) := integrableOn_Ioi_sub_log_mul hS h ha
  refine ⟨1 - Real.log (Real.log 2) + ∫ t in Ioi 2, R t, fun x hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hIcc : Icc (2 : ℝ) x ⊆ Ioi 1 := fun t ht ↦ one_lt_two.trans_le ht.1
  -- Split `S t / (t log² t)` as `1 / (t log t)` plus `R t`, and integrate the first part.
  have hmain : ∫ t in Ioc 2 x, S t * (t⁻¹ / Real.log t ^ 2) =
      Real.log (Real.log x) - Real.log (Real.log 2) + ∫ t in Ioc 2 x, R t := by
    have hint₁ : IntegrableOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Ioc 2 x) := by
      simpa only [pow_one] using
        ((Real.continuousOn_inv_div_log_pow 1).mono hIcc).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
    rw [← integral_inv_div_log one_lt_two (by linarith), intervalIntegral.integral_of_le hx,
      ← integral_add hint₁ ((hRint le_rfl).1.mono_set Ioc_subset_Ioi_self)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp
    ring
  -- Split the integral of `R` over `(2, ∞)` at `x`.
  have hsplit : ∫ t in Ioc 2 x, R t = (∫ t in Ioi 2, R t) - ∫ t in Ioi x, R t := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi ((hRint le_rfl).1.mono_set Ioc_subset_Ioi_self) (hRint hx).1]
    ring
  have hSx : |S x / Real.log x - 1| ≤ C / Real.log x := by
    rw [← div_self hlogx.ne', ← sub_div, abs_div, abs_of_pos hlogx]
    exact div_le_div_of_nonneg_right (h x hx) hlogx.le
  rw [hmain, hsplit]
  calc _ = |(S x / Real.log x - 1) - ∫ t in Ioi x, R t| := by congr 1; ring
    _ ≤ |S x / Real.log x - 1| + |∫ t in Ioi x, R t| := abs_sub _ _
    _ ≤ 2 * C / Real.log x := by rw [mul_div_assoc]; linarith [(hRint hx).2]

/-- **Partial sums weighted by `1 / log`.** If the partial sums `∑_{2 ≤ k ≤ t} c k` differ from
`log t` by at most `C` for every `t ≥ 2`, then there is a constant `B` with
`|∑_{2 ≤ k ≤ x} c k / log k - log log x - B| ≤ 2 C / log x` for every `x ≥ 2`. Applied to the
coefficients `log p / p` on the primes, this turns Mertens' first theorem into his second. -/
theorem exists_abs_sum_Icc_div_log_sub_log_log_sub_le {c : ℕ → ℝ} {C : ℝ}
    (h : ∀ t : ℝ, 2 ≤ t → |∑ k ∈ Finset.Icc 2 ⌊t⌋₊, c k - Real.log t| ≤ C) :
    ∃ B, ∀ x : ℝ, 2 ≤ x →
      |∑ k ∈ Finset.Icc 2 ⌊x⌋₊, c k / Real.log k - Real.log (Real.log x) - B| ≤
        2 * C / Real.log x := by
  obtain ⟨B, hB⟩ := exists_abs_div_log_add_integral_sub_log_log_sub_le
    (S := fun t ↦ ∑ k ∈ Finset.Icc 2 ⌊t⌋₊, c k)
    ((measurable_from_nat (f := fun n ↦ ∑ k ∈ Finset.Icc 2 n, c k)).comp Nat.measurable_floor) h
  exact ⟨B, fun x hx ↦ by simpa only [← sum_Icc_div_log_eq] using hB x hx⟩

/-- **A one-sided bound for partial sums weighted by `1 / log`.** If `x ≥ 2` and the partial sums
`∑_{2 ≤ k ≤ t} c k` are at most `κ log t + C` for every real `2 ≤ t ≤ x`, then
`∑_{2 ≤ k ≤ x} c k / log k ≤ κ log log x + (κ - κ log log 2 + C / log 2)`. No sign condition on
`c`, `κ` or `C` and no lower bound on the partial sums is needed. -/
theorem sum_Icc_div_log_le_of_forall_sum_Icc_le {c : ℕ → ℝ} {κ C x : ℝ} (hx : 2 ≤ x)
    (h : ∀ t : ℝ, 2 ≤ t → t ≤ x → ∑ k ∈ Finset.Icc 2 ⌊t⌋₊, c k ≤ κ * Real.log t + C) :
    ∑ k ∈ Finset.Icc 2 ⌊x⌋₊, c k / Real.log k ≤
      κ * Real.log (Real.log x) + (κ - κ * Real.log (Real.log 2) + C / Real.log 2) := by
  -- In the identity `sum_Icc_div_log_eq` the kernel `1 / (t log² t)` is nonnegative, so the
  -- partial sums may be replaced by their upper bound, whose two integrals are explicit.
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hIcc : Icc (2 : ℝ) x ⊆ Ioi 1 := fun t ht ↦ one_lt_two.trans_le ht.1
  have hk₁ : IntegrableOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Ioc 2 x) := by
    simpa only [pow_one] using
      ((Real.continuousOn_inv_div_log_pow 1).mono hIcc).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hk₂ : IntegrableOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Icc 2 x) :=
    ((Real.continuousOn_inv_div_log_pow 2).mono hIcc).integrableOn_Icc
  have hk₂' := hk₂.mono_set (Ioc_subset_Icc_self (a := (2 : ℝ)) (b := x))
  have hS : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 2 ⌊t⌋₊, c k) * (t⁻¹ / Real.log t ^ 2)) (Ioc 2 x) := by
    simpa only [mul_comm] using
      (integrableOn_mul_sum_Icc c zero_le_two hk₂).mono_set Ioc_subset_Icc_self
  have hI₁ : ∫ t in Ioc 2 x, t⁻¹ / Real.log t =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx, integral_inv_div_log one_lt_two (by linarith)]
  have hI₂ : ∫ t in Ioc 2 x, t⁻¹ / Real.log t ^ 2 = (Real.log 2)⁻¹ - (Real.log x)⁻¹ := by
    have h2 := integral_inv_div_log_sq_Ioi one_lt_two
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hk₂' (integrableOn_inv_div_log_sq_Ioi (by linarith)),
      integral_inv_div_log_sq_Ioi (by linarith)] at h2
    linarith
  have hmono : ∫ t in Ioc 2 x, (∑ k ∈ Finset.Icc 2 ⌊t⌋₊, c k) * (t⁻¹ / Real.log t ^ 2) ≤
      ∫ t in Ioc 2 x, (κ * (t⁻¹ / Real.log t) + C * (t⁻¹ / Real.log t ^ 2)) := by
    refine setIntegral_mono_on hS ((hk₁.const_mul κ).add (hk₂'.const_mul C)) measurableSet_Ioc
      fun t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    calc (∑ k ∈ Finset.Icc 2 ⌊t⌋₊, c k) * (t⁻¹ / Real.log t ^ 2)
        ≤ (κ * Real.log t + C) * (t⁻¹ / Real.log t ^ 2) :=
          mul_le_mul_of_nonneg_right (h t ht.1.le ht.2) (by positivity)
      _ = κ * (t⁻¹ / Real.log t) + C * (t⁻¹ / Real.log t ^ 2) := by
          field_simp
  have hend : (∑ k ∈ Finset.Icc 2 ⌊x⌋₊, c k) / Real.log x ≤ κ + C * (Real.log x)⁻¹ :=
    calc (∑ k ∈ Finset.Icc 2 ⌊x⌋₊, c k) / Real.log x
        ≤ (κ * Real.log x + C) / Real.log x :=
          div_le_div_of_nonneg_right (h x hx le_rfl) hlogx.le
      _ = κ + C * (Real.log x)⁻¹ := by
          field_simp
  rw [integral_add (hk₁.const_mul κ) (hk₂'.const_mul C), integral_const_mul,
    integral_const_mul, hI₁, hI₂] at hmono
  rw [sum_Icc_div_log_eq, div_eq_mul_inv C]
  linarith

/-! ### The tilted weight `t ^ (1 / log z) / log t` -/

/-- For `1 < t ≤ z`, the tilted weight exceeds `1 / log t` by at most `2 / log z`. -/
private theorem rpow_inv_log_div_log_sub_mem {t z : ℝ} (ht : 1 < t) (htz : t ≤ z) :
    0 ≤ t ^ (1 / Real.log z) / Real.log t - 1 / Real.log t ∧
      t ^ (1 / Real.log z) / Real.log t - 1 / Real.log t ≤ 2 / Real.log z := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht
  have hlz : 0 < Real.log z := hlt.trans_le (Real.log_le_log ht0 htz)
  have hu0 : 0 ≤ Real.log t * (1 / Real.log z) := mul_nonneg hlt.le (one_div_nonneg.2 hlz.le)
  have hu1 : Real.log t * (1 / Real.log z) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one hlz).2 (Real.log_le_log ht0 htz)
  have hpow := Real.abs_rpow_sub_one_le ht0 ((abs_of_nonneg hu0).trans_le hu1)
  rw [abs_of_nonneg hu0] at hpow
  have h1 : 1 ≤ t ^ (1 / Real.log z) := Real.one_le_rpow ht.le (one_div_nonneg.2 hlz.le)
  rw [← sub_div]
  refine ⟨div_nonneg (sub_nonneg.2 h1) hlt.le, (div_le_iff₀ hlt).2 ?_⟩
  calc t ^ (1 / Real.log z) - 1 ≤ 2 * (Real.log t * (1 / Real.log z)) :=
        (le_abs_self _).trans hpow
    _ = 2 / Real.log z * Real.log t := by ring

/-- The sequence with partial sums `a log n + b` from `2`: its value at `2` is `a log 2 + b` and
its value at `k ≥ 3` is `a (log k - log (k - 1))`. -/
private noncomputable def logModel (a b : ℝ) (k : ℕ) : ℝ :=
  if k = 2 then a * Real.log 2 + b else a * (Real.log k - Real.log ((k - 1 : ℕ) : ℝ))

private theorem sum_Icc_logModel (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, logModel a b k = a * Real.log n + b := by
  induction n, hn using Nat.le_induction with
  | base => simp [logModel]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, logModel, ite_eq_right (by omega),
      Nat.add_sub_cancel]
    ring

/-- The model with parameters `max a 0` and `max b 0` is nonnegative and dominates the model with
parameters `a` and `b`. -/
private theorem logModel_le_logModel_max (a b : ℝ) (k : ℕ) :
    0 ≤ logModel (max a 0) (max b 0) k ∧ logModel a b k ≤ logModel (max a 0) (max b 0) k := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hΔ : 0 ≤ Real.log k - Real.log ((k - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero, sub_zero]
      exact Real.log_natCast_nonneg k
    · exact sub_nonneg.2 (Real.log_le_log (by exact_mod_cast h0)
        (by exact_mod_cast Nat.sub_le k 1))
  rw [logModel, logModel]
  split_ifs
  · exact ⟨add_nonneg (mul_nonneg (le_max_right a 0) hl2) (le_max_right b 0),
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left a 0) hl2) (le_max_left b 0)⟩
  · exact ⟨mul_nonneg (le_max_right a 0) hΔ, mul_le_mul_of_nonneg_right (le_max_left a 0) hΔ⟩

/-- The model sequence weighted by `1 / log`: for `z ≥ 2`,
`∑_{2 ≤ k ≤ z} logModel κ C k / log k ≤ κ log log z + B` with
`B = κ - κ log log 2 + (C + max (-κ) 0 * log (3 / 2)) / log 2`. -/
private theorem sum_Icc_logModel_div_log_le {κ C z : ℝ} (hz : 2 ≤ z) :
    ∑ k ∈ Finset.Icc 2 ⌊z⌋₊, logModel κ C k / Real.log k ≤
      κ * Real.log (Real.log z) + (κ - κ * Real.log (Real.log 2) +
        (C + max (-κ) 0 * Real.log (3 / 2)) / Real.log 2) := by
  refine sum_Icc_div_log_le_of_forall_sum_Icc_le hz fun t ht _ ↦ ?_
  have hn : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hn0 : (0 : ℝ) < ⌊t⌋₊ := by exact_mod_cast (by omega : 0 < ⌊t⌋₊)
  have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hδ0 : 0 ≤ Real.log t - Real.log ⌊t⌋₊ := sub_nonneg.2 (Real.log_le_log hn0 hnt)
  have hδ : Real.log t - Real.log ⌊t⌋₊ ≤ Real.log (3 / 2) := by
    rw [← Real.log_div (by linarith) hn0.ne']
    refine Real.log_le_log (div_pos (by linarith) hn0) ((div_le_iff₀ hn0).2 ?_)
    have h2 : (2 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hn
    linarith [Nat.lt_floor_add_one t]
  rw [sum_Icc_logModel κ C hn]
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left (-κ) 0) hδ0,
    mul_le_mul_of_nonneg_left hδ (le_max_right (-κ) 0)]

/-- The model sequence weighted by the excess of the tilted weight over `1 / log`:
`∑_{2 ≤ k ≤ z} logModel κ C k (k ^ (1 / log z) / log k - 1 / log k) ≤
2 (max κ 0 + max C 0 / log 2)`. -/
private theorem sum_Icc_logModel_mul_sub_le (κ C z : ℝ) :
    ∑ k ∈ Finset.Icc 2 ⌊z⌋₊, logModel κ C k *
        ((k : ℝ) ^ (1 / Real.log z) / Real.log k - 1 / Real.log k) ≤
      2 * (max κ 0 + max C 0 / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases lt_or_ge z 2 with hz | hz
  · rw [Finset.Icc_eq_empty (not_le.2 ((Nat.floor_lt' two_ne_zero).2 (by exact_mod_cast hz))),
      Finset.sum_empty]
    exact mul_nonneg zero_le_two
      (add_nonneg (le_max_right κ 0) (div_nonneg (le_max_right C 0) hl2.le))
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hNz : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hN2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 2 ⌊z⌋₊) :
      logModel κ C k * ((k : ℝ) ^ (1 / Real.log z) / Real.log k - 1 / Real.log k) ≤
        logModel (max κ 0) (max C 0) k * (2 / Real.log z) := by
    obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.1 hk
    obtain ⟨hv0, hv⟩ := rpow_inv_log_div_log_sub_mem (t := k) (z := z)
      (by exact_mod_cast (by omega : 1 < k)) ((Nat.cast_le.2 hkN).trans hNz)
    obtain ⟨he0, hle⟩ := logModel_le_logModel_max κ C k
    exact (mul_le_mul_of_nonneg_right hle hv0).trans (mul_le_mul_of_nonneg_left hv he0)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, sum_Icc_logModel _ _ hN2]
  have hlogN : Real.log ⌊z⌋₊ ≤ Real.log z :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊z⌋₊)) hNz
  have h1 : max κ 0 * Real.log ⌊z⌋₊ * (2 / Real.log z) ≤ 2 * max κ 0 := by
    have h := mul_le_mul_of_nonneg_left hlogN (le_max_right κ 0)
    calc max κ 0 * Real.log ⌊z⌋₊ * (2 / Real.log z)
        ≤ max κ 0 * Real.log z * (2 / Real.log z) :=
          mul_le_mul_of_nonneg_right h (div_nonneg zero_le_two hlz.le)
      _ = 2 * max κ 0 := by
          field_simp
  have h2 : max C 0 * (2 / Real.log z) ≤ 2 * (max C 0 / Real.log 2) := by
    rw [mul_div_assoc', mul_div_assoc', mul_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two (le_max_right C 0)) hl2
      (Real.log_le_log two_pos hz)
  linarith

/-- **Abel's inequality for the tilted weight.** If the partial sums of `c` from `2` are at most
those of `d` up to `N ≤ z`, then the same holds after weighting both by
`k ^ (1 / log z) / log k`, which is nonnegative and antitone on `[2, z]`. -/
private theorem sum_Icc_mul_rpow_div_log_le_sum_Icc_mul {c d : ℕ → ℝ} {z : ℝ} {N : ℕ}
    (hN : (N : ℝ) ≤ z)
    (h : ∀ n : ℕ, 2 ≤ n → n ≤ N → ∑ k ∈ Finset.Icc 2 n, c k ≤ ∑ k ∈ Finset.Icc 2 n, d k) :
    ∑ k ∈ Finset.Icc 2 N, c k * ((k : ℝ) ^ (1 / Real.log z) / Real.log k) ≤
      ∑ k ∈ Finset.Icc 2 N, d k * ((k : ℝ) ^ (1 / Real.log z) / Real.log k) := by
  have hshift (a : ℕ → ℝ) (m : ℕ) :
      ∑ k ∈ Finset.Icc 2 (m + 1), a k = ∑ i ∈ Finset.range m, a (2 + i) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show m + 1 + 1 - 2 = m by omega]
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have key := sum_range_smul_le_sum_range_smul (N := m) (f := fun i ↦ c (2 + i))
    (g := fun i ↦ d (2 + i))
    (w := fun i ↦ ((2 + i : ℕ) : ℝ) ^ (1 / Real.log z) / Real.log ((2 + i : ℕ) : ℝ))
    (fun k hk ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · simpa only [hshift] using h (k + 1) (by omega) (by omega))
    (fun i hi ↦ by
      have h2 : (1 : ℝ) < ((2 + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 + i)
      have h3 : ((2 + (i + 1) : ℕ) : ℝ) ≤ z :=
        le_trans (by exact_mod_cast (by omega : 2 + (i + 1) ≤ m + 1)) hN
      have hle : ((2 + i : ℕ) : ℝ) ≤ ((2 + (i + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 + i ≤ 2 + (i + 1))
      exact Real.antitoneOn_rpow_inv_log_div_log z ⟨h2, hle.trans h3⟩ ⟨h2.trans_le hle, h3⟩ hle)
    (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_natCast_nonneg _))
  rw [hshift, hshift]
  simpa only [smul_eq_mul, mul_comm] using key

/-- **A one-sided bound for partial sums with the tilted weight.** If `z ≥ 2` and the partial
sums `∑_{2 ≤ k ≤ n} c k` are at most `κ log n + C` for every natural number `2 ≤ n ≤ z`, then
`∑_{2 ≤ k ≤ z} c k k ^ (1 / log z) / log k ≤ κ log log z + A`, where
`A = κ - κ log log 2 + C / log 2 + 2 (|κ| + max C 0 / log 2)`. No sign condition on `c`, `κ` or
`C` and no lower bound on the partial sums is needed. -/
theorem sum_Icc_mul_rpow_div_log_le_of_forall_sum_Icc_le {c : ℕ → ℝ} {κ C z : ℝ} (hz : 2 ≤ z)
    (h : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ z → ∑ k ∈ Finset.Icc 2 n, c k ≤ κ * Real.log n + C) :
    ∑ k ∈ Finset.Icc 2 ⌊z⌋₊, c k * ((k : ℝ) ^ (1 / Real.log z) / Real.log k) ≤
      κ * Real.log (Real.log z) +
        (κ - κ * Real.log (Real.log 2) + C / Real.log 2 +
          2 * (|κ| + max C 0 / Real.log 2)) := by
  -- Compare `c` with the model sequence of partial sums `κ log n + C` by Abel's inequality, and
  -- split the weight of the model as `1 / log k` plus a part in `[0, 2 / log z]`.
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNz : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hcmp := sum_Icc_mul_rpow_div_log_le_sum_Icc_mul (c := c) (d := logModel κ C) hNz
    fun n hn hnN ↦ (h n hn ((Nat.cast_le.2 hnN).trans hNz)).trans_eq
      (sum_Icc_logModel κ C hn).symm
  have hsplit : ∑ k ∈ Finset.Icc 2 ⌊z⌋₊,
      logModel κ C k * ((k : ℝ) ^ (1 / Real.log z) / Real.log k) =
      ∑ k ∈ Finset.Icc 2 ⌊z⌋₊, logModel κ C k / Real.log k +
        ∑ k ∈ Finset.Icc 2 ⌊z⌋₊, logModel κ C k *
          ((k : ℝ) ^ (1 / Real.log z) / Real.log k - 1 / Real.log k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h32 : Real.log (3 / 2) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
  have hr : max (-κ) 0 * Real.log (3 / 2) / Real.log 2 ≤ max (-κ) 0 := by
    rw [div_le_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left h32 (le_max_right _ _)
  have hκ : max (-κ) 0 + 2 * max κ 0 ≤ 2 * |κ| := by
    rcases le_total 0 κ with hκ0 | hκ0
    · rw [max_eq_right (neg_nonpos.2 hκ0), max_eq_left hκ0, abs_of_nonneg hκ0, zero_add]
    · rw [max_eq_left (neg_nonneg.2 hκ0), max_eq_right hκ0, abs_of_nonpos hκ0]
      linarith
  have h1 := sum_Icc_logModel_div_log_le (κ := κ) (C := C) hz
  have h2 := sum_Icc_logModel_mul_sub_le κ C z
  rw [add_div] at h1
  linarith

end TauCeti
