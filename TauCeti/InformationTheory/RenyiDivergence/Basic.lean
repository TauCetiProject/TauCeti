/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.InformationTheory.Hellinger.Integral

/-!
# Rényi divergence

The Rényi divergence `renyiDiv` is defined from `hellingerIntegral`.
The lemmas `renyiDiv_eq_top_iff` and `renyiDiv_ne_top_iff` characterize when it is infinite
or finite, respectively. The computation lemmas `renyiDiv_eq_top_of_hellingerIntegral_eq_zero`
and `renyiDiv_eq_top_of_hellingerIntegral_eq_top` cover the two exceptional values of the integral,
and `renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top` gives the logarithmic formula otherwise.
For finite measures and orders in `(0, 1)`, `renyiDiv_eq_top_iff_mutuallySingular` characterizes
infinite divergence using `hellingerIntegral_lt_top` and `hellingerIntegral_eq_zero_iff`.
The skew symmetry `ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub` follows from
`hellingerIntegral_one_sub`.

Only the orders `0 < α`, `α ≠ 1` are meaningful: at `α = 1` the formula divides by `0` and gives
`0`, and at `α = 0` it gives `0` for every pair of probability measures. At order `1/2` it is
`-2 log` of the Hellinger affinity, at order `2` it is `log (1 + χ²)` with `χ²` the chi-squared
divergence, and the Kullback–Leibler divergence is its limit as `α → 1` (not proved here). It is
the divergence behind Rényi differential privacy.

## Main results

* `log_toReal_hellingerIntegral_div_nonneg`: for probability measures and `α ≥ 0` the real
  number `log H / (α - 1)` is never negative, so the definition loses nothing to truncation.
* `toReal_renyiDiv`: for probability measures and `α ≥ 0`, the identity
  `(renyiDiv α P Q).toReal = log H / (α - 1)`, and `hellingerIntegral_eq_ofReal_exp`
  recovers the Hellinger integral from a finite divergence.
* `ofReal_hellingerIntegral_sub_one_div_le_renyiDiv`: for `α ≤ 1` the divergence is at least
  `(H - 1) / (α - 1)`, where `H` counts as `0` if it is infinite and the quotient as `0` if it is
  negative.
* `renyiDiv_eq_toENNReal_inv_mul_log`: for probability measures and `α > 0`, the divergence is
  `(α - 1)⁻¹ * log H` with the extended logarithm, also where `H = 0` or `H = ∞`.
* `one_sub_mul_toReal_renyiDiv`: the same identity without a quotient,
  `(1 - α) * (renyiDiv α P Q).toReal = -log H`, valid at `α = 1` too.
* `renyiDiv_le_iff_of_one_lt`, `renyiDiv_le_iff_of_lt_one`: for a finite bound `c`, the inequality
  `D_α(P ‖ Q) ≤ c` is equivalent to an upper bound on the Hellinger integral by `exp ((α - 1) c)`
  for `α > 1` if the integral is nonzero, and to a lower bound by it for `α < 1` if the integral is
  finite.
* `renyiDiv_cond`: the divergence of a conditional law `Q[|A]` from `Q` is `-log Q(A)` for every
  order `α` with `0 < α`, `α ≠ 1`.
* `MeasureTheory.Measure.ofReal_one_sub_mul_renyiDiv_cond`: in the other direction,
  `(1 - α) D_α(Q ‖ Q[|A]) = -α log Q(A)` for `0 < α < 1`.
* `ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub`: the skew symmetry
  `(1 - α) D_α(P ‖ Q) = α D_{1-α}(Q ‖ P)` for `0 < α < 1`.
* `renyiDiv_eq_top_of_not_absolutelyContinuous`: for `α > 1` the divergence is `∞` unless
  `P ≪ Q`.
* `renyiDiv_eq_top_of_mutuallySingular`: the divergence of mutually singular σ-finite measures is
  `∞` for every order `α` with `0 < α`, `α ≠ 1`.
* `renyiDiv_one`: at `α = 1` the definition gives `0` for a nonzero finite `P` and a σ-finite `Q`.
* `renyiDiv_eq_zero_iff`: for probability measures and an order `α`, the divergence vanishes
  exactly when `P = Q`.
* `renyiDiv_eq_top_iff_mutuallySingular`: for `0 < α < 1` the divergence of finite measures is
  `∞` exactly when they are mutually singular.
* `renyiDiv_eq_add_of_hellingerIntegral_eq_mul`: if the Hellinger integral of a pair of measures is
  the product of those of two pairs of probability measures, its divergence is the sum of theirs.
* `isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity`: if the divergence of order `α ≠ 1`
  of σ-finite measures is finite, `(H_α(P, Q))⁻¹ • Q.withDensity ((dP/dQ)^α)` is a probability
  measure.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Definition 2, p. 4; Example 1, p. 1;
  Proposition 2, p. 11; Theorem 8, p. 8; Theorem 24, p. 15.
-/

public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Rényi divergence of order `α` from `P` to `Q`. For probability measures and
`0 < α` with `α ≠ 1`, this is the divergence of van Erven and Harremoës (Definition 2).
It is infinite when `hellingerIntegral α P Q` is zero or infinite, and otherwise is
`ENNReal.ofReal` of the real logarithm of that integral divided by `α - 1`.

At the other orders the value is a convention, not the divergence of that order in the source.
For probability measures the Hellinger integral of order `0` or `1` is `1`, so
`renyiDiv 0 P Q = 0` and `renyiDiv 1 P Q = 0`. These are neither the order `0` divergence
`-log Q(p > 0)` of the source nor the Kullback–Leibler divergence, which is the limit of
`renyiDiv α P Q` as `α` increases to `1`. For `α < 0` the truncation by `ENNReal.ofReal` makes the
divergence of probability measures `0` or `∞`. -/
noncomputable def renyiDiv (α : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  if hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ then ∞
  else ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1))

/-- The Rényi divergence is infinite exactly when the Hellinger integral is zero or infinite. -/
@[simp]
theorem renyiDiv_eq_top_iff {α : ℝ} {P Q : Measure X} :
    renyiDiv α P Q = ∞ ↔ hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ := by
  by_cases h : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [renyiDiv, ite_eq_left h]
    exact iff_of_true rfl h
  · rw [renyiDiv, ite_eq_right h]
    exact iff_of_false ENNReal.ofReal_ne_top h

/-- The Rényi divergence is finite exactly when the Hellinger integral is nonzero and finite.
This is not a `simp` rule because `renyiDiv_eq_top_iff` already gives the same normal form
under negation. -/
theorem renyiDiv_ne_top_iff {α : ℝ} {P Q : Measure X} :
    renyiDiv α P Q ≠ ∞ ↔ hellingerIntegral α P Q ≠ 0 ∧ hellingerIntegral α P Q ≠ ∞ := by
  simpa only [ne_eq, not_or] using not_congr renyiDiv_eq_top_iff

/-- For finite measures `P` and `Q` and `0 < α < 1`, the Rényi divergence is infinite exactly
when `P` and `Q` are mutually singular (cf. van Erven and Harremoës, Theorem 24). -/
theorem renyiDiv_eq_top_iff_mutuallySingular {P Q : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    renyiDiv α P Q = ∞ ↔ P ⟂ₘ Q := by
  have hfinite : hellingerIntegral α P Q ≠ ∞ :=
    (hellingerIntegral_lt_top hα0.le hα1.le).ne
  rw [renyiDiv_eq_top_iff, or_iff_left hfinite, hellingerIntegral_eq_zero_iff hα0 hα1]

/-- The Rényi divergence is infinite when the Hellinger integral is zero. -/
theorem renyiDiv_eq_top_of_hellingerIntegral_eq_zero {α : ℝ} {P Q : Measure X}
    (h : hellingerIntegral α P Q = 0) : renyiDiv α P Q = ∞ :=
  renyiDiv_eq_top_iff.mpr (Or.inl h)

/-- The Rényi divergence is infinite when the Hellinger integral is infinite. -/
theorem renyiDiv_eq_top_of_hellingerIntegral_eq_top {α : ℝ} {P Q : Measure X}
    (h : hellingerIntegral α P Q = ∞) : renyiDiv α P Q = ∞ :=
  renyiDiv_eq_top_iff.mpr (Or.inr h)

/-- For a nonzero finite Hellinger integral, the Rényi divergence is its real logarithm
divided by `α - 1`, converted to `ℝ≥0∞` by `ENNReal.ofReal`. -/
theorem renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top {α : ℝ} {P Q : Measure X}
    (h₀ : hellingerIntegral α P Q ≠ 0) (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1)) := by
  rw [renyiDiv, ite_eq_right (fun h ↦ h.elim h₀ htop)]

/-- Two pairs of measures, possibly on different spaces, with the same Hellinger integral of order
`α` have the same Rényi divergence of order `α`. -/
theorem renyiDiv_eq_of_hellingerIntegral_eq {Y : Type*} [MeasurableSpace Y] {α : ℝ}
    {P Q : Measure X} {P' Q' : Measure Y}
    (h : hellingerIntegral α P Q = hellingerIntegral α P' Q') :
    renyiDiv α P Q = renyiDiv α P' Q' := by
  rw [renyiDiv, renyiDiv, h]

/-- For `0 < α < 1`, swapping the measures and complementing the order preserves
the weighted Rényi divergence for arbitrary measures, with weights embedded by
`ENNReal.ofReal` (cf. van Erven and Harremoës, Proposition 2). -/
theorem ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub {P Q : Measure X} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal (1 - α) * renyiDiv α P Q =
      ENNReal.ofReal α * renyiDiv (1 - α) Q P := by
  have hswap : hellingerIntegral (1 - α) Q P = hellingerIntegral α P Q :=
    hellingerIntegral_one_sub α Q P
  by_cases h : renyiDiv α P Q = ∞
  · have htop : renyiDiv (1 - α) Q P = ∞ :=
      renyiDiv_eq_top_iff.mpr (hswap ▸ renyiDiv_eq_top_iff.mp h)
    rw [h, htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hα₁)),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hα₀)]
  · obtain ⟨hzero, htop⟩ := renyiDiv_ne_top_iff.mp h
    have hzeroSwap : hellingerIntegral (1 - α) Q P ≠ 0 := hswap ▸ hzero
    have htopSwap : hellingerIntegral (1 - α) Q P ≠ ∞ := hswap ▸ htop
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hzero htop,
      renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hzeroSwap htopSwap, hswap,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hα₁.le), ← ENNReal.ofReal_mul hα₀.le]
    congr 1
    have hleft : 1 - α = -(α - 1) := by ring
    have hden : (1 - α) - 1 = -α := sub_sub_cancel_left 1 α
    rw [hden, hleft]
    have hαne : α ≠ 0 := ne_of_gt hα₀
    have hαsubne : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁.ne
    field_simp [hαne, hαsubne]

variable {α : ℝ} {P Q : Measure X}

/-- For orders `α ≤ 1` and arbitrary measures, the Rényi divergence is at least
`(H - 1) / (α - 1)`, with `H` the Hellinger integral of order `α`, because `log x ≤ x - 1`.
Here `ENNReal.toReal` replaces an infinite `H` by `0`, and `ENNReal.ofReal` replaces a negative
quotient by `0`. For probability measures and `0 ≤ α < 1`, neither happens, since `H ≤ 1`, and the
lower bound is the difference quotient at one of the Hellinger integral as a function of the order,
since the integral of order one is then `1`. -/
theorem ofReal_hellingerIntegral_sub_one_div_le_renyiDiv (hα : α ≤ 1) :
    ENNReal.ofReal (((hellingerIntegral α P Q).toReal - 1) / (α - 1)) ≤ renyiDiv α P Q := by
  by_cases h : renyiDiv α P Q = ∞
  · exact h ▸ le_top
  obtain ⟨h₀, htop⟩ := renyiDiv_ne_top_iff.mp h
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h₀ htop]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonpos_of_le (sub_nonpos.mpr hα)
    (Real.log_le_sub_one_of_pos (ENNReal.toReal_pos h₀ htop)))

/-- For probability measures and `α ≥ 0`, the real number `log H / (α - 1)` is nonnegative, `H`
being the Hellinger integral of order `α`: `H ≤ 1` for `α ≤ 1` and `H ≥ 1` for `α ≥ 1`. -/
theorem log_toReal_hellingerIntegral_div_nonneg [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 ≤ α) : 0 ≤ Real.log (hellingerIntegral α P Q).toReal / (α - 1) := by
  by_cases htop : hellingerIntegral α P Q = ∞
  · simp [htop]
  rcases le_or_gt α 1 with hα1 | hα1
  · refine div_nonneg_of_nonpos (Real.log_nonpos ENNReal.toReal_nonneg ?_) (sub_nonpos.mpr hα1)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hellingerIntegral_le_one hα hα1)
  · refine div_nonneg (Real.log_nonneg ?_) (sub_pos.mpr hα1).le
    simpa using ENNReal.toReal_mono htop (one_le_hellingerIntegral (P := P) (Q := Q) hα1.le)

/-- For probability measures and `α ≥ 0`, the Rényi divergence, read as a real number, is
`log H / (α - 1)` with `H` the Hellinger integral of order `α`: by
`log_toReal_hellingerIntegral_div_nonneg` the truncation at `0` in the definition loses nothing.
When the divergence is `∞` both sides are `0`. -/
theorem toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα : 0 ≤ α) :
    (renyiDiv α P Q).toReal = Real.log (hellingerIntegral α P Q).toReal / (α - 1) := by
  by_cases h : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [renyiDiv_eq_top_iff.mpr h, ENNReal.toReal_top]
    rcases h with h | h <;> simp [h]
  obtain ⟨h0, htop⟩ := not_or.mp h
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop,
    ENNReal.toReal_ofReal (log_toReal_hellingerIntegral_div_nonneg hα)]

/-- For probability measures and an order `α > 0`, the Rényi divergence is `(α - 1)⁻¹ * log H` for
`H` the Hellinger integral and `log` the extended logarithm, including the cases `H = 0` and
`H = ∞`. At the order `1` both sides are the conventional value `0` of `renyiDiv`. -/
theorem renyiDiv_eq_toENNReal_inv_mul_log [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 < α) :
    renyiDiv α P Q =
      (((α - 1)⁻¹ : ℝ) * ENNReal.log (hellingerIntegral α P Q) : EReal).toENNReal := by
  by_cases h0 : hellingerIntegral α P Q = 0
  · -- The Hellinger integral of an order `α ≥ 1` does not vanish, since `P ≠ 0`.
    have hα1 : α < 1 := by
      by_contra! hα1
      exact IsProbabilityMeasure.ne_zero P ((hellingerIntegral_eq_zero_iff_of_one_le hα1).1 h0)
    rw [renyiDiv_eq_top_of_hellingerIntegral_eq_zero h0, h0, ENNReal.log_zero,
      EReal.coe_mul_bot_of_neg (inv_lt_zero.2 (by linarith)), EReal.toENNReal_top]
  by_cases htop : hellingerIntegral α P Q = ∞
  · -- The Hellinger integral of an order `0 ≤ α ≤ 1` is finite.
    have hα1 : 1 < α := by
      by_contra! hα1
      exact (hellingerIntegral_lt_top hα.le hα1).ne htop
    rw [renyiDiv_eq_top_of_hellingerIntegral_eq_top htop, htop, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.2 (by linarith)), EReal.toENNReal_top]
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop, ENNReal.log_pos_real h0 htop,
    ← EReal.coe_mul, EReal.real_coe_toENNReal, div_eq_inv_mul]

/-- For probability measures and `α ≥ 0`, `(1 - α) D_α(P ‖ Q)`, with the divergence read as a real
number, is `-log H` with `H` the Hellinger integral of order `α`. When the divergence is `∞` both
sides are `0`. -/
theorem one_sub_mul_toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 ≤ α) :
    (1 - α) * (renyiDiv α P Q).toReal = -Real.log (hellingerIntegral α P Q).toReal := by
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp
  rw [toReal_renyiDiv hα]
  field_simp [sub_ne_zero.mpr hα₁]
  ring

/-- For probability measures and `α ≥ 0`, a finite Rényi divergence determines the Hellinger
integral: `H = exp ((α - 1) D_α(P ‖ Q))`. -/
theorem hellingerIntegral_eq_ofReal_exp [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 ≤ α) (h : renyiDiv α P Q ≠ ∞) :
    hellingerIntegral α P Q = ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α P Q).toReal)) := by
  obtain ⟨h0, htop⟩ := not_or.mp (renyiDiv_eq_top_iff.not.mp h)
  rcases eq_or_ne α 1 with rfl | hα1
  · simp
  rw [toReal_renyiDiv hα, mul_div_cancel₀ _ (sub_ne_zero.mpr hα1),
    Real.exp_log (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]

/-- For `α > 1`, a nonzero Hellinger integral and `c ≠ ∞`, the bound `D_α(P ‖ Q) ≤ c` says that the
Hellinger integral is at most `exp ((α - 1) c)`. -/
theorem renyiDiv_le_iff_of_one_lt (hα : 1 < α) (h0 : hellingerIntegral α P Q ≠ 0) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : renyiDiv α P Q ≤ c ↔
      hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * c.toReal)) := by
  by_cases htop : hellingerIntegral α P Q = ∞
  · simp [renyiDiv_eq_top_of_hellingerIntegral_eq_top htop, htop, hc]
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop, ENNReal.ofReal_le_iff_le_toReal hc,
    div_le_iff₀' (sub_pos.mpr hα), Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 htop),
    ENNReal.le_ofReal_iff_toReal_le htop (Real.exp_nonneg _)]

/-- For `α < 1`, a finite Hellinger integral and `c ≠ ∞`, the bound `D_α(P ‖ Q) ≤ c` says that the
Hellinger integral is at least `exp ((α - 1) c)`. -/
theorem renyiDiv_le_iff_of_lt_one (hα : α < 1) (htop : hellingerIntegral α P Q ≠ ∞) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : renyiDiv α P Q ≤ c ↔
      ENNReal.ofReal (Real.exp ((α - 1) * c.toReal)) ≤ hellingerIntegral α P Q := by
  by_cases h0 : hellingerIntegral α P Q = 0
  · simp [renyiDiv_eq_top_of_hellingerIntegral_eq_zero h0, h0, hc, Real.exp_pos]
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop, ENNReal.ofReal_le_iff_le_toReal hc,
    div_le_iff_of_neg' (sub_neg.mpr hα), Real.le_log_iff_exp_le (ENNReal.toReal_pos h0 htop),
    ENNReal.ofReal_le_iff_le_toReal htop]

/-- The Rényi divergence of a probability measure from itself is `0`, for every order. -/
@[simp]
theorem renyiDiv_self (α : ℝ) (P : Measure X) [IsProbabilityMeasure P] : renyiDiv α P P = 0 := by
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by simp) (by simp)]
  simp

/-- The value of `renyiDiv` at the order `1` is `0` for a nonzero finite measure `P` and a σ-finite
measure `Q`: the Hellinger integral is `P(X)`, neither `0` nor `∞`, and the formula divides by
`1 - 1 = 0`. In general this is not the Kullback–Leibler divergence. -/
@[simp]
theorem renyiDiv_one (P Q : Measure X) [IsFiniteMeasure P] [NeZero P] [SigmaFinite Q] :
    renyiDiv 1 P Q = 0 := by
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by simp [NeZero.ne P]) (by simp), sub_self,
    div_zero, ENNReal.ofReal_zero]

/-- The Rényi divergence of the conditional law `Q[|A]` from a finite measure `Q` is `-log Q(A)`
for every order `α` with `0 < α`, `α ≠ 1`, when `A` is measurable with `Q(A) ≠ 0`: the Hellinger
integral is `Q(A)^(1-α)`. -/
theorem renyiDiv_cond [IsFiniteMeasure Q] {A : Set X} (hA : MeasurableSet A) (hQA : Q A ≠ 0)
    (hα0 : 0 < α) (hα1 : α ≠ 1) :
    renyiDiv α Q[|A] Q = ENNReal.ofReal (-Real.log (Q.real A)) := by
  have hQA' : Q A ≠ ∞ := measure_ne_top Q A
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top, hellingerIntegral_cond hA hQA hα0,
    ← ENNReal.toReal_rpow, Real.log_rpow (ENNReal.toReal_pos hQA hQA'), measureReal_def]
  · congr 1
    field_simp [sub_ne_zero.mpr hα1]
    ring
  · rw [hellingerIntegral_cond hA hQA hα0]
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hQA) hQA').ne'
  · rw [hellingerIntegral_cond hA hQA hα0]
    exact ENNReal.rpow_ne_top_of_ne_zero hQA hQA'

/-- For `0 < α < 1`, the weighted divergence `(1 - α) D_α(Q ‖ Q[|A])` of a finite measure `Q` from
its conditional law `Q[|A]` is `-α log Q(A)`, when `Q(A) ≠ 0`. The set `A` need not be
measurable. -/
theorem _root_.MeasureTheory.Measure.ofReal_one_sub_mul_renyiDiv_cond (Q : Measure X)
    [IsFiniteMeasure Q] {A : Set X} (hQA : Q A ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) :
    ENNReal.ofReal (1 - α) * renyiDiv α Q Q[|A] =
      ENNReal.ofReal α * ENNReal.ofReal (-Real.log (Q.real A)) := by
  -- Conditioning on `A` is the same as conditioning on its measurable hull.
  have hcond : Q[|toMeasurable Q A] = Q[|A] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_toMeasurable,
      Measure.restrict_toMeasurable (measure_ne_top Q A)]
  rw [ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub hα0 hα1, ← hcond,
    renyiDiv_cond (measurableSet_toMeasurable Q A) (by rwa [measure_toMeasurable])
      (sub_pos.2 hα1) (sub_lt_self 1 hα0).ne]
  simp only [measureReal_def, measure_toMeasurable]

/-- For `α > 1`, the Rényi divergence is `∞` unless `P` is absolutely continuous with respect to
`Q`. The converse fails: a finite Hellinger integral is not implied by `P ≪ Q`. -/
theorem renyiDiv_eq_top_of_not_absolutelyContinuous [SigmaFinite P] [SigmaFinite Q]
    (hα : 1 < α) (hPQ : ¬P ≪ Q) : renyiDiv α P Q = ∞ :=
  renyiDiv_eq_top_iff.mpr (.inr (hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ))

/-- The Rényi divergence of mutually singular σ-finite measures is `∞` for every order `α` with
`0 < α`, `α ≠ 1`. -/
theorem renyiDiv_eq_top_of_mutuallySingular [SigmaFinite P] [SigmaFinite Q] (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hPQ : P ⟂ₘ Q) : renyiDiv α P Q = ∞ := by
  rcases hα1.lt_or_gt with hα1 | hα1
  · exact renyiDiv_eq_top_of_hellingerIntegral_eq_zero
      ((hellingerIntegral_eq_zero_iff hα0 hα1).mpr hPQ)
  by_cases hac : P ≪ Q
  · exact renyiDiv_eq_top_of_hellingerIntegral_eq_zero
      ((hellingerIntegral_eq_zero_iff_of_one_le hα1.le).mpr
        (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hPQ))
  · exact renyiDiv_eq_top_of_not_absolutelyContinuous hα1 hac

/-- For probability measures and `α ≥ 0`, the Rényi divergence vanishes exactly when the
Hellinger integral is `1`. -/
theorem renyiDiv_eq_zero_iff_hellingerIntegral_eq_one [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hα : 0 ≤ α) : renyiDiv α P Q = 0 ↔ hellingerIntegral α P Q = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hellingerIntegral_eq_ofReal_exp hα (h ▸ ENNReal.zero_ne_top), h]
    simp
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (h ▸ one_ne_zero) (h ▸ ENNReal.one_ne_top),
    h]
  simp

/-- Positivity of the Rényi divergence: for probability measures and an order `α`
(`0 < α`, `α ≠ 1`), `D_α(P ‖ Q) = 0` exactly when `P = Q`. -/
theorem renyiDiv_eq_zero_iff [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα0 : 0 < α)
    (hα1 : α ≠ 1) : renyiDiv α P Q = 0 ↔ P = Q := by
  rw [renyiDiv_eq_zero_iff_hellingerIntegral_eq_one hα0.le, hellingerIntegral_eq_one_iff hα0 hα1]

/-- If the Rényi divergence of order `α ≠ 1` of `P` from `Q` is finite, for σ-finite measures, the
geometric mean `Q.withDensity ((dP/dQ)^α)` has mass `H_α(P, Q)`, and dividing by it gives a
probability measure. -/
theorem isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity [SigmaFinite P] [SigmaFinite Q]
    (hα : α ≠ 1) (hD : renyiDiv α P Q ≠ ∞) :
    IsProbabilityMeasure
      ((hellingerIntegral α P Q)⁻¹ • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) := by
  obtain ⟨h0, htop⟩ := renyiDiv_ne_top_iff.mp hD
  constructor
  rw [smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul,
    ← hellingerIntegral_eq_lintegral_rnDeriv_rpow
      (lt_one_or_absolutelyContinuous_of_hellingerIntegral_ne_top hα htop),
    ENNReal.inv_mul_cancel h0 htop]

section Additivity

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- If the Hellinger integral of order `α` of a pair `P`, `Q` is the product of the Hellinger
integrals of two pairs of probability measures, and the Rényi divergence of the first pair is
infinite, then so is the Rényi divergence of `P` from `Q`. -/
private lemma renyiDiv_eq_top_of_hellingerIntegral_eq_mul {P Q : Measure X} {P₁ Q₁ : Measure Y}
    {P₂ Q₂ : Measure Z} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (h : hellingerIntegral α P Q = hellingerIntegral α P₁ Q₁ * hellingerIntegral α P₂ Q₂)
    (h₁ : renyiDiv α P₁ Q₁ = ∞) : renyiDiv α P Q = ∞ := by
  -- The Hellinger integral of the first pair is `0`, and then so is the product, or `∞`, and then
  -- the second factor is at least `1` and the product is `∞`.
  rw [renyiDiv_eq_top_iff, h]
  rcases renyiDiv_eq_top_iff.mp h₁ with ha | ha
  · exact .inl (by rw [ha, zero_mul])
  · -- An infinite Hellinger integral of probability measures forces `α < 0` or `α > 1`.
    have h1 : 1 ≤ hellingerIntegral α P₂ Q₂ := by
      rcases le_or_gt α 0 with hα | hα
      · exact one_le_hellingerIntegral_of_nonpos hα
      rcases le_or_gt α 1 with hα1 | hα1
      · exact absurd ha (hellingerIntegral_lt_top hα.le hα1).ne
      · exact one_le_hellingerIntegral hα1.le
    exact .inr (by rw [ha, ENNReal.top_mul (zero_lt_one.trans_le h1).ne'])

/-- If the Hellinger integral of order `α` of a pair `P`, `Q` is the product of the Hellinger
integrals of two pairs of probability measures, then the Rényi divergence of `P` from `Q` is the
sum of their Rényi divergences, for every real `α`. -/
theorem renyiDiv_eq_add_of_hellingerIntegral_eq_mul {P Q : Measure X} {P₁ Q₁ : Measure Y}
    {P₂ Q₂ : Measure Z} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (h : hellingerIntegral α P Q = hellingerIntegral α P₁ Q₁ * hellingerIntegral α P₂ Q₂) :
    renyiDiv α P Q = renyiDiv α P₁ Q₁ + renyiDiv α P₂ Q₂ := by
  by_cases h₁ : renyiDiv α P₁ Q₁ = ∞
  · rw [h₁, top_add, renyiDiv_eq_top_of_hellingerIntegral_eq_mul h h₁]
  by_cases h₂ : renyiDiv α P₂ Q₂ = ∞
  · rw [h₂, add_top, renyiDiv_eq_top_of_hellingerIntegral_eq_mul (h.trans (mul_comm _ _)) h₂]
  -- Finite summands: the logarithm of the product is the sum of the logarithms.
  obtain ⟨ha0, hatop⟩ := renyiDiv_ne_top_iff.mp h₁
  obtain ⟨hb0, hbtop⟩ := renyiDiv_ne_top_iff.mp h₂
  have h0 : hellingerIntegral α P Q ≠ 0 := by rw [h]; exact mul_ne_zero ha0 hb0
  have htop : hellingerIntegral α P Q ≠ ∞ := by rw [h]; exact ENNReal.mul_ne_top hatop hbtop
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top ha0 hatop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hb0 hbtop, h, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos ha0 hatop).ne' (ENNReal.toReal_pos hb0 hbtop).ne', add_div]
  rcases le_or_gt 0 α with hα | hα
  · exact ENNReal.ofReal_add (log_toReal_hellingerIntegral_div_nonneg hα)
      (log_toReal_hellingerIntegral_div_nonneg hα)
  -- For `α < 0` both Hellinger integrals are at least `1`, and all three terms are `0`.
  have hle (H : ℝ≥0∞) (h1 : 1 ≤ H) (hH : H ≠ ∞) : Real.log H.toReal / (α - 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos
      (Real.log_nonneg (by simpa using ENNReal.toReal_mono hH h1)) (by linarith)
  have ha := hle _ (one_le_hellingerIntegral_of_nonpos (P := P₁) (Q := Q₁) hα.le) hatop
  have hb := hle _ (one_le_hellingerIntegral_of_nonpos (P := P₂) (Q := Q₂) hα.le) hbtop
  simp [ENNReal.ofReal_of_nonpos, ha, hb, add_nonpos ha hb]

end Additivity

end TauCeti
