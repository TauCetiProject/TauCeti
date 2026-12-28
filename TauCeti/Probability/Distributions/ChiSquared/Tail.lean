/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Moments.Basic

/-!
# Chi-squared tail bounds

For `Z` of law `chiSquaredMeasure k` and `t ≥ 0`,

* `P(Z - k ≥ 2√(kt) + 2t) ≤ e^{-t}` (`TauCeti.Probability.chiSquared_tail_upper`);
* `P(k - Z > 2√(kt)) ≤ e^{-t}` (`TauCeti.Probability.chiSquared_tail_lower`).

These are the sub-gamma tail bounds of Boucheron, Lugosi and Massart, *Concentration
Inequalities*, §2.4, pp. 28–29, and Example 2.7, p. 33: `χ²ₖ` is sub-gamma on the right with
variance factor `2k` and scale `2`, and on the left with variance factor `2k` and scale `0`.

Together they control the deviation of a chi-squared variable from its mean `k`: with
probability at least `1 - 2e^{-t}`, `|Z - k| ≤ 2√(kt) + 2t`. So the fluctuations are of order
`√k`, Gaussian-like for `t ≲ k` and exponential for larger `t`. They are the basic input for
the norm concentration of Gaussian vectors, `‖g‖² ~ χ²ₙ` for `g` standard Gaussian in `ℝⁿ`.

Both bounds are stated for every real `k` and `t`: for `k < 0` the measure `chiSquaredMeasure k`
is zero, and for `t < 0` the right-hand side `e^{-t}` exceeds `1`.
The lower event is strict: for `k = 0` the law is the Dirac mass at `0`, and the non-strict
event `{Z ≤ 0}` would have probability `1`.

The file also proves the optimised Chernoff bounds in rate-function form: for `β ≥ 1`,

* `P(Z ≥ βk) ≤ exp(-k(β - 1 - log β)/2)` (`TauCeti.Probability.chiSquared_tail_upper_rate`),

and for `β ≤ 1`,

* `P(Z ≤ βk) ≤ exp(-k(β - 1 - log β)/2)` (`TauCeti.Probability.chiSquared_tail_lower_rate`).

The exponent `(β - 1 - log β)/2` is the Cramér rate function of `χ²₁` at `β`, attained by the
Chernoff bound at `s = (1 - 1/β)/2`. These are the bounds behind the Johnson–Lindenstrauss lemma
in the proof of Dasgupta and Gupta, Lemma 2.2, where they are optimised in the same way. For
`β ≤ 0` and `k > 0` the lower event is null; there the right-hand side involves Mathlib's
conventions for `log`, and the bound carries no information.

With the Johnson–Lindenstrauss exponent `g(ε) = ε² / 2 - ε³ / 3`, these give, for every `ε ≥ 0`,

* `P(Z ≥ (1 + ε) k) ≤ exp (-k g(ε) / 2)` (`TauCeti.Probability.chiSquared_tail_upper_jl`);
* `P(Z < (1 - ε) k) ≤ exp (-k g(ε) / 2)` (`TauCeti.Probability.chiSquared_tail_lower_jl`),

by the estimates `ε - log (1 + ε) ≥ g(ε)` and `-ε - log (1 - ε) ≥ ε² / 2`.

The four bounds hold for every variable `X` whose moment-generating function is at most
`(1 - 2tτ) ^ (-(k / 2))`, that of `τ` times a chi-squared variable with `k` degrees of freedom,
for every `t ≥ 0` with `2tτ < 1` (upper tails) or every `t ≤ 0` (lower tails), with the
thresholds scaled by `τ > 0`
(`TauCeti.Probability.measureReal_ge_le_exp_of_mgf_le`,
`TauCeti.Probability.measureReal_le_le_exp_of_mgf_le`,
`TauCeti.Probability.measureReal_one_add_mul_ge_le_exp_of_mgf_le` and, for `X ≥ 0` almost
everywhere, `TauCeti.Probability.measureReal_lt_one_sub_mul_le_exp_of_mgf_le`). The chi-squared
bounds are the case `τ = 1`.

The four bounds also need an integrable exponential moment `exp (t X)` for the same `t`.

The two tails with the thresholds `(1 ± ε) k τ` together bound the two-sided relative deviation
event `|X / k - τ| > ε τ` (`TauCeti.Probability.measureReal_mul_lt_abs_inv_mul_sub_le`).

## References

* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
  Random Structures and Algorithms 22 (2003), 60–65, Lemma 2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

/-- The upper chi-squared tail: for `Z` of law `χ²ₖ`, `P(Z ≥ k + 2√(kt) + 2t) ≤ e^{-t}`
(Boucheron–Lugosi–Massart, §2.4 and Example 2.7). The bound is trivial for `k < 0` or `t < 0`. -/
theorem chiSquared_tail_upper (k t : ℝ) :
    (chiSquaredMeasure k).real {z | k + 2 * √(k * t) + 2 * t ≤ z} ≤ exp (-t) := by
  rcases lt_or_ge k 0 with hk | hk0
  · simp only [chiSquaredMeasure_of_neg hk, measureReal_zero]
    positivity
  have := isProbabilityMeasure_chiSquaredMeasure hk0
  rcases lt_or_ge t 0 with ht | ht
  · exact measureReal_le_one.trans (one_le_exp (by linarith))
  rcases hk0.eq_or_lt with rfl | hk
  · rcases ht.eq_or_lt with rfl | ht
    · simp
    · rw [chiSquaredMeasure_zero, measureReal_def, Measure.dirac_apply,
        indicator_of_notMem (by simpa using ht)]
      positivity
  -- Cramér–Chernoff with the cumulant-generating function `-(k / 2) log (1 - 2s)` at the rate
  -- `s = r / (q + 2r)`, where `q = √k` and `r = √t`, and `log y ≤ (y - y⁻¹) / 2` for `y ≥ 1`.
  set q := √k
  set r := √t
  have hq : 0 < q := sqrt_pos.2 hk
  have hr : 0 ≤ r := sqrt_nonneg t
  have hkq : k = q ^ 2 := (sq_sqrt (hk0)).symm
  have htr : t = r ^ 2 := (sq_sqrt ht).symm
  have hq2r : 0 < q + 2 * r := by positivity
  set s := r / (q + 2 * r)
  have hs : 0 ≤ s := by positivity
  have hs2 : s < 2⁻¹ := by
    rw [div_lt_iff₀ hq2r]
    linarith
  have hint : s ∈ integrableExpSet id (chiSquaredMeasure k) := by
    rwa [integrableExpSet_id_chiSquaredMeasure hk, one_div]
  refine (measure_ge_le_exp_cgf (X := id) _ hs hint).trans (exp_le_exp.2 ?_)
  rw [cgf_id_chiSquaredMeasure (hk0) hs2]
  -- `1 - 2s = y⁻¹` with `y = (q + 2r) / q ≥ 1`.
  set y := (q + 2 * r) / q
  have hy : 1 ≤ y := by rw [le_div_iff₀ hq]; linarith
  have hy0 : 0 < y := by positivity
  have h1 : 1 - 2 * s = y⁻¹ := by
    simp only [s, y]
    field_simp
    ring
  have hlog : log y ≤ (y - y⁻¹) / 2 := by
    rw [← sinh_log hy0]
    exact self_le_sinh_iff.2 (log_nonneg hy)
  have hkt : √(k * t) = q * r := sqrt_mul (hk0) t
  rw [h1, log_inv, hkt, hkq, htr]
  have key :
      -s * (q ^ 2 + 2 * (q * r) + 2 * r ^ 2) + q ^ 2 / 2 * ((y - y⁻¹) / 2) = -r ^ 2 := by
    simp only [s, y]
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ q ^ 2 / 2)]

/-- The lower chi-squared tail: for `Z` of law `χ²ₖ`, `P(Z < k - 2√(kt)) ≤ e^{-t}`. The event is
strict, so that `k = 0` (`chiSquaredMeasure 0 = dirac 0`) is covered; the bound is trivial for
`k < 0` or `t < 0`. -/
theorem chiSquared_tail_lower (k t : ℝ) :
    (chiSquaredMeasure k).real {z | z < k - 2 * √(k * t)} ≤ exp (-t) := by
  rcases lt_or_ge k 0 with hk | hk0
  · simp only [chiSquaredMeasure_of_neg hk, measureReal_zero]
    positivity
  have := isProbabilityMeasure_chiSquaredMeasure hk0
  rcases lt_or_ge t 0 with ht | ht
  · exact measureReal_le_one.trans (one_le_exp (by linarith))
  rcases hk0.eq_or_lt with rfl | hk
  · rw [chiSquaredMeasure_zero, measureReal_def, Measure.dirac_apply,
      indicator_of_notMem (by simp)]
    positivity
  -- Cramér–Chernoff with the cumulant-generating function `-(k / 2) log (1 - 2s)` at the rate
  -- `s = -r / q`, where `q = √k` and `r = √t`, and `2x / (x + 2) ≤ log (1 + x)` for `x ≥ 0`.
  set q := √k
  set r := √t
  have hq : 0 < q := sqrt_pos.2 hk
  have hr : 0 ≤ r := sqrt_nonneg t
  have hkq : k = q ^ 2 := (sq_sqrt (hk0)).symm
  have htr : t = r ^ 2 := (sq_sqrt ht).symm
  set l := r / q
  have hl : 0 ≤ l := by positivity
  have hint : -l ∈ integrableExpSet id (chiSquaredMeasure k) := by
    rw [integrableExpSet_id_chiSquaredMeasure hk]
    exact (neg_nonpos.2 hl).trans_lt one_half_pos
  have hmono : (chiSquaredMeasure k).real {z | z < k - 2 * √(k * t)} ≤
      (chiSquaredMeasure k).real {z | id z ≤ k - 2 * √(k * t)} :=
    measureReal_mono (fun z hz ↦ le_of_lt hz.out)
  refine hmono.trans <| (measure_le_le_exp_cgf (X := id) _ (neg_nonpos.2 hl) hint).trans
    (exp_le_exp.2 ?_)
  rw [cgf_id_chiSquaredMeasure (hk0) (by linarith)]
  have hlog : 2 * (2 * l) / (2 * l + 2) ≤ log (1 + 2 * l) :=
    le_log_one_add_of_nonneg (by positivity)
  have hkt : √(k * t) = q * r := sqrt_mul (hk0) t
  -- At the rate `-l` the logarithm in the cgf is `log (1 + 2l)`, matching `hlog`.
  have hrate : 1 - 2 * -l = 1 + 2 * l := by ring
  rw [hkt, hkq, htr, hrate]
  have key : - -l * (q ^ 2 - 2 * (q * r)) + -(q ^ 2 / 2) * (2 * (2 * l) / (2 * l + 2)) =
      -r ^ 2 - r ^ 3 / (q + r) := by
    simp only [l]
    field_simp
    ring
  have hr3 : 0 ≤ r ^ 3 / (q + r) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ q ^ 2 / 2)]

/-! ### Variables whose moment-generating function is dominated by a chi-squared one -/

section MgfLe

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {k τ : ℝ}

/-- The value of the Chernoff bound at the rate `(1 - β⁻¹) / (2τ)` and the threshold `βkτ` for
the moment-generating function `(1 - 2tτ) ^ (-(k / 2))` of `τ` times a chi-squared variable with
`k` degrees of freedom: it is `exp (-k (β - 1 - log β) / 2)`. -/
private theorem exp_mul_rpow_chernoff {β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    exp (-((1 - β⁻¹) / 2 / τ) * (β * k * τ)) * (1 - 2 * ((1 - β⁻¹) / 2 / τ) * τ) ^ (-(k / 2)) =
      exp (-(k * (β - 1 - log β) / 2)) := by
  have h1 : 1 - 2 * ((1 - β⁻¹) / 2 / τ) * τ = β⁻¹ := by
    field_simp
    ring
  rw [h1, rpow_def_of_pos (inv_pos.2 hβ), log_inv, ← exp_add]
  congr 1
  field_simp
  ring

/-- The upper tail in rate-function form of a variable `X` whose moment-generating function is at
most `(1 - 2tτ) ^ (-(k / 2))`, the moment-generating function of `τ` times a chi-squared variable
with `k` degrees of freedom, for every `t ≥ 0` with `2tτ < 1`: for `β ≥ 1`,
`P(X ≥ βkτ) ≤ exp (-k (β - 1 - log β) / 2)`.

`X` must also have an integrable exponential moment `exp (t X)` for every `t ≥ 0` with `2tτ < 1`. -/
theorem measureReal_ge_le_exp_of_mgf_le (hτ : 0 < τ)
    (hint : ∀ t, 0 ≤ t → 2 * t * τ < 1 → t ∈ integrableExpSet X μ)
    (hmgf : ∀ t, 0 ≤ t → 2 * t * τ < 1 → mgf X μ t ≤ (1 - 2 * t * τ) ^ (-(k / 2))) {β : ℝ}
    (hβ : 1 ≤ β) :
    μ.real {ω | β * k * τ ≤ X ω} ≤ exp (-(k * (β - 1 - log β) / 2)) := by
  have := zero_mem_integrableExpSet_iff.1 (hint 0 le_rfl (by simp))
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hs : 0 ≤ (1 - β⁻¹) / 2 / τ :=
    div_nonneg (by linarith [inv_le_one_of_one_le₀ hβ]) hτ.le
  have ht : 2 * ((1 - β⁻¹) / 2 / τ) * τ < 1 := by
    field_simp
    linarith [inv_pos.2 hβ0]
  refine (measure_ge_le_exp_mul_mgf _ hs (hint _ hs ht)).trans ?_
  rw [← exp_mul_rpow_chernoff hτ hβ0]
  exact mul_le_mul_of_nonneg_left (hmgf _ hs ht) (exp_pos _).le

/-- The lower tail in rate-function form of a variable `X` whose moment-generating function is at
most `(1 - 2tτ) ^ (-(k / 2))`, the moment-generating function of `τ` times a chi-squared variable
with `k` degrees of freedom, for every `t ≤ 0`: for `0 < β ≤ 1`,
`P(X ≤ βkτ) ≤ exp (-k (β - 1 - log β) / 2)`.

`X` must also have an integrable exponential moment `exp (t X)` for every `t ≤ 0`. -/
theorem measureReal_le_le_exp_of_mgf_le (hτ : 0 < τ)
    (hint : ∀ t, t ≤ 0 → t ∈ integrableExpSet X μ)
    (hmgf : ∀ t, t ≤ 0 → mgf X μ t ≤ (1 - 2 * t * τ) ^ (-(k / 2))) {β : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1) :
    μ.real {ω | X ω ≤ β * k * τ} ≤ exp (-(k * (β - 1 - log β) / 2)) := by
  have := zero_mem_integrableExpSet_iff.1 (hint 0 le_rfl)
  have hs : (1 - β⁻¹) / 2 / τ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [(one_le_inv₀ hβ0).2 hβ]) hτ.le
  refine (measure_le_le_exp_mul_mgf _ hs (hint _ hs)).trans ?_
  rw [← exp_mul_rpow_chernoff hτ hβ0]
  exact mul_le_mul_of_nonneg_left (hmgf _ hs) (exp_pos _).le

/-- The upper tail with the Johnson-Lindenstrauss exponent of a variable `X` whose
moment-generating function is at most `(1 - 2tτ) ^ (-(k / 2))` for every `t ≥ 0` with `2tτ < 1`:
for `k ≥ 0` and `ε ≥ 0`, `P(X ≥ (1 + ε) k τ) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`.

`X` must also have an integrable exponential moment `exp (t X)` for every `t ≥ 0` with `2tτ < 1`. -/
theorem measureReal_one_add_mul_ge_le_exp_of_mgf_le (hk : 0 ≤ k) (hτ : 0 < τ)
    (hint : ∀ t, 0 ≤ t → 2 * t * τ < 1 → t ∈ integrableExpSet X μ)
    (hmgf : ∀ t, 0 ≤ t → 2 * t * τ < 1 → mgf X μ t ≤ (1 - 2 * t * τ) ^ (-(k / 2))) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | (1 + ε) * k * τ ≤ X ω} ≤ exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  refine (measureReal_ge_le_exp_of_mgf_le hτ hint hmgf (by linarith)).trans (exp_le_exp.2 ?_)
  -- `ε - log (1 + ε) ≥ ε² / 2 - ε³ / 3`.
  have := log_one_add_le_cubic hε
  have : k * (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ k * ((1 + ε) - 1 - log (1 + ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  linarith

/-- The lower tail with the Johnson-Lindenstrauss exponent of a nonnegative variable `X` whose
moment-generating function is at most `(1 - 2tτ) ^ (-(k / 2))` for every `t ≤ 0`:
for `k ≥ 0` and `ε ≥ 0`, `P(X < (1 - ε) k τ) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`. For `ε ≥ 1` the
event is null.

`X` must also have an integrable exponential moment `exp (t X)` for every `t ≤ 0`. -/
theorem measureReal_lt_one_sub_mul_le_exp_of_mgf_le (hk : 0 ≤ k) (hτ : 0 < τ)
    (hint : ∀ t, t ≤ 0 → t ∈ integrableExpSet X μ)
    (hmgf : ∀ t, t ≤ 0 → mgf X μ t ≤ (1 - 2 * t * τ) ^ (-(k / 2)))
    (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | X ω < (1 - ε) * k * τ} ≤ exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  rcases lt_or_ge ε 1 with hε1 | hε1
  · have := zero_mem_integrableExpSet_iff.1 (hint 0 le_rfl)
    refine (measureReal_mono fun ω hω ↦ le_of_lt hω.out).trans
      ((measureReal_le_le_exp_of_mgf_le hτ hint hmgf (by linarith) (by linarith)).trans
        (exp_le_exp.2 ?_))
    -- `-ε - log (1 - ε) ≥ ε² / 2 ≥ ε² / 2 - ε³ / 3`.
    have := Real.neg_log_one_sub_sub_sum_Icc_nonneg hε hε1 2
    norm_num [Finset.sum_Icc_succ_top] at this
    have : k * (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ k * ((1 - ε) - 1 - log (1 - ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hε 3]) hk
    linarith
  · -- The event lies in the null set where `X < 0`.
    have hnull : μ {ω | X ω < (1 - ε) * k * τ} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hX)
      exact not_le.2 (hω.out.trans_le (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hk) hτ.le))
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity

/-- For `k ≥ 0`, the relative deviation event `ε τ < |k⁻¹ X - τ|` has at most the sum of the
measures of the events `X ≥ (1 + ε) k τ` and `X < (1 - ε) k τ`. The numbers `ε` and `τ` may have
any sign. -/
theorem measureReal_mul_lt_abs_inv_mul_sub_le [IsFiniteMeasure μ] (hk : 0 ≤ k) (ε : ℝ) :
    μ.real {ω | ε * τ < |k⁻¹ * X ω - τ|} ≤
      μ.real {ω | (1 + ε) * k * τ ≤ X ω} + μ.real {ω | X ω < (1 - ε) * k * τ} := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [mem_union, mem_ofPred_eq] at hω ⊢
  rcases hk.eq_or_lt with rfl | hk
  · -- For `k = 0` the two events cover the whole space.
    simpa using le_or_gt 0 (X ω)
  have hkX : k * (k⁻¹ * X ω) = X ω := mul_inv_cancel_left₀ hk.ne' _
  rcases lt_abs.1 hω with h | h
  · exact Or.inl (by nlinarith [mul_lt_mul_of_pos_left h hk])
  · exact Or.inr (by nlinarith [mul_lt_mul_of_pos_left h hk])

end MgfLe

/-! ### Chi-squared tails in rate-function form -/

/-- For `k ≥ 0` and `2t < 1`, the exponential moment of order `t` of `χ²ₖ` is finite. -/
private theorem mem_integrableExpSet_id_chiSquaredMeasure {k t : ℝ} (hk : 0 ≤ k)
    (ht : 2 * t * 1 < 1) : t ∈ integrableExpSet id (chiSquaredMeasure k) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp
  · rw [integrableExpSet_id_chiSquaredMeasure hk]
    exact Set.mem_Iio.2 (by linarith)

/-- For `k ≥ 0` and `2t < 1`, the moment-generating function of `χ²ₖ` at `t` is
`(1 - 2t) ^ (-(k / 2))`, written with the scale `τ = 1`. -/
private theorem mgf_id_chiSquaredMeasure_le {k t : ℝ} (hk : 0 ≤ k) (ht : 2 * t * 1 < 1) :
    mgf id (chiSquaredMeasure k) t ≤ (1 - 2 * t * 1) ^ (-(k / 2)) :=
  (mgf_id_chiSquaredMeasure hk (by linarith)).le.trans_eq (by rw [mul_one])

/-- The upper chi-squared tail in rate-function form: for `Z` of law `χ²ₖ` and `β ≥ 1`,
`P(Z ≥ βk) ≤ exp(-k(β - 1 - log β)/2)` (Dasgupta–Gupta, Lemma 2.2). The bound holds for every
real `k`, trivially for `k ≤ 0`. -/
theorem chiSquared_tail_upper_rate {k β : ℝ} (hβ : 1 ≤ β) :
    (chiSquaredMeasure k).real {z | β * k ≤ z} ≤ exp (-(k * (β - 1 - log β) / 2)) := by
  rcases lt_or_ge k 0 with hk | hk0
  · simp only [chiSquaredMeasure_of_neg hk, measureReal_zero]
    positivity
  simpa only [mul_one, id_eq] using measureReal_ge_le_exp_of_mgf_le one_pos
    (fun _ _ ↦ mem_integrableExpSet_id_chiSquaredMeasure hk0)
    (fun _ _ ↦ mgf_id_chiSquaredMeasure_le hk0) hβ

/-- The lower chi-squared tail in rate-function form: for `Z` of law `χ²ₖ` and `β ≤ 1`,
`P(Z ≤ βk) ≤ exp(-k(β - 1 - log β)/2)` (Dasgupta–Gupta, Lemma 2.2). The bound holds for every
real `k`, trivially for `k ≤ 0`. For `β ≤ 0` and `k > 0` the event is null, since `Z > 0` almost
surely; there the right-hand side uses Mathlib's conventions `log 0 = 0` and `log β = log |β|`. -/
theorem chiSquared_tail_lower_rate {k β : ℝ} (hβ : β ≤ 1) :
    (chiSquaredMeasure k).real {z | z ≤ β * k} ≤ exp (-(k * (β - 1 - log β) / 2)) := by
  rcases lt_or_ge k 0 with hk | hk0
  · simp only [chiSquaredMeasure_of_neg hk, measureReal_zero]
    positivity
  have := isProbabilityMeasure_chiSquaredMeasure hk0
  rcases hk0.eq_or_lt with rfl | hk
  · simp
  rcases le_or_gt β 0 with hβ0 | hβ0
  · -- The event lies in the null half-line `z ≤ 0`.
    have hnull : (chiSquaredMeasure k).real {z | z ≤ β * k} = 0 := by
      refine (measureReal_eq_zero_iff (measure_ne_top _ _)).2 <| measure_mono_null (fun z hz ↦ ?_)
        (ae_iff.1 (ae_pos_chiSquaredMeasure hk))
      exact not_lt.2 (le_trans hz.out (mul_nonpos_of_nonpos_of_nonneg hβ0 hk.le))
    rw [hnull]
    positivity
  simpa only [mul_one, id_eq] using measureReal_le_le_exp_of_mgf_le one_pos
    (fun _ ht ↦ mem_integrableExpSet_id_chiSquaredMeasure hk0 (by linarith))
    (fun _ ht ↦ mgf_id_chiSquaredMeasure_le hk0 (by linarith)) hβ0 hβ

/-- The upper chi-squared tail with the Johnson–Lindenstrauss exponent: for `Z` of law `χ²ₖ` and
`ε ≥ 0`, `P(Z ≥ (1 + ε) k) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`. The bound holds for every real `k`,
trivially for `k < 0`. -/
theorem chiSquared_tail_upper_jl {k ε : ℝ} (hε : 0 ≤ ε) :
    (chiSquaredMeasure k).real {z | (1 + ε) * k ≤ z} ≤
      exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  rcases lt_or_ge k 0 with hk | hk
  · simp only [chiSquaredMeasure_of_neg hk, measureReal_zero]
    positivity
  simpa only [mul_one, id_eq] using measureReal_one_add_mul_ge_le_exp_of_mgf_le hk one_pos
    (fun _ _ ↦ mem_integrableExpSet_id_chiSquaredMeasure hk)
    (fun _ _ ↦ mgf_id_chiSquaredMeasure_le hk) hε

/-- The lower chi-squared tail with the Johnson–Lindenstrauss exponent: for `Z` of law `χ²ₖ` and
`ε ≥ 0`, `P(Z < (1 - ε) k) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`. The bound holds for every real `k`,
trivially for `k < 0`; for `ε ≥ 1` the event is null, since `Z ≥ 0` almost surely. -/
theorem chiSquared_tail_lower_jl {k ε : ℝ} (hε : 0 ≤ ε) :
    (chiSquaredMeasure k).real {z | z < (1 - ε) * k} ≤
      exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  rcases lt_or_ge k 0 with hk | hk
  · simp only [chiSquaredMeasure_of_neg hk, measureReal_zero]
    positivity
  simpa only [mul_one, id_eq] using measureReal_lt_one_sub_mul_le_exp_of_mgf_le hk one_pos
    (fun _ ht ↦ mem_integrableExpSet_id_chiSquaredMeasure hk (by linarith))
    (fun _ ht ↦ mgf_id_chiSquaredMeasure_le hk (by linarith)) (ae_nonneg_chiSquaredMeasure k) hε

end TauCeti.Probability
