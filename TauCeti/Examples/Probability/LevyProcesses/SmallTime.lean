/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.LevyProcesses.SmallTime
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Poisson.SmallRate

/-!
# Examples: the small-time behaviour of a Lévy process

The small-time limit `TauCeti.IsLevyProcessInLaw.tendsto_integral_div`, which says that
`t⁻¹ E f(X t) → ∫ f dν` as `t ↓ 0` for bounded continuous `f` vanishing near `0`, is checked on two
processes. In each case the limit is also computed directly from the law of `X t`, without the
theorem.

* **Poisson process of rate `r`**, with Lévy measure `r δ₁`. The theorem gives the limit
  `∫ f d(r δ₁) = r f(1)`. Directly, `E f(X t) = ∑ e^{-t r} (t r)^k / k! f(k)`. The term `k = 1`
  is `e^{-t r} t r f(1)`, and the terms `k ≥ 2` together are at most `‖f‖ (t r)² / 2`, so dividing
  by `t` and letting `t ↓ 0` gives `r f(1)` again. For `f(k) = k / (1 + k)`, the limit is `r / 2`.
* **The hypothesis that `f` vanishes near `0` cannot be dropped.** For `f ≡ 1`,
  `t⁻¹ E f(X t) = t⁻¹ → ∞` for every Lévy process in law. For the Poisson process,
  `∫ 1 d(r δ₁) = r` would be a finite value, yet the limit is infinite.
* **Brownian motion**, with Lévy measure `0`. The theorem gives `t⁻¹ P(|B t| > 1) → 0`. Directly,
  the Gaussian tail bound `P(|B t| ≥ 1) ≤ exp (-1 / (2 t))` and `exp x ≥ x² / 2` give
  `t⁻¹ P(|B t| > 1) ≤ 8 t`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Corollary 8.9.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal Nat BoundedContinuousFunction

namespace TauCeti.Examples.SmallTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-! ### The Poisson process -/

/-- **The small-time limit for a Poisson process, from the theorem.** If `X 1` has the Poisson
law of mean `r`, the Lévy measure is `r δ₁`, so for every bounded continuous `f` vanishing near
`0`, `t⁻¹ E f(X t) → r f(1)`. -/
theorem tendsto_integral_div_of_poisson (hX : IsLevyProcessInLaw X P) {r : ℝ≥0}
    (h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (f : ℝ →ᵇ ℝ)
    (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (X t ω) ∂P) / t) (𝓝[>] 0) (𝓝 (r * f 1)) := by
  simpa [integral_smul_nnreal_measure, NNReal.smul_def] using
    hX.tendsto_integral_div (hasLevyTriplet_poisson_iff.2 h1) f hf

/-- If `X 1` has the Poisson law of mean `r`, then `E f(X t)` is the Poisson average
`∑ e^{-t r} (t r)^k / k! f(k)`, for every measurable `f`. -/
theorem integral_eval_eq_tsum_of_poisson (hX : IsLevyProcessInLaw X P) {r : ℝ≥0}
    (h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) {f : ℝ → ℝ}
    (hf : Measurable f) (t : ℝ≥0) :
    ∫ ω, f (X t ω) ∂P =
      ∑' k : ℕ, Real.exp (-(t * r)) * (t * r) ^ k / k ! * f k := by
  rw [← integral_map (hX.aemeasurable t) hf.aestronglyMeasurable,
    hX.map_eval_eq_map_cast_poissonMeasure h1 t,
    integral_map measurable_from_nat.aemeasurable hf.aestronglyMeasurable, integral_poissonMeasure]
  simp

/-- For a bounded `g : ℕ → ℝ` with `g 0 = 0`, the Poisson average of `g` with mean `s` is
`e^{-s} s g(1)` up to at most `M s² / 2`, where `M` bounds `|g|`: the terms `k ≥ 2` carry the
mass `P(N ≥ 2) ≤ s² / 2` of the Poisson law. -/
theorem abs_tsum_poisson_sub_le {g : ℕ → ℝ} {M : ℝ} (hg : ∀ k, |g k| ≤ M) (hg0 : g 0 = 0)
    (s : ℝ≥0) :
    |∑' k : ℕ, Real.exp (-s) * s ^ k / k ! * g k - Real.exp (-s) * s * g 1| ≤
      M * (s : ℝ) ^ 2 / 2 := by
  have hint (u : Set ℕ) : Integrable (u.indicator g) (poissonMeasure s) :=
    .of_bound (C := M) .of_discrete (ae_of_all _ fun k ↦ by
      by_cases hk : k ∈ u <;> simp [hk, hg k, (abs_nonneg _).trans (hg 0)])
  -- Off `0`, where `g` vanishes, `g` is its part at `1` plus its part on `[2, ∞)`.
  have hsplit : ∫ k, g k ∂poissonMeasure s =
      ∫ k, ({1} : Set ℕ).indicator g k ∂poissonMeasure s +
        ∫ k, (Ici 2).indicator g k ∂poissonMeasure s := by
    rw [← integral_add (hint _) (hint _)]
    congr 1
    ext k
    rcases k with _ | _ | k <;> simp [hg0, indicator]
  have hsum : ∑' k : ℕ, Real.exp (-s) * s ^ k / k ! * g k = ∫ k, g k ∂poissonMeasure s := by
    simp [integral_poissonMeasure]
  have hone : ∫ k, ({1} : Set ℕ).indicator g k ∂poissonMeasure s = Real.exp (-s) * s * g 1 := by
    rw [integral_indicator (measurableSet_singleton 1), integral_singleton,
      poissonMeasure_real_singleton]
    simp
  rw [hsum, hsplit, hone, add_sub_cancel_left,
    integral_indicator measurableSet_Ici]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun k _ ↦
    (Real.norm_eq_abs _).trans_le (hg k)).trans ?_
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg 0)
  calc M * (poissonMeasure s).real (Ici 2) ≤ M * ((s : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Probability.poissonMeasure_real_Ici_two_le s) hM
    _ = M * (s : ℝ) ^ 2 / 2 := by ring

/-- **The small-time limit for a Poisson process, computed directly.** For a bounded `g : ℕ → ℝ`
with `g 0 = 0`, `t⁻¹ ∑ e^{-t r} (t r)^k / k! g(k) → r g(1)` as `t ↓ 0`. This is the value
`∫ g d(r δ₁)` that the theorem predicts, found without the Lévy–Khintchine theory. -/
theorem tendsto_tsum_poisson_div {g : ℕ → ℝ} {M : ℝ} (hg : ∀ k, |g k| ≤ M) (hg0 : g 0 = 0)
    (r : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ (∑' k : ℕ, Real.exp (-(t * r)) * (t * r) ^ k / k ! * g k) / t)
      (𝓝[>] 0) (𝓝 (r * g 1)) := by
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  -- The term `k = 1`, divided by `t`, is `e^{-t r} r g(1)`.
  have hmain : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t * r)) * r * g 1) (𝓝[>] 0)
      (𝓝 (r * g 1)) := by
    have h0 : Tendsto (fun t : ℝ≥0 ↦ -((t : ℝ) * r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcoe.mul_const (r : ℝ)).neg
    have h := ((Real.continuous_exp.tendsto 0).comp h0).mul_const ((r : ℝ) * g 1)
    rw [Real.exp_zero, one_mul] at h
    exact h.congr fun t ↦ by simp [mul_assoc]
  -- The terms `k ≥ 2`, divided by `t`, are at most `M r² t / 2`.
  have hrest : Tendsto (fun t : ℝ≥0 ↦ ((∑' k : ℕ, Real.exp (-(t * r)) * (t * r) ^ k / k ! * g k) -
      Real.exp (-(t * r)) * (t * r) * g 1) / t) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ≥0 ↦ M * r ^ 2 * (t : ℝ) / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcoe.const_mul (M * r ^ 2)).div_const 2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht' : (0 : ℝ) < t := ht
    have h := abs_tsum_poisson_sub_le hg hg0 (t * r)
    push_cast at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht', div_le_iff₀ ht']
    exact h.trans_eq (by ring)
  have h := hmain.add hrest
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  field_simp
  ring

/-- A bounded continuous function that vanishes on `(-∞, 1/2]` and takes the value `k / (1 + k)`
at each natural number `k`: the ramp `min (max (2 x - 1) 0) 1` times `|x| / (1 + |x|)`. -/
noncomputable def ratioRamp : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x ↦ min (max (2 * x - 1) 0) 1 * (|x| / (1 + |x|)))
    (by
      refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_)
      positivity) 1
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |min (max (2 * x - 1) 0) 1| ≤ 1 := by
        rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
        exact min_le_right _ _
      have h2 : |(|x| / (1 + |x|))| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith
      simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one

/-- The formula defining `TauCeti.Examples.SmallTime.ratioRamp`. -/
theorem ratioRamp_apply (x : ℝ) :
    ratioRamp x = min (max (2 * x - 1) 0) 1 * (|x| / (1 + |x|)) := by
  simp [ratioRamp]

/-- At a natural number `k`, `TauCeti.Examples.SmallTime.ratioRamp` takes the value
`k / (1 + k)`. -/
theorem ratioRamp_natCast (k : ℕ) : ratioRamp k = k / (1 + k) := by
  rcases k with _ | k
  · simp [ratioRamp_apply]
  · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    rw [ratioRamp_apply, max_eq_left (by linarith), min_eq_right (by linarith),
      abs_of_nonneg (by linarith), one_mul]

/-- **The Poisson Check** (the README's `f(k) = k / (1 + k)`). For a Lévy process in law with
`X 1` Poisson of mean `r`, and the function `ratioRamp`, which vanishes near `0` and has
`f(k) = k / (1 + k)` at the natural numbers:

* `E f(X t)` is the series `∑ e^{-t r} (t r)^k / k! k / (1 + k)`;
* the theorem gives `t⁻¹ E f(X t) → r / 2`;
* the direct computation of the series gives the same limit `r / 2`;
* `r / 2` is `∫ f d(r δ₁)`, the integral against the Lévy measure. -/
example (hX : IsLevyProcessInLaw X P) {r : ℝ≥0}
    (h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :
    (∀ t : ℝ≥0, ∫ ω, ratioRamp (X t ω) ∂P =
      ∑' k : ℕ, Real.exp (-(t * r)) * (t * r) ^ k / k ! * (k / (1 + k))) ∧
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, ratioRamp (X t ω) ∂P) / t) (𝓝[>] 0) (𝓝 (r / 2)) ∧
    Tendsto (fun t : ℝ≥0 ↦ (∑' k : ℕ, Real.exp (-(t * r)) * (t * r) ^ k / k ! * (k / (1 + k))) /
      t) (𝓝[>] 0) (𝓝 (r / 2)) ∧
    ∫ x, ratioRamp x ∂(LevyTriplet.poisson r).levyMeasure = r / 2 := by
  have hf1 : ratioRamp 1 = 1 / 2 := by
    simpa [one_add_one_eq_two] using ratioRamp_natCast 1
  have hvan : ∃ ε > 0, ∀ x, |x| < ε → ratioRamp x = 0 := ⟨1 / 2, by norm_num, fun x hx ↦ by
    rw [ratioRamp_apply, max_eq_right (by linarith [(abs_lt.1 hx).2]), min_eq_left zero_le_one,
      zero_mul]⟩
  refine ⟨fun t ↦ ?_, ?_, ?_, ?_⟩
  · simp_rw [integral_eval_eq_tsum_of_poisson hX h1 ratioRamp.continuous.measurable t,
      ratioRamp_natCast]
  · simpa [hf1, div_eq_mul_inv] using tendsto_integral_div_of_poisson hX h1 ratioRamp hvan
  · have hg (k : ℕ) : |(k : ℝ) / (1 + k)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    simpa [one_add_one_eq_two, div_eq_mul_inv] using tendsto_tsum_poisson_div hg (by simp) r
  · simp [integral_smul_nnreal_measure, NNReal.smul_def, hf1, div_eq_mul_inv]

/-! ### The hypothesis that `f` vanishes near `0` -/

/-- **Negative control.** For `f ≡ 1`, which does not vanish near `0`, `t⁻¹ E f(X t) = t⁻¹` tends
to `∞` for every Lévy process in law, so it has no finite limit, whatever the Lévy measure. -/
theorem tendsto_integral_one_div_atTop (hX : IsLevyProcessInLaw X P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, (1 : ℝ →ᵇ ℝ) (X t ω) ∂P) / t) (𝓝[>] 0) atTop := by
  have := hX.isProbabilityMeasure
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_iff_comap, ← map_le_iff_le_comap, NNReal.map_coe_nhdsGT, NNReal.coe_zero]
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hcoe

/-- **Negative control, for the Poisson process.** For `f ≡ 1` the integral against the Lévy measure
`r δ₁` is `r`, yet `t⁻¹ E f(X t)` does not tend to `r`. -/
example (hX : IsLevyProcessInLaw X P) {r : ℝ≥0}
    (h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :
    HasLevyTriplet (P.map (X 1)) (.poisson r) ∧
      (¬ ∃ ε > 0, ∀ x, |x| < ε → (1 : ℝ →ᵇ ℝ) x = 0) ∧
      ∫ x, (1 : ℝ →ᵇ ℝ) x ∂(LevyTriplet.poisson r).levyMeasure = r ∧
      ¬ Tendsto (fun t : ℝ≥0 ↦ (∫ ω, (1 : ℝ →ᵇ ℝ) (X t ω) ∂P) / t) (𝓝[>] 0) (𝓝 (r : ℝ)) := by
  refine ⟨hasLevyTriplet_poisson_iff.2 h1, fun ⟨ε, hε, h⟩ ↦ by simpa using h 0 (by simpa),
    by simp, not_tendsto_nhds_of_tendsto_atTop (tendsto_integral_one_div_atTop hX) _⟩

/-! ### Brownian motion -/

/-- **The small-time limit for Brownian motion, from the theorem.** The Lévy measure of Brownian
motion is `0`, so `t⁻¹ P(|B t| > 1) → 0` as `t ↓ 0`. -/
theorem tendsto_measureReal_abs_gt_div_of_isPreBrownianReal {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | 1 < |B t ω|} / t) (𝓝[>] 0) (𝓝 0) := by
  have hT : HasLevyTriplet (P.map (B 1)) (.gaussian 0 1) :=
    hasLevyTriplet_gaussian_iff.2 (hB.hasLaw_eval 1).map_eq
  simpa using (IsLevyProcessInLaw.of_isPreBrownianReal hB hm).tendsto_measureReal_preimage_div hT
    (s := {x | 1 < |x|}) one_pos (fun x (hx : 1 < |x|) ↦ show 1 ≤ |x| from hx.le) (by simp)

/-- **The small-time bound for Brownian motion, computed directly.** For `t > 0`,
`t⁻¹ P(|B t| > 1) ≤ 8 t`: the Gaussian tail bound gives `P(|B t| ≥ 1) ≤ exp (-1 / (2 t))`, and
`exp x ≥ x² / 2` at `x = 1 / (2 t)` gives `exp (-1 / (2 t)) ≤ 8 t²`. This recovers the limit `0`
of `TauCeti.Examples.SmallTime.tendsto_measureReal_abs_gt_div_of_isPreBrownianReal` without the
Lévy–Khintchine theory. -/
theorem measureReal_abs_gt_div_le_of_isPreBrownianReal {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | 1 < |B t ω|} / t ≤ 8 * t := by
  have ht' : (0 : ℝ) < t := ht
  have hlaw := hB.hasLaw_eval t
  have htail : P.real {ω | 1 < |B t ω|} ≤ Real.exp (-1 / (2 * t)) := by
    calc P.real {ω | 1 < |B t ω|} = (gaussianReal 0 t).real {x | 1 < |x|} := by
          rw [← hlaw.map_eq, map_measureReal_apply_of_aemeasurable hlaw.aemeasurable
            (measurableSet_lt measurable_const continuous_abs.measurable)]
          rfl
      _ ≤ (gaussianReal 0 t).real {x | 1 ≤ |x - 0|} :=
          measureReal_mono fun x hx ↦ by
            simp only [mem_ofPred_eq, sub_zero] at hx ⊢
            exact hx.le
      _ ≤ Real.exp (-1 ^ 2 / (2 * t)) :=
          Probability.measureReal_gaussianReal_abs_sub_ge_le 0 t zero_le_one
      _ = Real.exp (-1 / (2 * t)) := by norm_num
  -- `exp (1 / (2 t)) ≥ (1 / (2 t))² / 2 = 1 / (8 t²)`.
  have hexp : Real.exp (-1 / (2 * t)) ≤ 8 * (t : ℝ) ^ 2 := by
    have hx : (0 : ℝ) ≤ 1 / (2 * t) := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hpos : 0 < Real.exp (1 / (2 * t)) := Real.exp_pos _
    rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ) = 8 * t ^ 2 * ((1 / (2 * t)) ^ 2 / 2) := by field_simp; ring
      _ ≤ 8 * t ^ 2 * Real.exp (1 / (2 * t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  rw [div_le_iff₀ ht']
  exact (htail.trans hexp).trans_eq (by ring)

/-- The direct bound `t⁻¹ P(|B t| > 1) ≤ 8 t` gives the limit `0` that the theorem predicts, without
the theorem and without asking for measurable coordinates. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | 1 < |B t ω|} / t) (𝓝[>] 0) (𝓝 0) := by
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ 8 * (t : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds).const_mul
      (8 : ℝ)
  refine squeeze_zero' (.of_forall fun t ↦ by positivity) ?_ hcoe
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact measureReal_abs_gt_div_le_of_isPreBrownianReal hB ht

end TauCeti.Examples.SmallTime
