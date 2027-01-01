/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.LevyProcesses.SmallTime
public import TauCeti.Analysis.SpecialFunctions.Ramp
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Probability.BrownianMotion.SmallTime
import TauCeti.Probability.Distributions.Poisson.SmallRate

/-!
# Examples: the small-time behaviour of a Lévy process

The small-time limit `TauCeti.IsLevyProcessInLaw.tendsto_integral_div`, which says that
`t⁻¹ E f(X t) → ∫ f dν` as `t ↓ 0` for bounded continuous `f` vanishing near `0`, and its variant
for tail probabilities `TauCeti.IsLevyProcessInLaw.tendsto_measureReal_preimage_div`, are checked on
two processes. In each case the limit is also computed directly from the law of `X t`, without the
Lévy–Khintchine theory.

* **Poisson process of rate `r`**, with Lévy measure `r δ₁`, through `tendsto_integral_div`. The
  theorem gives the limit `∫ f d(r δ₁) = r f(1)`. Directly,
  `E f(X t) = ∑ e^{-t r} (t r)^k / k! f(k)`
  (`TauCeti.IsLevyProcessInLaw.integral_eval_eq_tsum_of_poisson`). The term `k = 1` is
  `e^{-t r} t r f(1)`, and the terms `k ≥ 2` together are at most `‖f‖ (t r)² / 2`, so dividing
  by `t` and letting `t ↓ 0` gives `r f(1)` again
  (`TauCeti.Probability.tendsto_inv_smul_tsum_poisson`). For `f(k) = k / (1 + k)`, the limit
  is `r / 2`.
* **The hypothesis that `f` vanishes near `0` cannot be dropped.** For `f ≡ 1`,
  `t⁻¹ E f(X t) = t⁻¹ → ∞`. For the Poisson process, `∫ 1 d(r δ₁) = r` would be a finite value,
  yet the limit is infinite.
* **Brownian motion**, with Lévy measure `0`, through `tendsto_measureReal_preimage_div`, since
  the indicator of `{|x| > 1}` is not continuous. The theorem gives `t⁻¹ P(|B t| > 1) → 0`.
  Directly, the Gaussian tail bound gives `P(|B t| ≥ 1) ≤ 8 t²`
  (`ProbabilityTheory.IsPreBrownianReal.tendsto_measureReal_le_abs_div`).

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

/-- A bounded continuous function that vanishes on `(-∞, 1/2]` and takes the value `k / (1 + k)`
at each natural number `k`: the ramp `TauCeti.ramp (1/2) (1/2)`, rising from `0` at `1/2` to `1`
at `1`, times `|x| / (1 + |x|)`. -/
noncomputable def ratioRamp : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x ↦ ramp (1 / 2) (1 / 2) x * (|x| / (1 + |x|)))
    (by
      refine (continuous_ramp _ _).mul (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_)
      positivity) 1
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ramp_nonneg _ _ _),
        abs_of_nonneg (by positivity)]
      simpa using mul_le_mul (ramp_le_one _ _ x) (div_one_add_le_one (abs_nonneg x))
        (by positivity) zero_le_one

/-- The formula defining `TauCeti.Examples.SmallTime.ratioRamp`. -/
theorem ratioRamp_apply (x : ℝ) : ratioRamp x = ramp (1 / 2) (1 / 2) x * (|x| / (1 + |x|)) := by
  simp [ratioRamp]

/-- `TauCeti.Examples.SmallTime.ratioRamp` vanishes on `(-∞, 1/2]`. -/
theorem ratioRamp_eq_zero {x : ℝ} (hx : x ≤ 1 / 2) : ratioRamp x = 0 := by
  rw [ratioRamp_apply, ramp_eq_zero (by norm_num) hx, zero_mul]

/-- At a natural number `k`, `TauCeti.Examples.SmallTime.ratioRamp` takes the value
`k / (1 + k)`. -/
@[simp]
theorem ratioRamp_natCast (k : ℕ) : ratioRamp k = k / (1 + k) := by
  rcases k with _ | k
  · simp [ratioRamp_apply]
  · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    rw [ratioRamp_apply, ramp_eq_one (s := 1 / 2) (δ := 1 / 2) (x := ((k + 1 : ℕ) : ℝ))
      (by norm_num) (by linarith), abs_of_nonneg (by linarith), one_mul]

/-- **The Poisson Check** for `f(k) = k / (1 + k)`. For a Lévy process in law with `X 1` Poisson of
mean `r`, and the function `ratioRamp`, which vanishes near `0` and has `f(k) = k / (1 + k)` at the
natural numbers:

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
  have hvan : ∃ ε > 0, ∀ x, |x| < ε → ratioRamp x = 0 :=
    ⟨1 / 2, by norm_num, fun x hx ↦ ratioRamp_eq_zero (le_abs_self x |>.trans hx.le)⟩
  refine ⟨fun t ↦ ?_, ?_, ?_, ?_⟩
  · simp_rw [hX.integral_eval_eq_tsum_of_poisson h1 ratioRamp t, ratioRamp_natCast, smul_eq_mul]
  · simpa [hf1, div_eq_mul_inv] using tendsto_integral_div_of_poisson hX h1 ratioRamp hvan
  · have hg (k : ℕ) : ‖(k : ℝ) / (1 + k)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_one_add_le_one (Nat.cast_nonneg k)
    simpa [one_add_one_eq_two, div_eq_mul_inv, mul_comm] using
      Probability.tendsto_inv_smul_tsum_poisson hg (by simp) r
  · simp [integral_smul_nnreal_measure, NNReal.smul_def, hf1, div_eq_mul_inv]

/-! ### The hypothesis that `f` vanishes near `0` -/

/-- **Negative control.** For `f ≡ 1`, which does not vanish near `0`, `t⁻¹ E f(X t) = t⁻¹` tends
to `∞` for every process under a probability measure, so it has no finite limit, whatever the Lévy
measure. -/
theorem tendsto_integral_one_div_atTop [IsProbabilityMeasure P] :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, (1 : ℝ →ᵇ ℝ) (X t ω) ∂P) / t) (𝓝[>] 0) atTop := by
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
  have := hX.isProbabilityMeasure
  refine ⟨hasLevyTriplet_poisson_iff.2 h1, fun ⟨ε, hε, h⟩ ↦ by simpa using h 0 (by simpa),
    by simp, not_tendsto_nhds_of_tendsto_atTop tendsto_integral_one_div_atTop _⟩

/-! ### Brownian motion -/

/-- **The Brownian Check, from the theorem.** The Lévy measure of Brownian motion is `0`, so
`TauCeti.IsLevyProcessInLaw.tendsto_measureReal_preimage_div` gives `t⁻¹ P(|B t| > 1) → 0` as
`t ↓ 0`. The theorem is applied to a modification of `B` with measurable coordinates, which is a
Lévy process in law and has the same event probabilities. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | 1 < |B t ω|} / t) (𝓝[>] 0) (𝓝 0) := by
  set C : ℝ≥0 → Ω → ℝ := fun t ↦ (hB.aemeasurable t).mk (B t)
  have hBC (t : ℝ≥0) : B t =ᵐ[P] C t := (hB.aemeasurable t).ae_eq_mk
  have hC : IsPreBrownianReal C P := hB.congr hBC
  have hT : HasLevyTriplet (P.map (C 1)) (.gaussian 0 1) :=
    hasLevyTriplet_gaussian_iff.2 (hC.hasLaw_eval 1).map_eq
  have h := (IsLevyProcessInLaw.of_isPreBrownianReal hC fun t ↦
    (hB.aemeasurable t).measurable_mk).tendsto_measureReal_preimage_div hT
    (s := {x | 1 < |x|}) one_pos (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt) (by simp)
  simp only [LevyTriplet.gaussian_levyMeasure, measureReal_zero, Pi.zero_apply] at h
  refine h.congr fun t ↦ ?_
  congr 1
  exact measureReal_congr <| (hBC t).mono fun ω hω ↦ by simp [hω]

/-- **The Brownian Check, computed directly.** The Gaussian tail bound gives
`P(|B t| ≥ 1) ≤ 8 t²`, so `t⁻¹ P(|B t| > 1) → 0`, the limit the theorem predicts, without the
Lévy–Khintchine theory and without asking for measurable coordinates. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | 1 < |B t ω|} / t) (𝓝[>] 0) (𝓝 0) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact squeeze_zero (fun t ↦ by positivity)
    (fun t ↦ div_le_div_of_nonneg_right (measureReal_mono (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt))
      t.coe_nonneg) (hB.tendsto_measureReal_le_abs_div one_pos)

end TauCeti.Examples.SmallTime
