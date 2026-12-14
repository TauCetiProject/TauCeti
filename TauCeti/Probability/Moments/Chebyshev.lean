/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Markov

/-!
# Chebyshev's inequality and bounds from even moments

For any measure `μ` and any real function `Y` whose square is integrable, the set where `Y` is at
least `c > 0` has measure at most `(∫ Y²) / c²`. This is the case `k = 2` of Markov's inequality
for a natural power, `TauCeti.meas_ge_le_integral_pow_div_pow`.
Taking `Y = ‖Z‖` bounds the set where the norm of a function `Z` is at least `c`. Unlike
`ProbabilityTheory.meas_ge_le_variance_div_sq`, `Y` is not centered at its mean, so the bound
applies directly to a deviation such as the error of an estimator.

The conditional form bounds the conditional probability of the tail of a square-integrable `Y`
given any σ-algebra `m`, `P(|Y| > ε | m) ≤ ε⁻² E[Y² 1{|Y| > ε} | m]`, and summing it over a finite
family of σ-algebras bounds a sum of conditional tail probabilities by the corresponding sum of
conditional truncated second moments, as in conditional Lindeberg conditions.

## Main statements

* `TauCeti.meas_ge_le_integral_sq_div_sq`: Chebyshev's inequality for the second moment,
  `μ {c ≤ Y} ≤ (∫ Y²) / c²`, for any measure and without centering.
* `TauCeti.meas_gt_le_div_sq_of_integral_sq_le`: the uncentered Chebyshev inequality
  `μ {η < Y} ≤ v / η²` for a real `Y` with `∫ Y² ≤ v`.
* `TauCeti.condExp_indicator_lt_abs_le`: the conditional Chebyshev inequality on the tail,
  `P(|Y| > ε | m) ≤ ε⁻² E[Y² 1{|Y| > ε} | m]` almost everywhere.
* `TauCeti.sum_condExp_indicator_lt_abs_le`: its sum over a finite family of σ-algebras,
  `∑ⱼ P(|Y j| > ε | m j) ≤ ε⁻² ∑ⱼ E[(Y j)² 1{|Y j| > ε} | m j]` almost everywhere.
* `TauCeti.integral_pow_le_of_ae_abs_le` and `TauCeti.measure_lt_abs_eq_zero_of_integral_pow_le`:
  an almost everywhere bound gives bounds on even moments, and conversely.

## References

* K. Schmüdgen, *The Moment Problem* (2017), Proposition 12.15, p. 291.
* R. Vershynin, *High-Dimensional Probability* (2018), §1.2: Chebyshev's inequality.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Chebyshev's inequality for the second moment.** For any measure, if `Y²` is integrable and
`0 < c`, the set where `Y` is at least `c` has measure at most `(∫ Y²) / c²`. Taking `Y = ‖Z‖`
gives the bound for the set where `‖Z‖` is at least `c`. Unlike
`ProbabilityTheory.meas_ge_le_variance_div_sq`, `Y` is not centered at its mean. -/
theorem meas_ge_le_integral_sq_div_sq {Y : Ω → ℝ} (hY : Integrable (fun ω ↦ Y ω ^ 2) μ)
    {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal ((∫ ω, Y ω ^ 2 ∂μ) / c ^ 2) :=
  meas_ge_le_integral_pow_div_pow 2 hY (.of_forall fun _ ↦ sq_nonneg _) hc

/-- **The uncentered Chebyshev inequality.** If `Y²` is integrable with `∫ Y² ≤ v` and `0 < η`,
then the set where `Y` exceeds `η` has measure at most `v / η²`. -/
theorem meas_gt_le_div_sq_of_integral_sq_le {Y : Ω → ℝ} (hY : Integrable (fun ω ↦ Y ω ^ 2) μ)
    {v η : ℝ} (hv : ∫ ω, Y ω ^ 2 ∂μ ≤ v) (hη : 0 < η) :
    μ {ω | η < Y ω} ≤ ENNReal.ofReal (v / η ^ 2) :=
  calc μ {ω | η < Y ω}
      ≤ μ {ω | η ≤ Y ω} := measure_mono fun ω (hω : η < Y ω) ↦ hω.le
    _ ≤ ENNReal.ofReal ((∫ ω, Y ω ^ 2 ∂μ) / η ^ 2) := meas_ge_le_integral_sq_div_sq hY hη
    _ ≤ ENNReal.ofReal (v / η ^ 2) := by gcongr

/-! ### The conditional form -/

/-- **Conditional Chebyshev inequality on the tail.** For a square-integrable `Y`, a σ-algebra `m`
and `ε > 0`, `P(|Y| > ε | m) ≤ ε⁻² E[Y² 1{|Y| > ε} | m]` almost everywhere. -/
theorem condExp_indicator_lt_abs_le {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ[{ω | ε < |Y ω|}.indicator 1 | m] ≤ᵐ[μ]
      (ε ^ 2)⁻¹ • μ[{ω | ε < |Y ω|}.indicator (fun ω ↦ Y ω ^ 2) | m] := by
  have hs : NullMeasurableSet {ω | ε < |Y ω|} μ :=
    aestronglyMeasurable_const.nullMeasurableSet_lt
      (continuous_abs.comp_aestronglyMeasurable hY.aestronglyMeasurable)
  have hpt : {ω | ε < |Y ω|}.indicator (1 : Ω → ℝ) ≤
      (ε ^ 2)⁻¹ • {ω | ε < |Y ω|}.indicator (fun ω ↦ Y ω ^ 2) := fun ω ↦ by
    by_cases hω : ω ∈ {ω | ε < |Y ω|}
    · simp only [Pi.smul_apply, Set.indicator_of_mem hω, Pi.one_apply, smul_eq_mul]
      rw [le_inv_mul_iff₀ (by positivity), mul_one, ← sq_abs (Y ω)]
      exact pow_le_pow_left₀ hε.le (le_of_lt hω) 2
    · simp [Set.indicator_of_notMem hω]
  -- The bound also shows that the indicator is integrable, without finiteness of `μ`.
  have hint : Integrable ((ε ^ 2)⁻¹ • {ω | ε < |Y ω|}.indicator (fun ω ↦ Y ω ^ 2)) μ :=
    (hY.integrable_sq.indicator₀ hs).smul _
  have hint₁ : Integrable ({ω | ε < |Y ω|}.indicator (1 : Ω → ℝ)) μ :=
    hint.mono' (aestronglyMeasurable_const.indicator₀ hs) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Set.indicator_nonneg (f := (1 : Ω → ℝ)) (fun _ _ ↦ zero_le_one) ω)]
      exact hpt ω)
  filter_upwards [condExp_mono (m := m) hint₁ hint (.of_forall hpt),
    condExp_smul (m := m) (ε ^ 2)⁻¹ ({ω | ε < |Y ω|}.indicator (fun ω ↦ Y ω ^ 2))]
    with ω h₁ h₂
  rwa [h₂] at h₁

/-- **Summed conditional Chebyshev inequality on the tails.** For square-integrable `Y j`,
σ-algebras `m j`, `j ∈ s`, and `ε > 0`,
`∑_{j ∈ s} P(|Y j| > ε | m j) ≤ ε⁻² ∑_{j ∈ s} E[(Y j)² 1{|Y j| > ε} | m j]` almost everywhere. -/
theorem sum_condExp_indicator_lt_abs_le {ι : Type*} {m : ι → MeasurableSpace Ω} {s : Finset ι}
    {Y : ι → Ω → ℝ} (hY : ∀ j ∈ s, MemLp (Y j) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∑ j ∈ s, μ[{ω | ε < |Y j ω|}.indicator 1 | m j] ≤ᵐ[μ]
      (ε ^ 2)⁻¹ • ∑ j ∈ s, μ[{ω | ε < |Y j ω|}.indicator (fun ω ↦ Y j ω ^ 2) | m j] := by
  filter_upwards [(Filter.eventually_all_finset s).2 fun j hj ↦
    condExp_indicator_lt_abs_le (m := m j) (hY j hj) hε] with ω hω
  rw [Finset.smul_sum, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_le_sum hω

open Set Filter Topology

/-- An almost everywhere bound on the absolute value bounds every even moment. -/
theorem integral_pow_le_of_ae_abs_le [IsFiniteMeasure μ] {f : Ω → ℝ} {c : ℝ}
    (h : ∀ᵐ x ∂μ, |f x| ≤ c) (n : ℕ) :
    ∫ x, f x ^ (2 * n) ∂μ ≤ μ.real univ * c ^ (2 * n) := by
  calc ∫ x, f x ^ (2 * n) ∂μ ≤ ∫ _, c ^ (2 * n) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
          (even_two_mul n).pow_nonneg (f x)) (integrable_const _) ?_
        filter_upwards [h] with x hx
        rw [← (even_two_mul n).pow_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hx _
    _ = μ.real univ * c ^ (2 * n) := by simp

/-- **Markov's inequality for even moments.** If `∫ f^{2n} dμ ≤ M c^{2n}` for all `n`, with
`f^{2n}` integrable, then `|f| ≤ c` almost everywhere. -/
theorem measure_lt_abs_eq_zero_of_integral_pow_le {f : Ω → ℝ} {c M : ℝ}
    (hc : 0 ≤ c) (hf : ∀ n : ℕ, Integrable (fun x ↦ f x ^ (2 * n)) μ)
    (hM : ∀ n : ℕ, ∫ x, f x ^ (2 * n) ∂μ ≤ M * c ^ (2 * n)) :
    μ {x | c < |f x|} = 0 := by
  -- the sets `{γ ≤ |f|}` with `γ > c` are null
  have hγ (γ : ℝ) (hcγ : c < γ) : μ {x | γ ≤ |f x|} = 0 := by
    have hγ0 : 0 < γ := hc.trans_lt hcγ
    have hle (n : ℕ) : μ {x | γ ≤ |f x|} ≤ ENNReal.ofReal (M * (c / γ) ^ (2 * n)) := by
      have h := meas_ge_le_integral_pow_div_pow (μ := μ) (Y := fun x ↦ |f x|) (2 * n)
        (by simpa only [(even_two_mul n).pow_abs] using hf n)
        (Eventually.of_forall fun x ↦ (even_two_mul n).pow_nonneg _) hγ0
      simp only [(even_two_mul n).pow_abs] at h
      rw [div_pow, mul_div_assoc']
      exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hM n) (by positivity)))
    have hlim : Tendsto (fun n : ℕ ↦ M * (c / γ) ^ (2 * n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ ((c / γ) ^ 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (pow_lt_one₀ (by positivity) ((div_lt_one hγ0).2 hcγ) two_ne_zero)
      simpa [← pow_mul] using this.const_mul M
    simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal hlim) hle
  -- `{c < |f|}` is the union of `{c + 1/(k+1) ≤ |f|}`
  have : {x | c < |f x|} = ⋃ k : ℕ, {x | c + 1 / (k + 1) ≤ |f x|} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (lt_add_of_pos_right c (by positivity)) hk⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact ⟨k, by linarith⟩
  rw [this, measure_iUnion_null_iff]
  exact fun k ↦ hγ _ (lt_add_of_pos_right c (by positivity))

end TauCeti
