/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Markov
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Chebyshev's inequality for the second moment

For any measure `μ` and any real function `Y` whose square is integrable, the set where `Y` is at
least `c > 0` has measure at most `(∫ Y²) / c²`. This is the case `k = 2` of Markov's inequality
for a natural power, `TauCeti.meas_ge_le_integral_pow_div_pow`.
Taking `Y = ‖Z‖` bounds the set where the norm of a function `Z` is at least `c`. Unlike
`ProbabilityTheory.meas_ge_le_variance_div_sq`, `Y` is not centered at its mean, so the bound
applies directly to a deviation such as the error of an estimator.

Combining Chebyshev's inequality with the first Borel–Cantelli lemma shows that if the normalized
second moments `(∫ ‖Z k‖²) / b k ^ 2` are summable, then `(b k)⁻¹ • Z k` converges to `0` almost
everywhere.

The conditional form bounds the conditional probability of the tail of a square-integrable `Y`
given any σ-algebra `m`, `P(|Y| > ε | m) ≤ ε⁻² E[Y² 1{|Y| > ε} | m]`, and summing it over a finite
family of σ-algebras bounds a sum of conditional tail probabilities by the corresponding sum of
conditional truncated second moments, as in conditional Lindeberg conditions.

## Main statements

* `TauCeti.meas_ge_le_integral_sq_div_sq`: Chebyshev's inequality for the second moment,
  `μ {c ≤ Y} ≤ (∫ Y²) / c²`, for any measure and without centering.
* `TauCeti.meas_gt_le_div_sq_of_integral_sq_le`: the uncentered Chebyshev inequality
  `μ {η < Y} ≤ v / η²` for a real `Y` with `∫ Y² ≤ v`.
* `TauCeti.ae_tendsto_inv_smul_zero_of_summable_integral_norm_sq`: summability of
  `(∫ ‖Z k‖²) / b k ^ 2` implies `(b k)⁻¹ • Z k → 0` almost everywhere.
* `TauCeti.ae_tendsto_div_zero_of_summable_integral_sq`: the real-valued specialization
  `Z k / b k → 0` almost everywhere.
* `TauCeti.condExp_indicator_lt_abs_le`: the conditional Chebyshev inequality on the tail,
  `P(|Y| > ε | m) ≤ ε⁻² E[Y² 1{|Y| > ε} | m]` almost everywhere.
* `TauCeti.sum_condExp_indicator_lt_abs_le`: its sum over a finite family of σ-algebras,
  `∑ⱼ P(|Y j| > ε | m j) ≤ ε⁻² ∑ⱼ E[(Y j)² 1{|Y j| > ε} | m j]` almost everywhere.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), §1.2: Chebyshev's inequality.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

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

/-- **Chebyshev–Borel–Cantelli almost-sure convergence.** If the normalized second moments
`(∫ ‖Z k‖²) / b k ^ 2` are summable, then `(b k)⁻¹ • Z k → 0` almost everywhere, for any measure
and any real sequence `b` (including terms where `b k = 0`). Integrability of `‖Z k‖²` is required
only eventually. -/
theorem ae_tendsto_inv_smul_zero_of_summable_integral_norm_sq {E : Type*}
    [SeminormedAddGroup E] [SMulZeroClass ℝ E] [IsBoundedSMul ℝ E]
    {Z : ℕ → Ω → E} {b : ℕ → ℝ}
    (hint : ∀ᶠ k in atTop, Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) μ)
    (hsum : Summable fun k ↦ (∫ ω, ‖Z k ω‖ ^ 2 ∂μ) / b k ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ (b k)⁻¹ • Z k ω) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hint
  have h_ae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ (b (k + N))⁻¹ • Z (k + N) ω) atTop (𝓝 0) := by
    refine TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top (g := 0) fun ε hε ↦ ?_
    have hbound (k : ℕ) : μ {ω | ε ≤ dist ((b (k + N))⁻¹ • Z (k + N) ω) 0} ≤
        ENNReal.ofReal (ε⁻¹ ^ 2 * ((∫ ω, ‖Z (k + N) ω‖ ^ 2 ∂μ) / b (k + N) ^ 2)) := by
      have hsub : {ω | ε ≤ dist ((b (k + N))⁻¹ • Z (k + N) ω) 0} ⊆
          {ω | ε ≤ |(b (k + N))⁻¹| * ‖Z (k + N) ω‖} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, dist_zero_right] at hω
        exact hω.trans
          ((norm_smul_le (b (k + N))⁻¹ (Z (k + N) ω)).trans_eq (by rw [Real.norm_eq_abs]))
      have hint_maj : Integrable (fun ω ↦ (|(b (k + N))⁻¹| * ‖Z (k + N) ω‖) ^ 2) μ := by
        simpa only [mul_pow, sq_abs] using
          (hN (k + N) (Nat.le_add_left N k)).const_mul ((b (k + N))⁻¹ ^ 2)
      refine (measure_mono hsub).trans ((meas_ge_le_integral_sq_div_sq hint_maj hε).trans_eq ?_)
      simp only [mul_pow, sq_abs, integral_const_mul, inv_pow, div_eq_mul_inv]
      congr 1
      ring
    have hsum_shift : Summable fun k ↦ (∫ ω, ‖Z (k + N) ω‖ ^ 2 ∂μ) / b (k + N) ^ 2 :=
      (summable_nat_add_iff N).2 hsum
    exact ne_top_of_le_ne_top (hsum_shift.mul_left (ε⁻¹ ^ 2)).tsum_ofReal_ne_top
      (tsum_le_tsum hbound)
  filter_upwards [h_ae] with ω hω
  exact (Filter.tendsto_add_atTop_iff_nat N).1 hω

/-- **Chebyshev–Borel–Cantelli almost-sure convergence for real sequences.** If
`(∫ (Z k)²) / b k ^ 2` is summable, then `Z k / b k → 0` almost everywhere. -/
theorem ae_tendsto_div_zero_of_summable_integral_sq {Z : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hint : ∀ᶠ k in atTop, Integrable (fun ω ↦ Z k ω ^ 2) μ)
    (hsum : Summable fun k ↦ (∫ ω, Z k ω ^ 2 ∂μ) / b k ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω / b k) atTop (𝓝 0) := by
  have hint' : ∀ᶠ k in atTop, Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hint
  have hsum' : Summable fun k ↦ (∫ ω, ‖Z k ω‖ ^ 2 ∂μ) / b k ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hsum
  filter_upwards [ae_tendsto_inv_smul_zero_of_summable_integral_norm_sq hint' hsum'] with ω hω
  simpa only [smul_eq_mul, inv_mul_eq_div] using hω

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

end TauCeti
