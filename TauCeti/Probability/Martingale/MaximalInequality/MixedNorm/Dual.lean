/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob
import TauCeti.Probability.Martingale.MaximalInequality.Weighted

/-!
# The dual Doob inequality in mixed norms `Lᵖ(ℓ^q)`

Let `ℱ` be a filtration indexed by a linear order on a measure space whose measure is σ-finite on
every level, and write `E[· | ℱ i]` for Mathlib's nonnegative conditional expectation
`MeasureTheory.condLExp`. For `1 ≤ q ≤ p < ∞` and nonnegative functions `g k i`, indexed by
finitely many coordinates `k` and times `i`, this file proves the dual Doob inequality in mixed
norms

`‖(∑ₖ (∑ᵢ E[g k i | ℱ i]) ^ q) ^ (1 / q)‖ₚ ≤ p ‖(∑ₖ (∑ᵢ g k i) ^ q) ^ (1 / q)‖ₚ`.

The constant does not depend on the number of coordinates, the filtration or the measure. The
measure may be infinite and no integrability is assumed. At `q = 1` and for one coordinate this is
the dual Doob inequality `TauCeti.eLpNorm_sum_condLExp_le`. Doob's inequality in mixed norms for
`1 < p ≤ q` is derived from it by duality in
`TauCeti.Probability.Martingale.MaximalInequality.MixedNorm.BelowDiagonal`.

## Main results

* `TauCeti.lintegral_sum_sum_condLExp_rpow_rpow_le`: the integrated form
  `∫ (∑ₖ (∑ᵢ E[g k i | ℱ i]) ^ q) ^ r ≤ (q r) ^ (q r) ∫ (∑ₖ (∑ᵢ g k i) ^ q) ^ r` for `1 ≤ q, r`.
* `TauCeti.eLpNorm_sum_sum_condLExp_rpow_rpow_inv_le`: the dual Doob inequality in `Lᵖ(ℓ^q)`.

## Implementation notes

Put `Aₖ = ∑ᵢ E[g k i | ℱ i]`, `Φ = ∑ₖ Aₖ ^ q`, `Ψ = ∑ₖ (∑ᵢ g k i) ^ q` and `r = p / q`, so
`1 ≤ r`. Testing Garsia's inequality `TauCeti.setLIntegral_min_sum_condLExp_rpow_mul_le` against
the weight `Φ ^ (r - 1)` gives `∫ Φ ^ r ≤ q ∫ ∑ₖ (∑ᵢ g k i) Aₖ ^ (q - 1) ⨆ᵢ E[Φ ^ (r - 1) | ℱ i]`.
Hölder's inequality in the coordinates, Hölder's inequality at the exponents `r` and `r / (r - 1)`,
and Doob's inequality at the exponent `r / (r - 1)`, whose constant is `r`
(`TauCeti.lintegral_iSup_mem_condLExp_rpow_le`), bound the right side by
`q r ‖Ψ‖ᵣ ^ (1 / q) ‖Φ‖ᵣ ^ (r - 1 / q)`. At `r = 1` the weight is one and Doob's inequality is not
needed: the conditional expectations of the unit weight are at most one. To cancel the last factor,
each `Aₖ` is truncated at a finite height and the integral is restricted to a set of finite measure
in the first conditioning σ-algebra; both restrictions are removed by monotone convergence and
`MeasureTheory.lintegral_le_of_forall_fin_meas_trim_le`. Doob's inequality is applied to the
filtration sampled at the finitely many times involved, so the time set need not be countable.

The argument follows the scalar proof of `TauCeti.eLpNorm_sum_condLExp_le` in
`TauCeti.Probability.Martingale.MaximalInequality.DualDoob`, which tests against the unit weight
and needs no Doob step, with the same two truncations. The conjugate-exponent Doob estimate is the
one that `TauCeti.Probability.Martingale.MaximalInequality.MixedNorm.Basic` uses for Doob's
inequality in mixed norms when `q ≤ p`.

## References

* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), 107–115.
* A. M. Garsia, *Martingale Inequalities: Seminar Notes on Recent Progress*, W. A. Benjamin, 1973.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 3.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι κ : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m0} [SigmaFiniteFiltration μ ℱ]

/-- Doob's inequality at the exponent conjugate to `r`, tested on `S`: for `1 ≤ r`, the
conditional expectations at the times of `s` of `(1_S Φ) ^ (r - 1)` pair with `X` on `S` to at
most `r ‖X‖_{Lʳ(S)} ‖Φ‖_{Lʳ(S)} ^ (r - 1)`. -/
private theorem setLIntegral_mul_iSup_condLExp_indicator_rpow_le (s : Finset ι)
    {S : Set Ω} (hS : MeasurableSet S) {X Φ : Ω → ℝ≥0∞} (hX : AEMeasurable X μ)
    (hΦ : AEMeasurable Φ μ) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω in S, X ω * ⨆ i ∈ s, μ⁻[fun ω ↦ S.indicator Φ ω ^ (r - 1) | ℱ i] ω ∂μ ≤
      ENNReal.ofReal r * (∫⁻ ω in S, X ω ^ r ∂μ) ^ r⁻¹ *
        (∫⁻ ω in S, Φ ω ^ r ∂μ) ^ ((r - 1) / r) := by
  set M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ i ∈ s, μ⁻[fun ω ↦ S.indicator Φ ω ^ (r - 1) | ℱ i] ω
  rcases hr.eq_or_lt with rfl | hr1
  · -- At `r = 1` the weight is one, and its conditional expectations are at most one.
    simp only [ENNReal.ofReal_one, one_mul, inv_one, ENNReal.rpow_one, sub_self, zero_div,
      ENNReal.rpow_zero, mul_one]
    refine lintegral_mono fun ω ↦ mul_le_of_le_one_right zero_le (iSup₂_le fun i _ ↦ ?_)
    rw [show (fun _ : Ω ↦ (1 : ℝ≥0∞)) = 1 from rfl, condLExp_one (ℱ.le i) μ]
    exact le_rfl
  have hpq : r.HolderConjugate (r / (r - 1)) := (Real.holderConjugate_iff_eq_conjExponent hr1).2 rfl
  have hM : Measurable M :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  have hpow : ∫⁻ ω, S.indicator Φ ω ^ r ∂μ = ∫⁻ ω in S, Φ ω ^ r ∂μ := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ S <;> simp [hω, ENNReal.zero_rpow_of_pos hpq.pos]
  calc ∫⁻ ω in S, X ω * M ω ∂μ
      ≤ (∫⁻ ω in S, X ω ^ r ∂μ) ^ (1 / r) *
          (∫⁻ ω in S, M ω ^ (r / (r - 1)) ∂μ) ^ (1 / (r / (r - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hX.restrict hM.aemeasurable.restrict
    _ ≤ (∫⁻ ω in S, X ω ^ r ∂μ) ^ (1 / r) *
          (ENNReal.ofReal r * (∫⁻ ω in S, Φ ω ^ r ∂μ) ^ ((r - 1) / r)) := by
        gcongr
        rw [one_div_div, ← hpow]
        exact (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
          (div_nonneg hpq.sub_one_pos.le hpq.nonneg)).trans
          (lintegral_iSup_mem_condLExp_rpow_le (ℱ := ℱ) s hr1 (hΦ.indicator hS))
    _ = _ := by rw [one_div, mul_left_comm, mul_assoc]

/-- Garsia's inequality summed over finitely many coordinates: for a weight `w`, the truncated
sums `Bₖ = min (∑ᵢ E[g k i | ℱ i], M)` and `Ψ = ∑ₖ (∑ᵢ g k i) ^ q` satisfy
`∫_S (∑ₖ Bₖ ^ q) w ≤ q ∫_S Ψ ^ (1 / q) (∑ₖ Bₖ ^ q) ^ (1 - 1 / q) ⨆ᵢ E[w | ℱ i]`. -/
private theorem setLIntegral_sum_min_rpow_mul_le {t : Finset κ} {s : Finset ι}
    {g : κ → ι → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, ∀ i ∈ s, AEMeasurable (g k i) μ) {S : Set Ω}
    (hS : ∀ i ∈ s, MeasurableSet[ℱ i] S) (M : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) {w : Ω → ℝ≥0∞}
    (hw : AEMeasurable w μ) :
    ∫⁻ ω in S, (∑ k ∈ t, min (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) M ^ q) * w ω ∂μ ≤
      ENNReal.ofReal q * ∫⁻ ω in S, (∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q) ^ q⁻¹ *
        (∑ k ∈ t, min (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) M ^ q) ^ ((q - 1) / q) *
          ⨆ i ∈ s, μ⁻[w | ℱ i] ω ∂μ := by
  set B : κ → Ω → ℝ≥0∞ := fun k ω ↦ min (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) M
  have hB (k : κ) : Measurable (B k) :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' _ _ _).min measurable_const
  have hMw : Measurable fun ω ↦ ⨆ i ∈ s, μ⁻[w | ℱ i] ω :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  calc ∫⁻ ω in S, (∑ k ∈ t, B k ω ^ q) * w ω ∂μ
      = ∑ k ∈ t, ∫⁻ ω in S, B k ω ^ q * w ω ∂μ := by
        simp_rw [Finset.sum_mul]
        exact lintegral_finsetSum' _ fun k _ ↦
          (((hB k).pow_const q).aemeasurable.fun_mul hw).restrict
    _ ≤ ∑ k ∈ t, ENNReal.ofReal q *
          ∫⁻ ω in S, (∑ i ∈ s, g k i ω) * B k ω ^ (q - 1) * ⨆ i ∈ s, μ⁻[w | ℱ i] ω ∂μ :=
        Finset.sum_le_sum fun k hk ↦
          setLIntegral_min_sum_condLExp_rpow_mul_le (hg k hk) hS M hq hw
    _ = ENNReal.ofReal q * ∫⁻ ω in S, (∑ k ∈ t, (∑ i ∈ s, g k i ω) * B k ω ^ (q - 1)) *
          ⨆ i ∈ s, μ⁻[w | ℱ i] ω ∂μ := by
        rw [← Finset.mul_sum, ← lintegral_finsetSum' _ fun k hk ↦
          (((Finset.aemeasurable_fun_sum _ (hg k hk)).fun_mul
            ((hB k).pow_const _).aemeasurable).fun_mul hMw.aemeasurable).restrict]
        simp_rw [Finset.sum_mul]
    _ ≤ _ := by
        gcongr with ω
        exact ENNReal.sum_mul_rpow_sub_one_le t _ _ hq

/-- Hölder's inequality at the exponents `q` and `q / (q - 1)`, `1 ≤ q`, inside an `Lʳ` norm on
`S`: Mathlib's `ENNReal.lintegral_mul_norm_pow_le` for `Ψ ^ r` and `Φ ^ r` with the weights
`1 / q` and `1 - 1 / q`. -/
private theorem setLIntegral_rpow_mul_rpow_rpow_le {S : Set Ω} {Ψ Φ : Ω → ℝ≥0∞}
    (hΨ : AEMeasurable Ψ μ) (hΦ : AEMeasurable Φ μ) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    (∫⁻ ω in S, (Ψ ω ^ q⁻¹ * Φ ω ^ ((q - 1) / q)) ^ r ∂μ) ^ r⁻¹ ≤
      (∫⁻ ω in S, Ψ ω ^ r ∂μ) ^ (q * r)⁻¹ * (∫⁻ ω in S, Φ ω ^ r ∂μ) ^ ((q - 1) / (q * r)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict S) (p := q⁻¹) (q := (q - 1) / q)
    (hΨ.pow_const r).restrict (hΦ.pow_const r).restrict (inv_nonneg.2 hq0.le)
    (div_nonneg (by linarith) hq0.le) (by field_simp; ring)
  simp only [← ENNReal.rpow_mul, mul_comm r] at h
  rw [mul_inv, div_mul_eq_div_div, div_eq_mul_inv _ r, ENNReal.rpow_mul _ q⁻¹ r⁻¹,
    ENNReal.rpow_mul _ ((q - 1) / q) r⁻¹, ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le)]
  refine ENNReal.rpow_le_rpow ((lintegral_congr fun ω ↦ ?_).trans_le h) (inv_nonneg.2 hr.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]

/-- The dual Doob inequality in mixed norms for truncated sums, integrated over a set of finite
measure that is measurable for every conditioning σ-algebra of the family. -/
private theorem setLIntegral_sum_min_rpow_rpow_le {t : Finset κ} {s : Finset ι}
    {g : κ → ι → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, ∀ i ∈ s, AEMeasurable (g k i) μ) {S : Set Ω}
    (hS : ∀ i ∈ s, MeasurableSet[ℱ i] S) (hSμ : μ S ≠ ∞) {M : ℝ≥0∞} (hM : M ≠ ∞) {q r : ℝ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ∫⁻ ω in S, (∑ k ∈ t, min (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) M ^ q) ^ r ∂μ ≤
      ENNReal.ofReal (q * r) ^ (q * r) *
        ∫⁻ ω in S, (∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q) ^ r ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hqr : 0 < q * r := mul_pos hq0 hr0
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp [ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos hr0]
  have hS0 : MeasurableSet S := ℱ.le i₀ _ (hS i₀ hi₀)
  set Φ : Ω → ℝ≥0∞ := fun ω ↦ ∑ k ∈ t, min (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) M ^ q
  set Ψ : Ω → ℝ≥0∞ := fun ω ↦ ∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q
  set I := ∫⁻ ω in S, Φ ω ^ r ∂μ
  have hΦ : Measurable Φ := Finset.measurable_sum _ fun k _ ↦ ((Finset.measurable_sum _
    fun i _ ↦ measurable_condLExp' _ _ _).min measurable_const).pow_const q
  have hΨ : AEMeasurable Ψ μ := Finset.aemeasurable_fun_sum _ fun k hk ↦
    (Finset.aemeasurable_fun_sum _ (hg k hk)).pow_const q
  -- Garsia's inequality tested against the weight `(1_S Φ) ^ (r - 1)`.
  have hgarsia : I ≤ ENNReal.ofReal q * ∫⁻ ω in S, Ψ ω ^ q⁻¹ * Φ ω ^ ((q - 1) / q) *
      ⨆ i ∈ s, μ⁻[fun ω ↦ S.indicator Φ ω ^ (r - 1) | ℱ i] ω ∂μ := by
    refine le_of_eq_of_le (setLIntegral_congr_fun hS0 fun ω hω ↦ ?_)
      (setLIntegral_sum_min_rpow_mul_le hg hS M hq ((hΦ.aemeasurable.indicator hS0).pow_const _))
    rw [indicator_of_mem hω]
    have h := ENNReal.rpow_add_of_nonneg (x := Φ ω) 1 (r - 1) zero_le_one (by linarith)
    rwa [add_sub_cancel, ENNReal.rpow_one] at h
  -- `I` is finite thanks to the truncations.
  have hI : I ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    hr0.le (ENNReal.mul_ne_top (ENNReal.natCast_ne_top t.card) (ENNReal.rpow_ne_top_of_nonneg
      hq0.le hM))) hSμ) ((lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ((Finset.sum_le_sum fun k _ ↦
        ENNReal.rpow_le_rpow (min_le_right _ M) hq0.le).trans_eq (by rw [Finset.sum_const,
          nsmul_eq_mul])) hr0.le).trans_eq (setLIntegral_const S _))
  -- Doob's inequality at the conjugate exponent of `r`, then Hölder's inequality in `q`.
  have hexp : 1 - (q * r)⁻¹ = (q - 1) / (q * r) + (r - 1) / r := by field_simp; ring
  have hkey : I ≤ ENNReal.ofReal (q * r) * (∫⁻ ω in S, Ψ ω ^ r ∂μ) ^ (q * r)⁻¹ *
      I ^ (1 - (q * r)⁻¹) := by
    calc I ≤ ENNReal.ofReal q * (ENNReal.ofReal r *
          (∫⁻ ω in S, (Ψ ω ^ q⁻¹ * Φ ω ^ ((q - 1) / q)) ^ r ∂μ) ^ r⁻¹ * I ^ ((r - 1) / r)) :=
          hgarsia.trans (mul_le_mul_right (setLIntegral_mul_iSup_condLExp_indicator_rpow_le s hS0
            ((hΨ.pow_const q⁻¹).fun_mul (hΦ.pow_const _).aemeasurable) hΦ.aemeasurable hr) _)
      _ ≤ ENNReal.ofReal q * (ENNReal.ofReal r * ((∫⁻ ω in S, Ψ ω ^ r ∂μ) ^ (q * r)⁻¹ *
          I ^ ((q - 1) / (q * r))) * I ^ ((r - 1) / r)) := by
          gcongr
          exact setLIntegral_rpow_mul_rpow_rpow_le hΨ hΦ.aemeasurable hq hr0
      _ = _ := by
          rw [hexp, ENNReal.rpow_add_of_nonneg _ _ (div_nonneg (by linarith) hqr.le)
            (div_nonneg (by linarith) hr0.le), ENNReal.ofReal_mul hq0.le]
          ring
  -- Cancel the finite factor `I ^ (1 - 1 / (q r))`.
  have h := ENNReal.rpow_mul_le_rpow_of_mul_le_mul_rpow (x := 1)
    (by linarith [inv_pos.2 hqr] : 1 - (q * r)⁻¹ < 1) hI ((one_mul I).trans_le hkey)
  rwa [sub_sub_cancel, inv_inv, ENNReal.one_rpow, one_mul, ENNReal.mul_rpow_of_nonneg _ _ hqr.le,
    ENNReal.rpow_inv_rpow hqr.ne'] at h

/-- **The dual Doob inequality in mixed norms, integrated form.** For `1 ≤ q` and `1 ≤ r` and
nonnegative functions `g k i` indexed by finitely many coordinates `k` and times `i`,
`∫ (∑ₖ (∑ᵢ E[g k i | ℱ i]) ^ q) ^ r ≤ (q r) ^ (q r) ∫ (∑ₖ (∑ᵢ g k i) ^ q) ^ r`, on a σ-finite
filtration. The measure may be infinite and no integrability is assumed. -/
theorem lintegral_sum_sum_condLExp_rpow_rpow_le {t : Finset κ}
    {s : Finset ι} {g : κ → ι → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, ∀ i ∈ s, AEMeasurable (g k i) μ)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ∫⁻ ω, (∑ k ∈ t, (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) ^ q) ^ r ∂μ ≤
      ENNReal.ofReal (q * r) ^ (q * r) * ∫⁻ ω, (∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q) ^ r ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos hr0]
  -- Truncate at finite heights, then test on the sets of finite measure of the first
  -- conditioning σ-algebra.
  set A : κ → Ω → ℝ≥0∞ := fun k ω ↦ ∑ i ∈ s, μ⁻[g k i | ℱ i] ω
  have hA (k : κ) : Measurable (A k) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' _ _ _
  have hsup (ω : Ω) : (∑ k ∈ t, A k ω ^ q) ^ r = ⨆ n : ℕ, (∑ k ∈ t, min (A k ω) n ^ q) ^ r := by
    have hk (k : κ) : A k ω ^ q = ⨆ n : ℕ, min (A k ω) n ^ q := by
      rw [← ENNReal.iSup_rpow_of_pos hq0, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [Finset.sum_congr rfl fun k _ ↦ hk k, ENNReal.finsetSum_iSup_of_monotone
      fun k n m hnm ↦ by gcongr, ENNReal.iSup_rpow_of_pos hr0]
  rw [lintegral_congr hsup, lintegral_iSup (fun n ↦ (Finset.measurable_sum _ fun k _ ↦
    ((hA k).min measurable_const).pow_const q).pow_const r) fun n m hnm ω ↦ by dsimp only; gcongr]
  refine iSup_le fun n ↦ lintegral_le_of_forall_fin_meas_trim_le (ℱ.le (s.min' hs)) _
    fun S hS hSμ ↦ ?_
  exact (setLIntegral_sum_min_rpow_rpow_le hg (fun i hi ↦ ℱ.mono (s.min'_le i hi) _ hS) hSμ
    (ENNReal.natCast_ne_top n) hq hr).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

/-- **The dual Doob inequality in mixed norms `Lᵖ(ℓ^q)`.** For `1 ≤ q ≤ p < ∞` and nonnegative
functions `g k i` indexed by finitely many coordinates `k` and times `i`, the `Lᵖ` seminorm of the
`ℓ^q` norm of the sums `∑ᵢ E[g k i | ℱ i]` is at most `p` times that of the sums `∑ᵢ g k i`, on a
σ-finite filtration. The constant does not depend on the number of coordinates, the measure may be
infinite and no integrability is assumed. For one coordinate and `q = 1` this is the dual Doob
inequality `TauCeti.eLpNorm_sum_condLExp_le`. -/
theorem eLpNorm_sum_sum_condLExp_rpow_rpow_inv_le {t : Finset κ} {s : Finset ι}
    {g : κ → ι → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, ∀ i ∈ s, AEMeasurable (g k i) μ) {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    eLpNorm (fun ω ↦ (∑ k ∈ t, (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal p *
        eLpNorm (fun ω ↦ (∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp0 : 0 < p := hq0.trans_le hqp
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le hp0.le ENNReal.ofReal_ne_top
    ((Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun i _ ↦
      measurable_condLExp' _ _ _).pow_const q).pow_const _).aestronglyMeasurable ?_
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, inv_mul_eq_div]
  have h := lintegral_sum_sum_condLExp_rpow_rpow_le (ℱ := ℱ) hg hq ((one_le_div hq0).2 hqp)
  rw [mul_div_cancel₀ _ hq0.ne'] at h
  rwa [← ENNReal.ofReal_rpow_of_nonneg hp0.le hp0.le]

end TauCeti
