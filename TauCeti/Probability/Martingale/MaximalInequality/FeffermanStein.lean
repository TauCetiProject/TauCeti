/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Martingale.OnCover
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Doob's inequality in mixed norms below the diagonal, by duality

Let `ℱ` be a filtration indexed by a linear order on a measure space whose measure is σ-finite on
every level, and write `E[· | ℱ i]` for Mathlib's nonnegative conditional expectation
`MeasureTheory.condLExp`. This file proves the two mixed-norm inequalities of Fefferman–Stein type
for martingales on the side `p ≤ q` of the diagonal.

* **Dual Doob in `Lᵖ(ℓ^q)`.** For `1 ≤ q ≤ p < ∞` and nonnegative functions `g k i`, indexed by
  finitely many coordinates `k` and times `i`,
  `‖(∑ₖ (∑ᵢ E[g k i | ℱ i]) ^ q) ^ (1 / q)‖ₚ ≤ p ‖(∑ₖ (∑ᵢ g k i) ^ q) ^ (1 / q)‖ₚ`.
  At `q = 1` and for one coordinate this is the dual Doob inequality
  `TauCeti.eLpNorm_sum_condLExp_le`.
* **Doob in `Lᵖ(ℓ^q)`.** For `1 < p ≤ q < ∞` and a countable family of nonnegative processes
  dominated by their values at a time `n` in set integrals over the conditioning sets
  (nonnegative submartingales, and the norms of Banach-valued martingales on a cover),
  `‖(∑ₖ (uₖ★) ^ q) ^ (1 / q)‖ₚ ≤ p / (p - 1) ‖(∑ₖ (uₖ,ₙ) ^ q) ^ (1 / q)‖ₚ`, where
  `uₖ★ = ⨆ j ≤ n, uₖ,ⱼ` is the running maximum. Here the time set is countable. The constant is
  that of the scalar Doob inequality.

The constants do not depend on the number of coordinates, the filtration or the measure. The
measure may be infinite, the past before `n` unbounded, and no integrability is assumed.

## Main results

* `TauCeti.eLpNorm_sum_sum_condLExp_rpow_rpow_inv_le`: the dual Doob inequality in `Lᵖ(ℓ^q)` for
  `1 ≤ q ≤ p`.
* `TauCeti.eLpNorm_tsum_biSup_condLExp_rpow_rpow_inv_le_of_le_exponent`: Doob's inequality in
  `Lᵖ(ℓ^q)` for `1 < p ≤ q`, for the conditional expectations of a countable family.
* `TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent`: the same for processes dominated
  by their values at time `n` in set integrals.
* `TauCeti.eLpNorm_tsum_biSup_eNorm_rpow_rpow_inv_le_of_le_exponent`: the same for the norms of
  Banach-valued martingales on a cover.

## Implementation notes

For the dual inequality put `Aₖ = ∑ᵢ E[g k i | ℱ i]`, `Φ = ∑ₖ Aₖ ^ q` and `r = p / q`. Testing
Garsia's inequality `TauCeti.setLIntegral_min_sum_condLExp_rpow_mul_le` against the weight
`Φ ^ (r - 1)` gives `∫ Φ ^ r ≤ q ∫ ∑ₖ (∑ᵢ g k i) Aₖ ^ (q - 1) ⨆ᵢ E[Φ ^ (r - 1) | ℱ i]`. Hölder's
inequality in the coordinates, Hölder's inequality at the exponents `r` and `r / (r - 1)`, and
Doob's inequality `TauCeti.eLpNorm_biSup_condLExp_le` at the exponent `r / (r - 1)`, whose
constant is `r`, bound the right side by `q r ‖Ψ‖ᵣ ^ (1 / q) ‖Φ‖ᵣ ^ (1 - 1 / (q r))` with
`Ψ = ∑ₖ (∑ᵢ g k i) ^ q`. To cancel the last factor, each `Aₖ` is truncated at a finite height and
the integral is restricted to a set of finite measure in the first conditioning σ-algebra; both
truncations are removed by monotone convergence. Doob's inequality is applied to the filtration
sampled at the finitely many times involved, so the time set need not be countable.

For Doob's inequality write `Nₖ = ⨆ᵢ E[gₖ | ℱ i]` over a finite set of times and
`N = (∑ₖ Nₖ ^ q) ^ (1 / q)`. Choosing for each point the first time at which `Nₖ` is attained
linearizes the maximum: `Nₖ = ∑ᵢ 1_{Dₖᵢ} E[gₖ | ℱ i]` with disjoint `Dₖᵢ`. With the test functions
`φₖ = Nₖ ^ (q - 1) N ^ (p - q)`, self-adjointness of `E[· | ℱ i]` gives
`∫ N ^ p = ∫ ∑ₖ gₖ ∑ᵢ E[1_{Dₖᵢ} φₖ | ℱ i]`. Hölder's inequality and the dual inequality at the
conjugate exponents `q / (q - 1) ≤ p / (p - 1)` bound this by
`p / (p - 1) ‖(∑ₖ gₖ ^ q) ^ (1 / q)‖ₚ ‖N‖ₚ ^ (p - 1)`, since `(∑ₖ φₖ ^ (q / (q - 1))) ^ (1 - 1 / q)`
is `N ^ (p - 1)`. Monotone convergence passes to countable families and an unbounded past.

## References

* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), 107–115.
* A. M. Garsia, *Martingale Inequalities: Seminar Notes on Recent Progress*, W. A. Benjamin, 1973.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω ι κ : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m0} [SigmaFiniteFiltration μ ℱ]

/-! ### The dual inequality -/

omit [LinearOrder ι] in
/-- Hölder's inequality for a finite sum whose second factor carries the power `q - 1`, `1 ≤ q`. -/
private theorem sum_mul_rpow_sub_one_le (t : Finset κ) (x y : κ → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    ∑ k ∈ t, x k * y k ^ (q - 1) ≤
      (∑ k ∈ t, x k ^ q) ^ q⁻¹ * (∑ k ∈ t, y k ^ q) ^ ((q - 1) / q) := by
  rcases hq.eq_or_lt with rfl | hq1
  · simp
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq1
  have hexp : (q - 1) * (q / (q - 1)) = q := by
    field_simp
  refine (ENNReal.inner_le_Lp_mul_Lq t x (fun k ↦ y k ^ (q - 1)) hpq).trans_eq ?_
  simp only [← ENNReal.rpow_mul, hexp, one_div, inv_div]

/-- Doob's inequality over a finite set of times: for `1 < p`, the maximum over `s` of the
conditional expectations of `w` has `Lᵖ` seminorm at most `p / (p - 1)` times that of `w`. The
time set need not be countable: Doob's inequality is applied to the filtration sampled at the times
of `s`. -/
private theorem eLpNorm_iSup_mem_condLExp_le (s : Finset ι) {w : Ω → ℝ≥0∞}
    (hw : AEMeasurable w μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ i ∈ s, μ⁻[w | ℱ i] ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm w (ENNReal.ofReal p) μ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hτ : Monotone ((↑) : s → ι) := Subtype.mono_coe _
  refine le_of_eq_of_le (congrArg (eLpNorm · (ENNReal.ofReal p) μ) (funext fun ω ↦ ?_))
    (eLpNorm_biSup_condLExp_le (μ := μ) (ℱ := ℱ.comp hτ) (n := ⟨s.max' hs, s.max'_mem hs⟩) hw hp)
  simp only [Filtration.comp_apply]
  refine le_antisymm (iSup₂_le fun i hi ↦ le_iSup₂_of_le (f := fun (j : s) (_ : j ≤ ⟨s.max' hs,
    s.max'_mem hs⟩) ↦ μ⁻[w | ℱ j] ω) ⟨i, hi⟩ (s.le_max' i hi) le_rfl) ?_
  exact iSup₂_le fun j _ ↦
    le_iSup₂_of_le (f := fun i (_ : i ∈ s) ↦ μ⁻[w | ℱ i] ω) j j.property le_rfl

/-- Doob's inequality at the exponent `r / (r - 1)`, `1 < r`, for the conditional expectations at
the times of `s` of `1_S Φ ^ (r - 1)`, whose `r / (r - 1)`-th power is `1_S Φ ^ r`. -/
private theorem lintegral_iSup_condLExp_indicator_rpow_le (s : Finset ι)
    {S : Set Ω} (hS : MeasurableSet S) {Φ : Ω → ℝ≥0∞} (hΦ : AEMeasurable Φ μ) {r : ℝ}
    (hr : 1 < r) :
    (∫⁻ ω, (⨆ i ∈ s, μ⁻[S.indicator (fun ω ↦ Φ ω ^ (r - 1)) | ℱ i] ω) ^ (r / (r - 1)) ∂μ) ^
        ((r - 1) / r) ≤ ENNReal.ofReal r * (∫⁻ ω in S, Φ ω ^ r ∂μ) ^ ((r - 1) / r) := by
  set w : Ω → ℝ≥0∞ := S.indicator fun ω ↦ Φ ω ^ (r - 1)
  have hw : AEMeasurable w μ := (hΦ.pow_const _).indicator hS
  have hMw : Measurable fun ω ↦ ⨆ i ∈ s, μ⁻[w | ℱ i] ω :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  have hr1 : r - 1 ≠ 0 := by linarith
  have hr' : 1 < r / (r - 1) := (Real.HolderConjugate.conjExponent hr).symm.lt
  have hr'0 : ENNReal.ofReal (r / (r - 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hconst : r / (r - 1) / (r / (r - 1) - 1) = r := by
    field_simp
    ring
  -- The conjugate power of `1_S Φ ^ (r - 1)` is `1_S Φ ^ r`.
  have hpow : ∫⁻ ω, w ω ^ (r / (r - 1)) ∂μ = ∫⁻ ω in S, Φ ω ^ r ∂μ := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ S
    · have hexp : (r - 1) * (r / (r - 1)) = r := by field_simp
      simp only [w, indicator_of_mem hω, ← ENNReal.rpow_mul, hexp]
    · simp [w, indicator_of_notMem hω, ENNReal.zero_rpow_of_pos (by linarith : 0 < r / (r - 1))]
  have h := eLpNorm_iSup_mem_condLExp_le (ℱ := ℱ) s hw hr'
  rwa [hconst, eLpNorm_eq_lintegral_rpow hr'0 ENNReal.ofReal_ne_top hMw.aemeasurable,
    eLpNorm_eq_lintegral_rpow hr'0 ENNReal.ofReal_ne_top hw,
    ENNReal.toReal_ofReal (by linarith), hpow, one_div_div] at h

/-- Doob's inequality at the exponent conjugate to `r`, tested on `S`: for `1 ≤ r`, the
conditional expectations at the times of `s` of `1_S Φ ^ (r - 1)` pair with `X` on `S` to at most
`r ‖X‖_{Lʳ(S)} ‖Φ‖_{Lʳ(S)} ^ (r - 1)`. -/
private theorem setLIntegral_mul_iSup_condLExp_indicator_rpow_le {s : Finset ι}
    {S : Set Ω} (hS : MeasurableSet S) {X Φ : Ω → ℝ≥0∞} (hX : AEMeasurable X μ)
    (hΦ : AEMeasurable Φ μ) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω in S, X ω * ⨆ i ∈ s, μ⁻[S.indicator (fun ω ↦ Φ ω ^ (r - 1)) | ℱ i] ω ∂μ ≤
      ENNReal.ofReal r * (∫⁻ ω in S, X ω ^ r ∂μ) ^ r⁻¹ *
        (∫⁻ ω in S, Φ ω ^ r ∂μ) ^ ((r - 1) / r) := by
  set w : Ω → ℝ≥0∞ := S.indicator fun ω ↦ Φ ω ^ (r - 1)
  have hMw : Measurable fun ω ↦ ⨆ i ∈ s, μ⁻[w | ℱ i] ω :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  rcases hr.eq_or_lt with rfl | hr1
  · -- At `r = 1` the weight is the indicator of `S`, whose conditional expectations are at most
    -- one.
    have hle : ∀ᵐ ω ∂μ, ⨆ i ∈ s, μ⁻[w | ℱ i] ω ≤ 1 := by
      have h (i : ι) : ∀ᵐ ω ∂μ, μ⁻[w | ℱ i] ω ≤ 1 := by
        have hw1 : w ≤ᵐ[μ] 1 := ae_of_all _ fun ω ↦ by
          simp only [w, sub_self, ENNReal.rpow_zero]
          exact indicator_le_self' (fun _ _ ↦ zero_le) ω
        filter_upwards [condLExp_mono (mΩ := ℱ i) hw1] with ω hω
        simpa [condLExp_one (ℱ.le i) μ] using hω
      filter_upwards [(eventually_all_finset s).2 fun i _ ↦ h i] with ω hω
      exact iSup₂_le hω
    simp only [ENNReal.ofReal_one, one_mul, inv_one, ENNReal.rpow_one, sub_self, zero_div,
      ENNReal.rpow_zero, mul_one]
    exact lintegral_mono_ae ((ae_restrict_of_ae hle).mono fun ω hω ↦
      mul_le_of_le_one_right zero_le hω)
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hpq : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr1
  calc ∫⁻ ω in S, X ω * ⨆ i ∈ s, μ⁻[w | ℱ i] ω ∂μ
      ≤ (∫⁻ ω in S, X ω ^ r ∂μ) ^ (1 / r) *
          (∫⁻ ω in S, (⨆ i ∈ s, μ⁻[w | ℱ i] ω) ^ (r / (r - 1)) ∂μ) ^ (1 / (r / (r - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hX.restrict hMw.aemeasurable.restrict
    _ ≤ (∫⁻ ω in S, X ω ^ r ∂μ) ^ (1 / r) *
          (ENNReal.ofReal r * (∫⁻ ω in S, Φ ω ^ r ∂μ) ^ ((r - 1) / r)) := by
        gcongr
        rw [one_div_div]
        exact (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
          (div_nonneg (by linarith) hr0.le)).trans
          (lintegral_iSup_condLExp_indicator_rpow_le (ℱ := ℱ) s hS hΦ hr1)
    _ = _ := by
        rw [one_div, mul_left_comm, mul_assoc]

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
        exact sum_mul_rpow_sub_one_le t _ _ hq

/-- Hölder's inequality at the exponents `q` and `q / (q - 1)`, `1 ≤ q`, inside an `Lʳ` norm on
`S`. -/
private theorem setLIntegral_rpow_mul_rpow_rpow_le {S : Set Ω} {Ψ Φ : Ω → ℝ≥0∞}
    (hΨ : AEMeasurable Ψ μ) (hΦ : AEMeasurable Φ μ) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    (∫⁻ ω in S, (Ψ ω ^ q⁻¹ * Φ ω ^ ((q - 1) / q)) ^ r ∂μ) ^ r⁻¹ ≤
      (∫⁻ ω in S, Ψ ω ^ r ∂μ) ^ (q * r)⁻¹ * (∫⁻ ω in S, Φ ω ^ r ∂μ) ^ ((q - 1) / (q * r)) := by
  rcases hq.eq_or_lt with rfl | hq1
  · simp
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq1
  have hpow : ∫⁻ ω in S, (Ψ ω ^ q⁻¹ * Φ ω ^ ((q - 1) / q)) ^ r ∂μ =
      ∫⁻ ω in S, Ψ ω ^ (r / q) * Φ ω ^ ((q - 1) / q * r) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_eq_div]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hpq
    (hΨ.pow_const (r / q)).restrict (hΦ.pow_const ((q - 1) / q * r)).restrict
  have he1 : r / q * q = r := by field_simp
  have he2 : (q - 1) / q * r * (q / (q - 1)) = r := by
    have : q - 1 ≠ 0 := by linarith
    field_simp
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, he1, he2] at h
  rw [hpow]
  calc (∫⁻ ω in S, Ψ ω ^ (r / q) * Φ ω ^ ((q - 1) / q * r) ∂μ) ^ r⁻¹
      ≤ ((∫⁻ ω in S, Ψ ω ^ r ∂μ) ^ (1 / q) *
          (∫⁻ ω in S, Φ ω ^ r ∂μ) ^ (1 / (q / (q - 1)))) ^ r⁻¹ := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, one_div_div, one_div, mul_inv]
        congr 2
        field_simp

/-- The dual Doob inequality in mixed norms for truncated sums, integrated over a set of finite
measure that is measurable for every conditioning σ-algebra of the family. -/
private theorem setLIntegral_sum_min_rpow_rpow_le {t : Finset κ} {s : Finset ι}
    {g : κ → ι → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, ∀ i ∈ s, AEMeasurable (g k i) μ) {S : Set Ω}
    (hS0 : MeasurableSet S) (hS : ∀ i ∈ s, MeasurableSet[ℱ i] S) (hSμ : μ S ≠ ∞) {M : ℝ≥0∞}
    (hM : M ≠ ∞) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ∫⁻ ω in S, (∑ k ∈ t, min (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) M ^ q) ^ r ∂μ ≤
      ENNReal.ofReal (q * r) ^ (q * r) *
        ∫⁻ ω in S, (∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q) ^ r ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hqr : 0 < q * r := mul_pos hq0 hr0
  set Φ : Ω → ℝ≥0∞ := fun ω ↦ ∑ k ∈ t, min (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) M ^ q
  set Ψ : Ω → ℝ≥0∞ := fun ω ↦ ∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q
  set I := ∫⁻ ω in S, Φ ω ^ r ∂μ
  have hΦ : Measurable Φ := Finset.measurable_sum _ fun k _ ↦ ((Finset.measurable_sum _
    fun i _ ↦ measurable_condLExp' _ _ _).min measurable_const).pow_const q
  have hΨ : AEMeasurable Ψ μ := Finset.aemeasurable_fun_sum _ fun k hk ↦
    (Finset.aemeasurable_fun_sum _ (hg k hk)).pow_const q
  -- Garsia's inequality tested against the weight `1_S Φ ^ (r - 1)`.
  have hgarsia : I ≤ ENNReal.ofReal q * ∫⁻ ω in S, Ψ ω ^ q⁻¹ * Φ ω ^ ((q - 1) / q) *
      ⨆ i ∈ s, μ⁻[S.indicator (fun ω ↦ Φ ω ^ (r - 1)) | ℱ i] ω ∂μ := by
    refine le_of_eq_of_le ?_ (setLIntegral_sum_min_rpow_mul_le hg hS M hq
      ((hΦ.pow_const _).aemeasurable.indicator hS0))
    refine setLIntegral_congr_fun hS0 fun ω hω ↦ ?_
    simp only [indicator_of_mem hω]
    have h := ENNReal.rpow_add_of_nonneg (x := Φ ω) 1 (r - 1) zero_le_one (by linarith)
    rwa [add_sub_cancel, ENNReal.rpow_one] at h
  -- `I` is finite thanks to the truncations.
  have hI : I ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top t.card)
        (ENNReal.rpow_ne_top_of_nonneg hq0.le hM))) hSμ) ((lintegral_mono fun ω ↦ ?_).trans_eq
      (setLIntegral_const S _))
    refine ENNReal.rpow_le_rpow ((Finset.sum_le_sum fun k _ ↦
      ENNReal.rpow_le_rpow (min_le_right _ M) hq0.le).trans_eq ?_) hr0.le
    rw [Finset.sum_const, nsmul_eq_mul]
  -- Doob's inequality at the conjugate exponent of `r`, then Hölder's inequality in `q`.
  have hkey : I ≤ ENNReal.ofReal (q * r) * (∫⁻ ω in S, Ψ ω ^ r ∂μ) ^ (q * r)⁻¹ *
      I ^ (1 - (q * r)⁻¹) := by
    calc I ≤ ENNReal.ofReal q * (ENNReal.ofReal r *
          (∫⁻ ω in S, (Ψ ω ^ q⁻¹ * Φ ω ^ ((q - 1) / q)) ^ r ∂μ) ^ r⁻¹ * I ^ ((r - 1) / r)) :=
          hgarsia.trans (mul_le_mul_right (setLIntegral_mul_iSup_condLExp_indicator_rpow_le hS0
            ((hΨ.pow_const q⁻¹).fun_mul (hΦ.pow_const _).aemeasurable) hΦ.aemeasurable hr) _)
      _ ≤ ENNReal.ofReal q * (ENNReal.ofReal r * ((∫⁻ ω in S, Ψ ω ^ r ∂μ) ^ (q * r)⁻¹ *
          I ^ ((q - 1) / (q * r))) * I ^ ((r - 1) / r)) := by
          gcongr
          exact setLIntegral_rpow_mul_rpow_rpow_le hΨ hΦ.aemeasurable hq hr0
      _ = _ := by
          rw [show 1 - (q * r)⁻¹ = (q - 1) / (q * r) + (r - 1) / r by field_simp; ring,
            ENNReal.rpow_add_of_nonneg _ _ (div_nonneg (by linarith) hqr.le)
            (div_nonneg (by linarith) hr0.le), ENNReal.ofReal_mul hq0.le]
          ring
  -- Cancel the finite factor `I ^ (1 - 1 / (q r))`.
  have h := ENNReal.rpow_mul_le_rpow_of_mul_le_mul_rpow (x := 1)
    (by linarith [inv_pos.2 hqr] : 1 - (q * r)⁻¹ < 1) hI ((one_mul I).trans_le hkey)
  rwa [sub_sub_cancel, inv_inv, ENNReal.one_rpow, one_mul, ENNReal.mul_rpow_of_nonneg _ _ hqr.le,
    ENNReal.rpow_inv_rpow hqr.ne'] at h

/-- The dual Doob inequality in mixed norms in integrated form: for `1 ≤ q` and `1 ≤ r`,
`∫ (∑ₖ (∑ᵢ E[g k i | ℱ i]) ^ q) ^ r ≤ (q r) ^ (q r) ∫ (∑ₖ (∑ᵢ g k i) ^ q) ^ r`. -/
private theorem lintegral_sum_sum_condLExp_rpow_rpow_le {t : Finset κ}
    {s : Finset ι} {g : κ → ι → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, ∀ i ∈ s, AEMeasurable (g k i) μ)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ∫⁻ ω, (∑ k ∈ t, (∑ i ∈ s, μ⁻[g k i | ℱ i] ω) ^ q) ^ r ∂μ ≤
      ENNReal.ofReal (q * r) ^ (q * r) * ∫⁻ ω, (∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q) ^ r ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos hr0]
  -- Exhaust by sets of finite measure in the first conditioning σ-algebra and by finite heights.
  set ν := μ.trim (ℱ.le (s.min' hs))
  set A : κ → Ω → ℝ≥0∞ := fun k ω ↦ ∑ i ∈ s, μ⁻[g k i | ℱ i] ω
  set F : ℕ → Ω → ℝ≥0∞ := fun n ↦
    (spanningSets ν n).indicator fun ω ↦ (∑ k ∈ t, min (A k ω) n ^ q) ^ r
  have hS : ∀ n, MeasurableSet[ℱ (s.min' hs)] (spanningSets ν n) :=
    measurableSet_spanningSets ν
  have hA (k : κ) : Measurable (A k) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' _ _ _
  have hFm : ∀ n, Measurable (F n) := fun n ↦
    ((Finset.measurable_sum _ fun k _ ↦ ((hA k).min measurable_const).pow_const q).pow_const
      r).indicator (ℱ.le _ _ (hS n))
  have hFmono : Monotone F := fun n m hnm ω ↦
    (Set.indicator_le_indicator_of_subset (monotone_spanningSets ν hnm) (fun _ ↦ zero_le)
      ω).trans (Set.indicator_le_indicator (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦
        ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.2 hnm)) hq0.le) hr0.le))
  have hFsup : ∀ ω, ⨆ n, F n ω = (∑ k ∈ t, A k ω ^ q) ^ r := fun ω ↦ by
    refine iSup_eq_of_tendsto (fun n m hnm ↦ hFmono hnm ω) ?_
    obtain ⟨N, hN⟩ := mem_iUnion.1 ((iUnion_spanningSets ν).symm ▸ mem_univ ω)
    have hmin (k : κ) : Tendsto (fun n : ℕ ↦ min (A k ω) n) atTop (𝓝 (A k ω)) := by
      simpa using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
    have hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ t, min (A k ω) n ^ q) ^ r) atTop
        (𝓝 ((∑ k ∈ t, A k ω ^ q) ^ r)) :=
      (tendsto_finsetSum _ fun k _ ↦ (hmin k).ennrpow_const q).ennrpow_const r
    refine hlim.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    exact (Set.indicator_of_mem (monotone_spanningSets ν hn hN)
      (fun ω ↦ (∑ k ∈ t, min (A k ω) (n : ℝ≥0∞) ^ q) ^ r)).symm
  calc ∫⁻ ω, (∑ k ∈ t, A k ω ^ q) ^ r ∂μ = ⨆ n, ∫⁻ ω, F n ω ∂μ := by
        simp_rw [← hFsup]
        exact lintegral_iSup hFm hFmono
    _ ≤ ENNReal.ofReal (q * r) ^ (q * r) *
          ∫⁻ ω, (∑ k ∈ t, (∑ i ∈ s, g k i ω) ^ q) ^ r ∂μ := by
        refine iSup_le fun n ↦ ?_
        rw [lintegral_indicator (ℱ.le _ _ (hS n))]
        refine (setLIntegral_sum_min_rpow_rpow_le hg (ℱ.le _ _ (hS n))
          (fun i hi ↦ ℱ.mono (s.min'_le i hi) _ (hS n)) ?_ (ENNReal.natCast_ne_top n) hq
          hr).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
        rw [← trim_measurableSet_eq (ℱ.le _) (hS n)]
        exact (measure_spanningSets_lt_top ν n).ne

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

/-! ### Doob's inequality below the diagonal -/

omit [SigmaFiniteFiltration μ ℱ] in
/-- On a finite set of times, the sets where a given time is the first one at which a family of
functions attains its maximum are measurable, contain each point at most once, and linearize the
maximum. -/
private theorem exists_iSup_eq_sum_indicator (s : Finset ι) {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ i, Measurable (E i)) :
    ∃ D : ι → Set Ω, (∀ i, MeasurableSet (D i)) ∧
      (∀ ω, ⨆ i ∈ s, E i ω = ∑ i ∈ s, (D i).indicator (E i) ω) ∧
      ∀ (φ : Ω → ℝ≥0∞) ω, ∑ i ∈ s, (D i).indicator φ ω ≤ φ ω := by
  classical
  set N : Ω → ℝ≥0∞ := fun ω ↦ ⨆ i ∈ s, E i ω
  have hN : Measurable N := Measurable.biSup _ s.countable_toSet fun i _ ↦ hE i
  set D : ι → Set Ω := fun i ↦ {ω | E i ω = N ω} ∩ ⋂ j ∈ s.filter (· < i), {ω | E j ω ≠ N ω}
  have hmem (i : ι) (ω : Ω) : ω ∈ D i ↔ E i ω = N ω ∧ ∀ j ∈ s, j < i → E j ω ≠ N ω := by
    simp [D, Finset.mem_filter, and_imp]
  -- A point lies in at most one of the sets.
  have huniq (ω : Ω) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hωi : ω ∈ D i) (hωj : ω ∈ D j) :
      i = j := by
    rw [hmem] at hωi hωj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hωi.1 (hωj.2 i hi h)
    · exact h
    · exact absurd hωj.1 (hωi.2 j hj h)
  have hsum (φ : Ω → ℝ≥0∞) (ω : Ω) {i : ι} (hi : i ∈ s) (hωi : ω ∈ D i) :
      ∑ j ∈ s, (D j).indicator φ ω = φ ω := by
    rw [Finset.sum_eq_single i (fun j hj hji ↦ indicator_of_notMem
      (fun hωj ↦ hji (huniq ω hj hi hωj hωi)) _) (fun h ↦ absurd hi h), indicator_of_mem hωi]
  refine ⟨D, fun i ↦ (measurableSet_eq_fun (hE i) hN).inter (Finset.measurableSet_biInter _
    fun j _ ↦ (measurableSet_eq_fun (hE j) hN).compl), fun ω ↦ ?_, fun φ ω ↦ ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ E i ω) hs
    have hN₀ : E i₀ ω = N ω := le_antisymm (le_iSup₂_of_le i₀ hi₀ le_rfl) (iSup₂_le hmax)
    -- The first time at which the maximum is attained.
    set s' := s.filter fun i ↦ E i ω = N ω
    have hs' : s'.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hN₀⟩⟩
    obtain ⟨hi₁, hN₁⟩ := Finset.mem_filter.1 (s'.min'_mem hs')
    have hω₁ : ω ∈ D (s'.min' hs') := (hmem _ _).2 ⟨hN₁, fun j hj hlt heq ↦
      absurd (s'.min'_le j (Finset.mem_filter.2 ⟨hj, heq⟩)) (not_le.2 hlt)⟩
    have h := hsum (E (s'.min' hs')) ω hi₁ hω₁
    rw [hN₁] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    by_cases hωj : ω ∈ D j
    · rw [huniq ω hj hi₁ hωj hω₁]
    · simp [indicator_of_notMem hωj]
  · by_cases h : ∃ i ∈ s, ω ∈ D i
    · obtain ⟨i, hi, hωi⟩ := h
      exact (hsum φ ω hi hωi).le
    · simp only [not_exists, not_and] at h
      rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (h i hi) _]
      exact zero_le

omit [LinearOrder ι] in
/-- For `X = (∑ₖ xₖ ^ q) ^ (1 / q)` finite, `1 ≤ q` and `0 < p`, the test functions
`xₖ ^ (q - 1) X ^ (p - q)` pair with the `xₖ` to `X ^ p`. -/
private theorem rpow_le_sum_mul_rpow_mul_rpow (t : Finset κ) (x : κ → ℝ≥0∞) {p q : ℝ}
    (hp : 0 < p) (hq : 1 ≤ q) (hX : (∑ k ∈ t, x k ^ q) ^ q⁻¹ ≠ ∞) :
    ((∑ k ∈ t, x k ^ q) ^ q⁻¹) ^ p ≤
      ∑ k ∈ t, x k * (x k ^ (q - 1) * ((∑ k ∈ t, x k ^ q) ^ q⁻¹) ^ (p - q)) := by
  set X := (∑ k ∈ t, x k ^ q) ^ q⁻¹
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases eq_or_ne X 0 with hX0 | hX0
  · rw [hX0, ENNReal.zero_rpow_of_pos hp]
    exact zero_le
  have hXq : X ^ q = ∑ k ∈ t, x k ^ q := ENNReal.rpow_inv_rpow hq0.ne' _
  refine le_of_eq ?_
  calc X ^ p = X ^ q * X ^ (p - q) := by rw [← ENNReal.rpow_add _ _ hX0 hX, add_sub_cancel]
    _ = _ := by
        rw [hXq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc]
        congr 1
        have h := ENNReal.rpow_add_of_nonneg (x := x k) 1 (q - 1) zero_le_one (by linarith)
        rwa [add_sub_cancel, ENNReal.rpow_one] at h

omit [LinearOrder ι] in
/-- For `X = (∑ₖ xₖ ^ q) ^ (1 / q)` finite and `1 < p, q`, the test functions
`φₖ = xₖ ^ (q - 1) X ^ (p - q)` satisfy `(∑ₖ φₖ ^ q') ^ (p' / q') ≤ X ^ p` for the conjugate
exponents `q' = q / (q - 1)` and `p' = p / (p - 1)`. -/
private theorem sum_rpow_mul_rpow_rpow_rpow_le (t : Finset κ) (x : κ → ℝ≥0∞) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hX : (∑ k ∈ t, x k ^ q) ^ q⁻¹ ≠ ∞) :
    (∑ k ∈ t, (x k ^ (q - 1) * ((∑ k ∈ t, x k ^ q) ^ q⁻¹) ^ (p - q)) ^ (q / (q - 1))) ^
        (p / (p - 1) / (q / (q - 1))) ≤ ((∑ k ∈ t, x k ^ q) ^ q⁻¹) ^ p := by
  set X := (∑ k ∈ t, x k ^ q) ^ q⁻¹
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : q - 1 ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hq' : 0 < q / (q - 1) := div_pos hq0 (by linarith)
  have hr' : 0 < p / (p - 1) / (q / (q - 1)) := div_pos (div_pos (by linarith) (by linarith)) hq'
  rcases eq_or_ne X 0 with hX0 | hX0
  · -- Every coordinate vanishes, and so does every test function.
    have hx (k : κ) (hk : k ∈ t) : x k = 0 := by
      refine le_antisymm ?_ zero_le
      calc x k = (x k ^ q) ^ q⁻¹ := (ENNReal.rpow_rpow_inv hq0.ne' _).symm
        _ ≤ X := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j ↦ x j ^ q)
            (fun j _ ↦ zero_le) hk) (inv_nonneg.2 hq0.le)
        _ = 0 := hX0
    rw [Finset.sum_eq_zero fun k hk ↦ by rw [hx k hk, ENNReal.zero_rpow_of_pos (by linarith),
      zero_mul, ENNReal.zero_rpow_of_pos hq'], ENNReal.zero_rpow_of_pos hr']
    exact zero_le
  have hXq : X ^ q = ∑ k ∈ t, x k ^ q := ENNReal.rpow_inv_rpow hq0.ne' _
  have hterm (k : κ) : (x k ^ (q - 1) * X ^ (p - q)) ^ (q / (q - 1)) =
      x k ^ q * X ^ ((p - q) * (q / (q - 1))) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 2
    field_simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_mul, ← hXq,
    ← ENNReal.rpow_add _ _ hX0 hX, ← ENNReal.rpow_mul]
  refine le_of_eq (congrArg _ ?_)
  field_simp
  ring

/-- For `1 < p` and `1 ≤ q`, Doob's inequality in each coordinate shows that
`N = (∑ₖ (⨆ᵢ E[g k | ℱ i]) ^ q) ^ (1 / q)` has a finite `p`-th moment when
`G = (∑ₖ g k ^ q) ^ (1 / q)` has. -/
private theorem lintegral_rpow_sum_iSup_condLExp_rpow_ne_top {t : Finset κ}
    {s : Finset ι} {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {p q : ℝ}
    (hp : 1 < p) (hq : 1 ≤ q) (hJ : ∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ ≠ ∞) :
    ∫⁻ ω, ((∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p ∂μ ≠ ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set Nk : κ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ i ∈ s, μ⁻[g k | ℱ i] ω
  set G : Ω → ℝ≥0∞ := fun ω ↦ (∑ k ∈ t, g k ω ^ q) ^ q⁻¹
  have hNk (k : κ) : Measurable (Nk k) :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  have hG : AEMeasurable G μ :=
    (Finset.aemeasurable_fun_sum _ fun k hk ↦ (hg k hk).pow_const q).pow_const _
  have hpow {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
      eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ ω, f ω ^ p ∂μ := by
    have h := eLpNorm_rpow_eq_lintegral (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hf
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  -- Each coordinate is controlled by Doob's inequality.
  have hNk_le (k : κ) (hk : k ∈ t) :
      ∫⁻ ω, Nk k ω ^ p ∂μ ≤ ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ ω, G ω ^ p ∂μ := by
    have hgG : eLpNorm (g k) (ENNReal.ofReal p) μ ≤ eLpNorm G (ENNReal.ofReal p) μ :=
      eLpNorm_mono_eNorm (hg k hk).aestronglyMeasurable fun ω ↦ by
        simp only [eNorm_eq_self, G]
        calc g k ω = (g k ω ^ q) ^ q⁻¹ := (ENNReal.rpow_rpow_inv hq0.ne' _).symm
          _ ≤ _ := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j ↦ g j ω ^ q)
              (fun j _ ↦ zero_le) hk) (inv_nonneg.2 hq0.le)
    rw [← hpow (hNk k).aemeasurable, ← hpow hG, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact ENNReal.rpow_le_rpow ((eLpNorm_iSup_mem_condLExp_le (ℱ := ℱ) s (hg k hk) hp).trans
      (mul_le_mul_right hgG _)) hp0.le
  -- The `ℓ^q` norm is at most the `ℓ¹` norm, and the power `p` of a finite sum is at most a
  -- multiple of the sum of the powers.
  have hle (ω : Ω) : ((∑ k ∈ t, Nk k ω ^ q) ^ q⁻¹) ^ p ≤
      (t.card : ℝ≥0∞) ^ (p - 1) * ∑ k ∈ t, Nk k ω ^ p := by
    refine (ENNReal.rpow_le_rpow ?_ hp0.le).trans
      (ENNReal.rpow_sum_le_const_mul_sum_rpow t _ hp.le)
    refine (ENNReal.rpow_sum_le_sum_rpow t (fun k ↦ Nk k ω ^ q) (inv_pos.2 hq0)
      (inv_le_one_of_one_le₀ hq)).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact ENNReal.rpow_rpow_inv hq0.ne' _
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.natCast_ne_top _)), lintegral_finsetSum' _ fun k _ ↦
    ((hNk k).pow_const p).aemeasurable]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.natCast_ne_top _)) (ENNReal.sum_ne_top.2 fun k hk ↦
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
        ENNReal.ofReal_ne_top) hJ) (hNk_le k hk))

/-- Linearizing the maxima at the first time they are attained and moving the conditional
expectations onto the test functions: for measurable `ψ k` there are measurable `a k i` with
`∑ᵢ a k i ≤ ψ k` and `∫ ∑ₖ (⨆ᵢ E[g k | ℱ i]) ψ k = ∫ ∑ₖ g k ∑ᵢ E[a k i | ℱ i]`. -/
private theorem exists_lintegral_sum_iSup_condLExp_mul_eq {t : Finset κ} {s : Finset ι}
    {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {ψ : κ → Ω → ℝ≥0∞}
    (hψ : ∀ k, Measurable (ψ k)) :
    ∃ a : κ → ι → Ω → ℝ≥0∞, (∀ k i, Measurable (a k i)) ∧ (∀ k ω, ∑ i ∈ s, a k i ω ≤ ψ k ω) ∧
      ∫⁻ ω, ∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) * ψ k ω ∂μ =
        ∫⁻ ω, ∑ k ∈ t, g k ω * ∑ i ∈ s, μ⁻[a k i | ℱ i] ω ∂μ := by
  choose D hDm hDsup hDle using fun k ↦
    exists_iSup_eq_sum_indicator (E := fun i ↦ μ⁻[g k | ℱ i]) s fun i ↦ measurable_condLExp' _ _ _
  have ha (k : κ) (i : ι) : Measurable ((D k i).indicator (ψ k)) := (hψ k).indicator (hDm k i)
  refine ⟨fun k i ↦ (D k i).indicator (ψ k), ha, fun k ω ↦ hDle k (ψ k) ω, ?_⟩
  calc ∫⁻ ω, ∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) * ψ k ω ∂μ
      = ∫⁻ ω, ∑ k ∈ t, ∑ i ∈ s, μ⁻[g k | ℱ i] ω * (D k i).indicator (ψ k) ω ∂μ := by
        refine lintegral_congr fun ω ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) = _ from hDsup k ω, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hω : ω ∈ D k i <;> simp [hω]
    _ = ∑ k ∈ t, ∑ i ∈ s, ∫⁻ ω, μ⁻[g k | ℱ i] ω * (D k i).indicator (ψ k) ω ∂μ := by
        rw [lintegral_finsetSum' _ fun k _ ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦
          (measurable_condLExp' _ _ _).aemeasurable.fun_mul (ha k i).aemeasurable]
        exact Finset.sum_congr rfl fun k _ ↦ lintegral_finsetSum' _ fun i _ ↦
          (measurable_condLExp' _ _ _).aemeasurable.fun_mul (ha k i).aemeasurable
    _ = ∑ k ∈ t, ∑ i ∈ s, ∫⁻ ω, g k ω * μ⁻[(D k i).indicator (ψ k) | ℱ i] ω ∂μ :=
        Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i _ ↦
          MeasureTheory.lintegral_condLExp_mul (ℱ.le i) (hg k hk) (ha k i).aemeasurable
    _ = _ := by
        rw [lintegral_finsetSum' _ fun k hk ↦ (hg k hk).fun_mul (Finset.measurable_sum _
          fun i _ ↦ measurable_condLExp' _ _ _).aemeasurable]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mul_sum]
        rw [lintegral_finsetSum' _ fun i _ ↦
          (hg k hk).fun_mul (measurable_condLExp' _ _ _).aemeasurable]

/-- Hölder's inequality and the dual Doob inequality at the conjugate exponents
`q / (q - 1) ≤ p / (p - 1)` bound the pairing of the `g k` with the sums `∑ᵢ E[a k i | ℱ i]`. -/
private theorem lintegral_sum_mul_sum_condLExp_le {t : Finset κ} {s : Finset ι}
    {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {a : κ → ι → Ω → ℝ≥0∞}
    (ha : ∀ k i, AEMeasurable (a k i) μ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    ∫⁻ ω, ∑ k ∈ t, g k ω * ∑ i ∈ s, μ⁻[a k i | ℱ i] ω ∂μ ≤
      (∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ) ^ (1 / p) *
        (ENNReal.ofReal (p / (p - 1)) ^ (p / (p - 1)) * ∫⁻ ω,
          (∑ k ∈ t, (∑ i ∈ s, a k i ω) ^ (q / (q - 1))) ^ (p / (p - 1) / (q / (q - 1))) ∂μ) ^
            (1 / (p / (p - 1))) := by
  have hq : 1 < q := hp.trans_le hpq
  set p' := p / (p - 1)
  set q' := q / (q - 1)
  have hpp' : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hqq' : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq
  have hq'0 : 0 < q' := hqq'.symm.pos
  have hq'p' : q' ≤ p' := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  set A : κ → Ω → ℝ≥0∞ := fun k ω ↦ ∑ i ∈ s, μ⁻[a k i | ℱ i] ω
  have hA (k : κ) : Measurable (A k) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' _ _ _
  have hG : AEMeasurable (fun ω ↦ (∑ k ∈ t, g k ω ^ q) ^ q⁻¹) μ :=
    (Finset.aemeasurable_fun_sum _ fun k hk ↦ (hg k hk).pow_const q).pow_const _
  set Aq : Ω → ℝ≥0∞ := fun ω ↦ (∑ k ∈ t, A k ω ^ q') ^ (1 / q')
  have hAq : Measurable Aq :=
    (Finset.measurable_sum _ fun k _ ↦ (hA k).pow_const _).pow_const _
  have hdual := lintegral_sum_sum_condLExp_rpow_rpow_le (μ := μ) (ℱ := ℱ) (t := t) (s := s)
    (g := a) (fun k _ i _ ↦ ha k i) hqq'.symm.lt.le ((one_le_div hq'0).2 hq'p')
  rw [mul_div_cancel₀ _ hq'0.ne'] at hdual
  calc ∫⁻ ω, ∑ k ∈ t, g k ω * A k ω ∂μ
      ≤ ∫⁻ ω, ((fun ω ↦ (∑ k ∈ t, g k ω ^ q) ^ q⁻¹) * Aq) ω ∂μ := lintegral_mono fun ω ↦ by
        simpa only [Pi.mul_apply, Aq, one_div] using
          ENNReal.inner_le_Lp_mul_Lq t (fun k ↦ g k ω) (fun k ↦ A k ω) hqq'
    _ ≤ (∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ) ^ (1 / p) *
          (∫⁻ ω, Aq ω ^ p' ∂μ) ^ (1 / p') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpp' hG hAq.aemeasurable
    _ ≤ _ := by
        gcongr
        calc ∫⁻ ω, Aq ω ^ p' ∂μ = ∫⁻ ω, (∑ k ∈ t, A k ω ^ q') ^ (p' / q') ∂μ :=
              lintegral_congr fun ω ↦ by rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
          _ ≤ _ := hdual

/-- Doob's inequality in `Lᵖ(ℓ^q)` below the diagonal, for finitely many coordinates and a finite
set of times, in integrated form. -/
private theorem lintegral_rpow_sum_iSup_condLExp_rpow_le {t : Finset κ}
    {s : Finset ι} {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    ∫⁻ ω, ((∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ := by
  have hq : 1 < q := hp.trans_le hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  set p' := p / (p - 1)
  have hp'0 : 0 < p' := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hq'0 : 0 < q / (q - 1) := (Real.HolderConjugate.conjExponent hq).symm.pos
  set Nk : κ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ i ∈ s, μ⁻[g k | ℱ i] ω
  set N : Ω → ℝ≥0∞ := fun ω ↦ (∑ k ∈ t, Nk k ω ^ q) ^ q⁻¹
  set I := ∫⁻ ω, N ω ^ p ∂μ
  set J := ∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ
  have hNk (k : κ) : Measurable (Nk k) :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  have hN : Measurable N := (Finset.measurable_sum _ fun k _ ↦ (hNk k).pow_const q).pow_const _
  rcases eq_or_ne J ∞ with hJ | hJ
  · rw [hJ, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hp'0)
      ENNReal.ofReal_ne_top).ne']
    exact le_top
  have hI : I ≠ ∞ := lintegral_rpow_sum_iSup_condLExp_rpow_ne_top hg hp hq.le hJ
  have hNfin : ∀ᵐ ω ∂μ, N ω ≠ ∞ := by
    filter_upwards [ae_lt_top (hN.pow_const p) hI] with ω hω htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hω
    exact lt_irrefl _ hω
  -- Test against `φₖ = Nₖ ^ (q - 1) N ^ (p - q)`, which pairs with `Nₖ` to `N ^ p`.
  obtain ⟨a, ha, hale, heq⟩ := exists_lintegral_sum_iSup_condLExp_mul_eq (ℱ := ℱ) (s := s) hg
    (ψ := fun k ω ↦ Nk k ω ^ (q - 1) * N ω ^ (p - q))
    fun k ↦ ((hNk k).pow_const _).mul (hN.pow_const _)
  have hkey : I ≤ ENNReal.ofReal p' * J ^ p⁻¹ * I ^ (1 - p⁻¹) := by
    calc I ≤ ∫⁻ ω, ∑ k ∈ t, Nk k ω * (Nk k ω ^ (q - 1) * N ω ^ (p - q)) ∂μ :=
          lintegral_mono_ae (hNfin.mono fun ω hω ↦
            rpow_le_sum_mul_rpow_mul_rpow t (fun k ↦ Nk k ω) hp0 hq.le hω)
      _ = ∫⁻ ω, ∑ k ∈ t, g k ω * ∑ i ∈ s, μ⁻[a k i | ℱ i] ω ∂μ := heq
      _ ≤ J ^ (1 / p) * (ENNReal.ofReal p' ^ p' * ∫⁻ ω, (∑ k ∈ t, (∑ i ∈ s, a k i ω) ^
            (q / (q - 1))) ^ (p' / (q / (q - 1))) ∂μ) ^ (1 / p') :=
          lintegral_sum_mul_sum_condLExp_le hg (fun k i ↦ (ha k i).aemeasurable) hp hpq
      _ ≤ J ^ (1 / p) * (ENNReal.ofReal p' ^ p' * I) ^ (1 / p') := by
          gcongr
          refine lintegral_mono_ae (hNfin.mono fun ω hω ↦ ?_)
          refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦ ENNReal.rpow_le_rpow
            (hale k ω) hq'0.le) (div_pos hp'0 hq'0).le).trans ?_
          exact sum_rpow_mul_rpow_rpow_rpow_le t (fun k ↦ Nk k ω) hp hq hω
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp'0.ne', ENNReal.rpow_one, one_div,
            show (1 / p') = 1 - p⁻¹ by simp only [p']; field_simp]
          ring
  -- Cancel the finite factor `I ^ (1 - 1 / p)`.
  have h := ENNReal.rpow_mul_le_rpow_of_mul_le_mul_rpow (x := 1)
    (by linarith [inv_pos.2 hp0] : 1 - p⁻¹ < 1) hI ((one_mul I).trans_le hkey)
  rwa [sub_sub_cancel, inv_inv, ENNReal.one_rpow, one_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.rpow_inv_rpow hp0.ne'] at h

/-- **Doob's inequality in mixed norms `Lᵖ(ℓ^q)` below the diagonal, for conditional
expectations.** For `1 < p ≤ q < ∞` and a countable family of nonnegative functions `g k`, the
`Lᵖ` seminorm of the `ℓ^q` norm of the running maxima `⨆ j ≤ n, E[g k | ℱ j]` is at most
`p / (p - 1)` times that of the `ℓ^q` norm of the `g k`, on a σ-finite filtration indexed by a
countable linear order. The measure may be infinite, the past before `n` unbounded, and no
integrability is assumed. -/
theorem eLpNorm_tsum_biSup_condLExp_rpow_rpow_inv_le_of_le_exponent [Countable ι] [Countable κ]
    {g : κ → Ω → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ) (n : ι) {p q : ℝ} (hp : 1 < p)
    (hpq : p ≤ q) :
    eLpNorm (fun ω ↦ (∑' k, (⨆ j ≤ n, μ⁻[g k | ℱ j] ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ (∑' k, g k ω ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hc : 0 ≤ p / (p - 1) := div_nonneg hp0.le (by linarith)
  -- The value on finitely many coordinates and the times of a finite set up to `n`.
  set F : Finset κ × Finset ι → Ω → ℝ≥0∞ := fun ts ω ↦
    ((∑ k ∈ ts.1, (⨆ i ∈ ts.2.filter (· ≤ n), μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p
  have hmono (k : κ) (ω : Ω) :
      Monotone fun s : Finset ι ↦ (⨆ i ∈ s.filter (· ≤ n), μ⁻[g k | ℱ i] ω) ^ q :=
    fun s s' h ↦ ENNReal.rpow_le_rpow (biSup_mono fun i hi ↦ Finset.filter_subset_filter _ h hi)
      hq0.le
  have hFm (ts : Finset κ × Finset ι) : Measurable (F ts) :=
    ((Finset.measurable_sum _ fun k _ ↦ (Measurable.biSup _ (Finset.countable_toSet _)
      fun i _ ↦ measurable_condLExp' _ _ _).pow_const q).pow_const _).pow_const _
  have hFmono : Monotone F := fun ts ts' h ω ↦ by
    refine ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hq0.le)) hp0.le
    exact (Finset.sum_le_sum fun k _ ↦ hmono k ω h.2).trans
      (Finset.sum_le_sum_of_subset h.1)
  have hwin (k : κ) (ω : Ω) : ⨆ j ≤ n, μ⁻[g k | ℱ j] ω =
      ⨆ s : Finset ι, ⨆ i ∈ s.filter (· ≤ n), μ⁻[g k | ℱ i] ω := by
    refine le_antisymm (iSup₂_le fun j hj ↦ le_iSup_of_le {j} (le_iSup₂_of_le j
      (Finset.mem_filter.2 ⟨Finset.mem_singleton_self j, hj⟩) le_rfl)) ?_
    exact iSup_le fun s ↦ iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_filter.1 hi).2 le_rfl
  have hsup (ω : Ω) : ((∑' k, (⨆ j ≤ n, μ⁻[g k | ℱ j] ω) ^ q) ^ q⁻¹) ^ p = ⨆ ts, F ts ω := by
    calc ((∑' k, (⨆ j ≤ n, μ⁻[g k | ℱ j] ω) ^ q) ^ q⁻¹) ^ p
        = ((⨆ T : Finset κ, ∑ k ∈ T,
            ⨆ s : Finset ι, (⨆ i ∈ s.filter (· ≤ n), μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p := by
          simp_rw [hwin, ENNReal.iSup_rpow_of_pos hq0]
          rw [tsum_eq_iSup_sum]
      _ = ((⨆ T : Finset κ, ⨆ s : Finset ι, ∑ k ∈ T,
            (⨆ i ∈ s.filter (· ≤ n), μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p := by
          congr 2
          exact iSup_congr fun T ↦ ENNReal.finsetSum_iSup_of_monotone fun k ↦ hmono k ω
      _ = ⨆ T : Finset κ, ⨆ s : Finset ι, F (T, s) ω := by
          simp only [ENNReal.iSup_rpow_of_pos (inv_pos.2 hq0), ENNReal.iSup_rpow_of_pos hp0, F]
      _ = ⨆ ts, F ts ω := (iSup_prod (f := fun ts ↦ F ts ω)).symm
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le hc ENNReal.ofReal_ne_top
    ((Measurable.tsum fun k ↦ (Measurable.biSup (Iic n) (to_countable _) fun j _ ↦
      measurable_condLExp' _ _ _).pow_const q).pow_const _).aestronglyMeasurable ?_
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le]
  rw [lintegral_congr hsup, lintegral_iSup_directed (fun ts ↦ (hFm ts).aemeasurable)
    fun a b ↦ ⟨(a.1 ∪ b.1, a.2 ∪ b.2), hFmono ⟨Finset.subset_union_left,
      Finset.subset_union_left⟩, hFmono ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩,
    ← ENNReal.ofReal_rpow_of_nonneg hc hp0.le]
  refine iSup_le fun ts ↦ (lintegral_rpow_sum_iSup_condLExp_rpow_le (ℱ := ℱ)
    (fun k _ ↦ hg k) hp hpq).trans (mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _)
  exact ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow (sum_le_tsum _)
    (inv_nonneg.2 hq0.le)) hp0.le

/-- **Doob's inequality in mixed norms `Lᵖ(ℓ^q)` below the diagonal.** Let `(u i)` be a countable
family of processes with values in `[0, ∞]`, each measurable at every time `j ≤ n` and dominated
by its value at `n` in set integrals over the conditioning sets of time `j`, on a σ-finite
filtration indexed by a countable linear order. For `1 < p ≤ q < ∞`, the `Lᵖ` seminorm of the
`ℓ^q` norm of the running maxima up to `n` is at most `p / (p - 1)` times the `Lᵖ` seminorm of the
`ℓ^q` norm of the values at `n`. The constant does not depend on the family, the measure may be
infinite and the past before `n` unbounded. -/
theorem eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent [Countable ι] [Countable κ]
    {u : κ → ι → Ω → ℝ≥0∞} {n : ι} (hu : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (u i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, u i j ω ∂μ ≤ ∫⁻ ω in s, u i n ω ∂μ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, u i j ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ (∑' i, u i n ω ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ := by
  have hq0 : 0 < q := (zero_lt_one.trans hp).trans_le hpq
  -- Each value before `n` lies below the conditional expectation of the value at `n`.
  have hle : ∀ᵐ ω ∂μ, ∀ i, ∀ j, j ≤ n → u i j ω ≤ μ⁻[u i n | ℱ j] ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases hj : j ≤ n
    · filter_upwards [(MeasureTheory.ae_le_condLExp_iff_forall_setLIntegral_le (ℱ.le j)
        (hu i j hj)).2 (hsub i j hj)] with ω hω using fun _ ↦ hω
    · exact ae_of_all _ fun ω h ↦ absurd h hj
  refine (eLpNorm_mono_eNorm_ae ((Measurable.tsum fun i ↦ (Measurable.biSup (Iic n)
    (to_countable _) fun j hj ↦ (hu i j hj).mono (ℱ.le j) le_rfl).pow_const q).pow_const
      _).aestronglyMeasurable (hle.mono fun ω hω ↦ ?_)).trans
    (eLpNorm_tsum_biSup_condLExp_rpow_rpow_inv_le_of_le_exponent (ℱ := ℱ)
      (fun i ↦ ((hu i n le_rfl).mono (ℱ.le n) le_rfl).aemeasurable) n hp hpq)
  simp only [eNorm_eq_self]
  exact ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow
    (iSup₂_mono fun j hj ↦ hω i j hj) hq0.le) (inv_nonneg.2 hq0.le)

/-- **Doob's inequality in `Lᵖ(ℓ^q)` below the diagonal for Banach-valued martingales.** For a
countable family of martingales on a cover over a σ-finite filtration indexed by a countable linear
order and `1 < p ≤ q < ∞`, the `Lᵖ` seminorm of the `ℓ^q` norm of the running maxima up to `n` of
their norms is at most `p / (p - 1)` times the `Lᵖ` seminorm of the `ℓ^q` norm of their norms at
time `n`. -/
theorem eLpNorm_tsum_biSup_eNorm_rpow_rpow_inv_le_of_le_exponent [Countable ι] [Countable κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : κ → ι → Ω → E}
    (hf : ∀ i, MartingaleOnCover (f i) ℱ μ) (n : ι) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, ‖f i j ω‖ₑ) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ (∑' i, ‖f i n ω‖ₑ ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent
    (fun i j _ ↦ ((hf i).stronglyAdapted j).eNorm)
    (fun i _ hj _ hs ↦ (hf i).setLIntegral_eNorm_le hj hs) hp hpq

end TauCeti
