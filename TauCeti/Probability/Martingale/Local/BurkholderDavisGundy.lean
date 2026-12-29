/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
import TauCeti.MeasureTheory.Integral.LayerCake.GoodLambda
import TauCeti.MeasureTheory.Integral.Lebesgue.Supremum
import TauCeti.Probability.Martingale.Local.GoodLambda
import TauCeti.Probability.Martingale.Local.SquareCompensator

/-!
# The Burkholder–Davis–Gundy inequalities for continuous local martingales

Let `M` be a continuous local martingale with values in a real Banach space, indexed by `ℝ≥0` and
started at zero, for a finite measure, and let `A` be a continuous increasing process started at
zero such that `‖M‖² - A` is a local martingale. In a Hilbert space, `A` is the quadratic variation
of `M`. For every exponent `p ≥ 0` and `C = 2 ^ ((p + 1) (p + 2) / 2)`,

`E (sup_{s ≤ τ} ‖M_s‖) ^ p ≤ C E (√A_τ) ^ p` and `E (√A_τ) ^ p ≤ C E (sup_{s ≤ τ} ‖M_s‖) ^ p`,

both for a deterministic time and for an arbitrary stopping time `τ`, which may be infinite. The
expectations take values in `[0, ∞]`, so neither side is assumed to be finite. The constant depends
only on `p`; it is not optimal.

The filtration need not be complete or right-continuous, and `M` and `A` need not be adapted. The
second inequality holds for any initial value of `M`.

## Main results

* `ProbabilityTheory.Locally.lintegral_iSup_eNorm_rpow_le`,
  `ProbabilityTheory.Locally.lintegral_sqrt_rpow_le`: the two inequalities up to a deterministic
  time.
* `ProbabilityTheory.Locally.lintegral_iSup_eNorm_rpow_le_of_isStoppingTime`,
  `ProbabilityTheory.Locally.lintegral_iSup_sqrt_rpow_le_of_isStoppingTime`: the two inequalities up
  to a stopping time.

## Proof outline

The proof integrates the good-`λ` estimates of
`TauCeti.Probability.Martingale.Local.GoodLambda` for `β = 2`, with `δ` chosen so that
`δ² 2 ^ p = 1 / 2`. The bounds over all times follow by monotone convergence, and those up to a
stopping time `τ` by applying them to `stopIndicator τ M` and `stopIndicator τ A`. These are the
processes stopped at `τ`, set to zero where `τ` is the initial time.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §4.
* D. L. Burkholder and R. F. Gundy, *Extrapolation and interpolation of quasi-linear operators on
  martingales*, Acta Math. 124 (1970), 249–304.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → ℝ}

/-- **The Burkholder–Davis–Gundy inequality, upper bound**, up to a deterministic time. Let `M` be a
continuous local martingale with values in a Banach space, started at zero, and `A` a continuous
increasing process started at zero with `‖M‖² - A` a local martingale. For `p ≥ 0`,
`E (sup_{s ≤ T} ‖M_s‖) ^ p ≤ 2 ^ ((p + 1) (p + 2) / 2) E (√A_T) ^ p`. -/
theorem Locally.lintegral_iSup_eNorm_rpow_le
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) {p : ℝ} (hp : 0 ≤ p) (T : ℝ≥0) :
    ∫⁻ ω, (⨆ s ≤ T, ‖M s ω‖ₑ) ^ p ∂P ≤
      2 ^ ((p + 1) * (p + 2) / 2) * ∫⁻ ω, ENNReal.ofReal √(A T ω) ^ p ∂P := by
  have h1 := hM.aemeasurable_iSup_le_eNorm (fun _ h ↦ h.stronglyAdapted)
    (hMc.mono fun _ h _ _ ↦ h.continuousWithinAt) (T := T)
  have h2 := ((hM.aestronglyMeasurable_of_norm_sq_sub hMA T).mono
    (𝓕.le T)).aemeasurable.sqrt.ennreal_ofReal
  refine h1.lintegral_rpow_le_of_measure_two_mul_lt_le h2 hp fun δ l _ ↦ ?_
  have h21 : (2 : ℝ≥0) - 1 = 1 := tsub_eq_of_eq_add one_add_one_eq_two.symm
  simpa only [h21, one_pow, div_one] using
    hM.measure_mul_lt_iSup_eNorm_and_le hMc hMA hA hM0 hA0 T one_lt_two δ l

/-- **The Burkholder–Davis–Gundy inequality, lower bound**, up to a deterministic time. Let `M` be a
continuous local martingale with values in a Banach space, and `A` a continuous increasing process
started at zero with `‖M‖² - A` a local martingale. For `p ≥ 0`,
`E (√A_T) ^ p ≤ 2 ^ ((p + 1) (p + 2) / 2) E (sup_{s ≤ T} ‖M_s‖) ^ p`. The initial value of `M` is
arbitrary. -/
theorem Locally.lintegral_sqrt_rpow_le
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω))
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) {p : ℝ} (hp : 0 ≤ p) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal √(A T ω) ^ p ∂P ≤
      2 ^ ((p + 1) * (p + 2) / 2) * ∫⁻ ω, (⨆ s ≤ T, ‖M s ω‖ₑ) ^ p ∂P := by
  have h1 := hM.aemeasurable_iSup_le_eNorm (fun _ h ↦ h.stronglyAdapted)
    (hMc.mono fun _ h _ _ ↦ h.continuousWithinAt) (T := T)
  have h2 := ((hM.aestronglyMeasurable_of_norm_sq_sub hMA T).mono
    (𝓕.le T)).aemeasurable.sqrt.ennreal_ofReal
  refine h2.lintegral_rpow_le_of_measure_two_mul_lt_le h1 hp fun δ l _ ↦ ?_
  refine (hM.measure_mul_lt_sqrt_and_iSup_eNorm_le hMc hMA hA hA0 T one_lt_two δ l).trans
    (mul_le_mul_left (ENNReal.coe_le_coe.2 (div_le_self zero_le ?_)) _)
  rw [← NNReal.coe_le_coe, NNReal.coe_sub (one_le_pow₀ one_le_two)]
  norm_num

omit [IsFiniteMeasure P] [CompleteSpace E] in
/-- As the time tends to infinity, the moments of the running supremum of the norm and of `√A`
converge to the moments of their suprema over all times. -/
private theorem tendsto_lintegral_iSup_and_sqrt
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω)) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun T : ℝ≥0 ↦ ∫⁻ ω, (⨆ s ≤ T, ‖M s ω‖ₑ) ^ p ∂P) atTop
        (𝓝 (∫⁻ ω, (⨆ t, ‖M t ω‖ₑ) ^ p ∂P)) ∧
      Tendsto (fun T : ℝ≥0 ↦ ∫⁻ ω, ENNReal.ofReal √(A T ω) ^ p ∂P) atTop
        (𝓝 (∫⁻ ω, (⨆ t, ENNReal.ofReal √(A t ω)) ^ p ∂P)) := by
  constructor
  · have h := tendsto_lintegral_rpow_iSup (f := fun T ω ↦ ⨆ s ≤ T, ‖M s ω‖ₑ)
      (fun _ ↦ hM.aemeasurable_iSup_le_eNorm (fun _ h ↦ h.stronglyAdapted)
        (hMc.mono fun _ h _ _ ↦ h.continuousWithinAt))
      (.of_forall fun ω S T hST ↦ biSup_mono fun s hs ↦ hs.trans hST) hp
    simpa only [fun ω ↦ biSup_le_eq_iSup (f := fun t ↦ ‖M t ω‖ₑ)] using h
  · exact tendsto_lintegral_rpow_iSup
      (fun T ↦ ((hM.aestronglyMeasurable_of_norm_sq_sub hMA T).mono
        (𝓕.le T)).aemeasurable.sqrt.ennreal_ofReal)
      (hA.mono fun ω h s t hst ↦ ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (h hst))) hp

/-- The upper Burkholder–Davis–Gundy inequality over all times. -/
private theorem lintegral_iSup_eNorm_rpow_le_iSup
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, (⨆ t, ‖M t ω‖ₑ) ^ p ∂P ≤
      2 ^ ((p + 1) * (p + 2) / 2) * ∫⁻ ω, (⨆ t, ENNReal.ofReal √(A t ω)) ^ p ∂P := by
  obtain ⟨h1, h2⟩ := tendsto_lintegral_iSup_and_sqrt hM hMc hMA (hA.mono fun _ h ↦ h.1) hp
  exact le_of_tendsto_of_tendsto' h1
    (ENNReal.Tendsto.const_mul h2 (.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ENNReal.ofNat_ne_top)))
    fun T ↦ hM.lintegral_iSup_eNorm_rpow_le hMc hMA hA hM0 hA0 hp T

/-- The lower Burkholder–Davis–Gundy inequality over all times. -/
private theorem lintegral_iSup_sqrt_rpow_le
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω))
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, (⨆ t, ENNReal.ofReal √(A t ω)) ^ p ∂P ≤
      2 ^ ((p + 1) * (p + 2) / 2) * ∫⁻ ω, (⨆ t, ‖M t ω‖ₑ) ^ p ∂P := by
  obtain ⟨h1, h2⟩ := tendsto_lintegral_iSup_and_sqrt hM hMc hMA (hA.mono fun _ h ↦ h.1) hp
  exact le_of_tendsto_of_tendsto' h2
    (ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ENNReal.ofNat_ne_top)))
    fun T ↦ hM.lintegral_sqrt_rpow_le hMc hMA hA hA0 hp T

/-- The reduction from a stopping time `τ` to all times, for an increasing process `A`: in addition
to the properties of the processes `Z` and `V` of `Locally.exists_stopped_norm_sq_sub`, the process
`V` is increasing and starts at zero, the supremum of `√V` over all times is that of `√A` up to
`τ`, and the supremum of `‖Z‖` is at most that of `‖M‖` up to `τ`, with equality if `M` starts at
zero. -/
private theorem exists_stopped_iSup
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∃ (Z : ℝ≥0 → Ω → E) (V : ℝ≥0 → Ω → ℝ),
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 Z P ∧ (∀ᵐ ω ∂P, Continuous (Z · ω)) ∧
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) P ∧
      (∀ᵐ ω ∂P, Monotone (V · ω) ∧ Continuous (V · ω)) ∧ (∀ᵐ ω ∂P, V 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ⨆ t, ENNReal.ofReal √(V t ω) =
        ⨆ t : ℝ≥0, ⨆ _ : (t : WithTop ℝ≥0) ≤ τ ω, ENNReal.ofReal √(A t ω)) ∧
      (∀ᵐ ω ∂P, ⨆ t, ‖Z t ω‖ₑ ≤ ⨆ t : ℝ≥0, ⨆ _ : (t : WithTop ℝ≥0) ≤ τ ω, ‖M t ω‖ₑ) ∧
      ∀ᵐ ω ∂P, M 0 ω = 0 → Z 0 ω = 0 ∧
        ⨆ t, ‖Z t ω‖ₑ = ⨆ t : ℝ≥0, ⨆ _ : (t : WithTop ℝ≥0) ≤ τ ω, ‖M t ω‖ₑ := by
  obtain ⟨Z, V, hZ, -, hN, -, hc, heq⟩ := hM.exists_stopped_norm_sq_sub hMc hMA
    (hA.mono fun _ h ↦ h.2) (.of_forall fun _ _ _ h ↦ absurd h not_covBy_of_denselyOrdered) hτ
  refine ⟨Z, V, hZ, hc.mono fun _ h ↦ h.1, hN, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hc, heq, hA] with ω h1 h2 h3
    exact ⟨by simpa only [h2] using h3.1.stopIndicator, h1.2⟩
  · filter_upwards [heq, hA0] with ω h1 h2
    exact (h1 0).2.trans ((congrFun (stopIndicator_bot τ A) ω).trans
      (indicator_apply_eq_zero.2 fun _ ↦ h2))
  · filter_upwards [heq, hA0] with ω h1 h2
    simp only [h1, iSup_stopIndicator_eq (fun x : ℝ ↦ ENNReal.ofReal √x) τ h2]
  · filter_upwards [heq] with ω h1
    simp only [h1]
    exact iSup_le fun t ↦ (eNorm_stopIndicator_le_biSup τ M t ω).trans
      (iSup₂_le fun s _ ↦ le_iSup (fun s : ℝ≥0 ↦ ⨆ _ : (s : WithTop ℝ≥0) ≤ τ ω, ‖M s ω‖ₑ) s)
  · filter_upwards [heq] with ω h1 h2
    exact ⟨(h1 0).1.trans ((congrFun (stopIndicator_bot τ M) ω).trans
      (indicator_apply_eq_zero.2 fun _ ↦ h2)),
      by simp only [h1, iSup_stopIndicator_eq (fun x : E ↦ ‖x‖ₑ) τ h2]⟩

/-- **The Burkholder–Davis–Gundy inequality, upper bound**, up to a stopping time `τ`, which may be
infinite. Let `M` be a continuous local martingale with values in a Banach space, started at zero,
and `A` a continuous increasing process started at zero with `‖M‖² - A` a local martingale. For
`p ≥ 0`, `E (sup_{t ≤ τ} ‖M_t‖) ^ p ≤ 2 ^ ((p + 1) (p + 2) / 2) E (sup_{t ≤ τ} √A_t) ^ p`, where
`t` ranges over the finite times. For `τ = ⊤` these are the suprema over all times. -/
theorem Locally.lintegral_iSup_eNorm_rpow_le_of_isStoppingTime
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) {p : ℝ} (hp : 0 ≤ p) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, (⨆ t : ℝ≥0, ⨆ _ : (t : WithTop ℝ≥0) ≤ τ ω, ‖M t ω‖ₑ) ^ p ∂P ≤
      2 ^ ((p + 1) * (p + 2) / 2) *
        ∫⁻ ω, (⨆ t : ℝ≥0, ⨆ _ : (t : WithTop ℝ≥0) ≤ τ ω, ENNReal.ofReal √(A t ω)) ^ p ∂P := by
  obtain ⟨Z, V, h1, h2, h3, h4, h5, h6, -, h7⟩ := exists_stopped_iSup hM hMc hMA hA hA0 hτ
  rw [← lintegral_congr_ae ((hM0.mp h7).mono fun _ h ↦ congrArg (· ^ p) h.2),
    ← lintegral_congr_ae (h6.mono fun _ h ↦ congrArg (· ^ p) h)]
  exact lintegral_iSup_eNorm_rpow_le_iSup h1 h2 h3 h4 ((hM0.mp h7).mono fun _ h ↦ h.1) h5 hp

/-- **The Burkholder–Davis–Gundy inequality, lower bound**, up to a stopping time `τ`, which may be
infinite. Let `M` be a continuous local martingale with values in a Banach space, and `A` a
continuous increasing process started at zero with `‖M‖² - A` a local martingale. For `p ≥ 0`,
`E (sup_{t ≤ τ} √A_t) ^ p ≤ 2 ^ ((p + 1) (p + 2) / 2) E (sup_{t ≤ τ} ‖M_t‖) ^ p`, where `t`
ranges over the finite times. For `τ = ⊤` these are the suprema over all times. The initial value of
`M` is arbitrary. -/
theorem Locally.lintegral_iSup_sqrt_rpow_le_of_isStoppingTime
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω))
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) {p : ℝ} (hp : 0 ≤ p) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, (⨆ t : ℝ≥0, ⨆ _ : (t : WithTop ℝ≥0) ≤ τ ω, ENNReal.ofReal √(A t ω)) ^ p ∂P ≤
      2 ^ ((p + 1) * (p + 2) / 2) *
        ∫⁻ ω, (⨆ t : ℝ≥0, ⨆ _ : (t : WithTop ℝ≥0) ≤ τ ω, ‖M t ω‖ₑ) ^ p ∂P := by
  obtain ⟨Z, V, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_stopped_iSup hM hMc hMA hA hA0 hτ
  rw [← lintegral_congr_ae (h6.mono fun _ h ↦ congrArg (· ^ p) h)]
  refine (lintegral_iSup_sqrt_rpow_le h1 h2 h3 h4 h5 hp).trans (mul_le_mul_right ?_ _)
  exact lintegral_mono_ae (h7.mono fun _ h ↦ ENNReal.rpow_le_rpow h hp)

end ProbabilityTheory
