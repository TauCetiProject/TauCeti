/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
import TauCeti.MeasureTheory.Integral.Bochner.Markov
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Measure.GoodLambda
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.Local.SquareCompensator
import TauCeti.Probability.Martingale.RightContinuousFiltration
import TauCeti.Probability.Process.HittingTime.Crossing

/-!
# Good-`λ` estimates for continuous local martingales

Let `M` be a continuous local martingale with values in a real Banach space, indexed by `ℝ≥0` and
started at zero, for a finite measure, and let `A` be a continuous increasing process started at
zero such that `‖M‖² - A` is a local martingale. In a Hilbert space, `A` is the quadratic variation
of `M`. Write `U = sup_{s ≤ T} ‖M_s‖` and `V = √A_T`. For `β > 1` and `δ, l ≥ 0`,

* `P(U > β l, V ≤ δ l) ≤ δ² / (β - 1)² P(U > l)`;
* `P(V > β l, U ≤ δ l) ≤ δ² / (β² - 1) P(V > l)`.

These estimates integrate to the Burkholder–Davis–Gundy inequalities. The second one holds for any
initial value of `M`.

## Main results

* `ProbabilityTheory.Locally.measure_mul_lt_iSup_eNorm_and_le`: the first estimate.
* `ProbabilityTheory.Locally.measure_mul_lt_sqrt_and_iSup_eNorm_le`: the second estimate.

## Proof outline

For a bounded martingale `Z` with `‖Z‖² - V` a martingale and stopping times `α ≤ β ≤ T`,
`E (‖Z_β‖ - ‖Z_α‖)² ≤ E[‖Z_β‖² - ‖Z_α‖²] = E[V_β - V_α]` by optional stopping and conditional
Jensen. For the first estimate, `α` and `β` are the times at which `‖Z‖` first exceeds the levels
`l` and `β l`, both cut off when `V` exceeds `(δ l)²`. On the event in question
`‖Z_β‖ - ‖Z_α‖ = (β - 1) l`, while `V_β - V_α` is at most `(δ l)²` and vanishes unless `‖Z‖` exceeds
`l`. For the second estimate `‖Z‖²` and `V` exchange their roles.

The first time at which an almost surely continuous adapted process exceeds a level agrees almost
surely with a stopping time for the right-continuous hull of the filtration, for which `Z` and
`‖Z‖² - V` are still martingales. The general case follows by localization.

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

section GoodLambda

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Z : ℝ≥0 → Ω → E} {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Let `Z` be a continuous martingale with `‖Z‖² - V` a martingale, for a continuous `V`. Then `V`
is adapted, and both are right-continuous martingales for the right-continuous hull of the
filtration. -/
private theorem stronglyAdapted_and_martingale_rightCont (hZ : Martingale Z 𝓕 P)
    (hZc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (hN : Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕 P)
    (hVc : ∀ᵐ ω ∂P, Continuous (V · ω)) :
    StronglyAdapted 𝓕 V ∧ Martingale Z 𝓕.rightCont P ∧ (∀ᵐ ω ∂P, IsRightContinuous (Z · ω)) ∧
      Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕.rightCont P ∧
      ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ‖Z t ω‖ ^ 2 - V t ω := by
  have hNc : ∀ᵐ ω ∂P, Continuous fun t ↦ ‖Z t ω‖ ^ 2 - V t ω := by
    filter_upwards [hZc, hVc] with ω h1 h2 using (h1.norm.pow 2).sub h2
  refine ⟨fun t ↦ ?_, hZ.rightCont fun s ↦ hZc.mono fun _ h ↦ h.continuousWithinAt,
    hZc.mono fun _ h ↦ h.isRightContinuous,
    hN.rightCont fun s ↦ hNc.mono fun _ h ↦ h.continuousWithinAt,
    hNc.mono fun _ h ↦ h.isRightContinuous⟩
  simpa only [Pi.sub_def, Pi.pow_apply, sub_sub_cancel] using
    ((hZ.stronglyMeasurable t).norm.pow 2).sub (hN.stronglyMeasurable t)

/-- The first good-`λ` estimate for a square integrable martingale `Z`: with `‖Z‖² - V` a martingale
and `0 ≤ k < k'`, `P(sup ‖Z‖ > k', V_T ≤ c²) ≤ c² / (k' - k)² P(sup ‖Z‖ > k)`, the suprema over
`[0, T]`. -/
private theorem measure_exists_lt_norm_and_le_le (hZ : Martingale Z 𝓕 P)
    (hZT : MemLp (Z T) 2 P) (hZc : ∀ᵐ ω ∂P, Continuous (Z · ω))
    (hN : Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕 P)
    (hV : ∀ᵐ ω ∂P, Monotone (V · ω) ∧ Continuous (V · ω)) (hV0 : ∀ᵐ ω ∂P, V 0 ω = 0)
    (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 0) {k k' : ℝ} (hk0 : 0 ≤ k) (hk : k < k') (c : ℝ) :
    P {ω | (∃ s ≤ T, k' < ‖Z s ω‖) ∧ V T ω ≤ c ^ 2} ≤
      ENNReal.ofReal (c ^ 2 / (k' - k) ^ 2) * P {ω | ∃ s ≤ T, k < ‖Z s ω‖} := by
  have hVc : ∀ᵐ ω ∂P, Continuous (V · ω) := hV.mono fun _ h ↦ h.2
  obtain ⟨hVa, hZ', hZr, hN', hNr⟩ := stronglyAdapted_and_martingale_rightCont hZ hZc hN hVc
  obtain ⟨α, β, hα, hβ, hαβ, hβT, h⟩ :=
    Adapted.exists_isStoppingTime_rightCont_stoppedValue_eq (P := P) (X := fun t ω ↦ ‖Z t ω‖)
      (fun t ↦ (hZ.stronglyMeasurable t).norm.measurable) hVa.adapted
      (hZc.mono fun _ h ↦ h.norm) hVc hk.le (c ^ 2) (hZ0.mono fun ω h ↦ by simpa [h] using hk0) T
  have hαT ω : α ω ≤ T := (hαβ ω).trans (hβT ω)
  have h₁ := ((hZ'.memLp_stoppedValue hZr hβ hβT one_le_two hZT).norm.sub
    (hZ'.memLp_stoppedValue hZr hα hαT one_le_two hZT).norm).integrable_sq
  have he := hZ'.integral_sq_norm_sub_norm_stoppedValue_le hZr hα hβ hαβ hβT hZT
  have he' := hN'.integral_stoppedValue_sub_eq hNr hα hβ hαT hβT
  refine h₁.measure_le_ofReal_div_mul_of_integral_le (.of_forall fun _ ↦ sq_nonneg _)
    (he.trans_eq he') (pow_pos (sub_pos.2 hk) 2) ?_ ?_
  · filter_upwards [h, hV] with ω hω h' ⟨hex, hle⟩
    obtain ⟨h1, h2⟩ : ‖stoppedValue Z α ω‖ = k ∧ ‖stoppedValue Z β ω‖ = k' :=
      hω.2.2 hex fun _ hs ↦ (h'.1 hs).trans hle
    simp only [Pi.sub_apply, h1, h2, le_refl]
  · filter_upwards [h, hV, hV0] with ω hω h' h0
    refine le_indicator_apply (fun _ ↦ ?_) fun hn ↦ ?_
    · rcases hω.1 with h1 | h1
      · simpa only [stoppedValue, h1, sub_self] using sq_nonneg c
      · have : 0 ≤ stoppedValue V α ω := h0 ▸ h'.1 zero_le
        linarith
    · simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hn
      simp only [stoppedValue, hω.2.1 hn, sub_self, le_refl]

/-- The second good-`λ` estimate for a square integrable martingale `Z`: with `‖Z‖² - V` a
martingale and `0 ≤ k < k'`, `P(V_T > k', sup ‖Z‖ ≤ c) ≤ c² / (k' - k) P(V_T > k)`, the supremum
over `[0, T]`. -/
private theorem measure_lt_and_forall_norm_le_le (hZ : Martingale Z 𝓕 P)
    (hZT : MemLp (Z T) 2 P) (hZc : ∀ᵐ ω ∂P, Continuous (Z · ω))
    (hN : Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕 P)
    (hV : ∀ᵐ ω ∂P, Monotone (V · ω) ∧ Continuous (V · ω)) (hV0 : ∀ᵐ ω ∂P, V 0 ω = 0)
    {k k' : ℝ} (hk0 : 0 ≤ k) (hk : k < k') (c : ℝ) :
    P {ω | k' < V T ω ∧ ∀ s ≤ T, ‖Z s ω‖ ≤ c} ≤
      ENNReal.ofReal (c ^ 2 / (k' - k)) * P {ω | k < V T ω} := by
  have hVc : ∀ᵐ ω ∂P, Continuous (V · ω) := hV.mono fun _ h ↦ h.2
  obtain ⟨hVa, hZ', hZr, hN', hNr⟩ := stronglyAdapted_and_martingale_rightCont hZ hZc hN hVc
  obtain ⟨α, β, hα, hβ, hαβ, hβT, h⟩ :=
    hVa.adapted.exists_isStoppingTime_rightCont_stoppedValue_eq (P := P) (Y := fun t ω ↦ ‖Z t ω‖)
      (fun t ↦ (hZ.stronglyMeasurable t).norm.measurable) hVc (hZc.mono fun _ h ↦ h.norm) hk.le c
      (hV0.mono fun ω h ↦ by simpa [h] using hk0) T
  have hαT ω : α ω ≤ T := (hαβ ω).trans (hβT ω)
  have h₂ := (hN'.integrable_stoppedValue_sub_iff hNr hα hβ hαT hβT).1
    ((hZ'.memLp_stoppedValue hZr hβ hβT one_le_two hZT).norm.integrable_sq.sub
      (hZ'.memLp_stoppedValue hZr hα hαT one_le_two hZT).norm.integrable_sq)
  refine h₂.measure_le_ofReal_div_mul_of_integral_le ?_
    (hN'.integral_stoppedValue_sub_eq hNr hα hβ hαT hβT).ge (sub_pos.2 hk) ?_ ?_
  · filter_upwards [hV] with ω h' using sub_nonneg.2
      (h'.1 (WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (hβT ω)) (hαβ ω)))
  · filter_upwards [h] with ω hω ⟨hlt, hle⟩
    obtain ⟨h1, h2⟩ := hω.2.2 ⟨T, le_rfl, hlt⟩ hle
    rw [h1, h2]
  · filter_upwards [h, hV] with ω hω h'
    refine le_indicator_apply (fun _ ↦ ?_) fun hn ↦ ?_
    · rcases hω.1 with h1 | h1
      · simpa only [stoppedValue, h1, sub_self] using sq_nonneg c
      · have : ‖stoppedValue Z β ω‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact (sub_le_self _ (sq_nonneg ‖stoppedValue Z α ω‖)).trans this
    · simp only [stoppedValue, hω.2.1 fun _ hs ↦ (h'.1 hs).trans (not_lt.1 hn), sub_self, le_refl]

end GoodLambda

section LocalMartingale

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → ℝ}

/-- Square integrable martingale stages `Z n` of a continuous local martingale `M`, with
accompanying increasing processes `V n`, for an increasing process `A` started at zero with
`‖M‖² - A` a local martingale: `‖Z n‖² - V n` is a martingale, each value of `Z n` is zero or an
earlier value of `M`, `V n ≤ A`, and on every bounded time interval both agree with `M` and `A` for
large `n`. -/
private theorem exists_increasing_stages
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) :
    ∃ (Z : ℕ → ℝ≥0 → Ω → E) (V : ℕ → ℝ≥0 → Ω → ℝ),
      (∀ n, Martingale (Z n) 𝓕 P ∧
        Martingale (fun t ω ↦ ‖Z n t ω‖ ^ 2 - V n t ω) 𝓕 P ∧ (∀ t, MemLp (Z n t) 2 P) ∧
        (∀ᵐ ω ∂P, Continuous (Z n · ω)) ∧
        (∀ᵐ ω ∂P, Monotone (V n · ω) ∧ Continuous (V n · ω)) ∧ (∀ᵐ ω ∂P, V n 0 ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ s, (Z n s ω = 0 ∨ ∃ u ≤ s, Z n s ω = M u ω) ∧ V n s ω ≤ A s ω) ∧
      ∀ᵐ ω ∂P, ∀ T, ∀ᶠ n in atTop, ∀ s ≤ T, Z n s ω = M s ω ∧ V n s ω = A s ω := by
  obtain ⟨κ, Z, V, -, hZ, hev⟩ := hM.exists_bounded_increasing_stages_norm_sq_sub hMc hMA hA
    (.of_forall fun _ _ _ h ↦ absurd h not_covBy_of_denselyOrdered)
  refine ⟨Z, V, fun n ↦ ?_, hev⟩
  obtain ⟨h1, -, h3, h4, h5, h6, heq⟩ := hZ n
  refine ⟨h1, h3, fun t ↦ .of_bound (h1.integrable t).1 _ (h4.mono fun _ h ↦ h t), h5, h6,
    ?_, ?_⟩
  · filter_upwards [heq, hA0] with ω h1 h2
    exact (h1 0).2.trans ((congrFun (stopIndicator_bot (κ n) A) ω).trans
      (indicator_apply_eq_zero.2 fun _ ↦ h2))
  · filter_upwards [heq, hA, hA0] with ω h1 h2 h3 s
    rw [(h1 s).1, (h1 s).2]
    constructor
    · rcases stopIndicator_path_cases (κ n) M ω with ⟨-, h⟩ | ⟨-, h⟩ | ⟨r, -, h⟩
      · exact .inl (congrFun h s)
      · exact .inr ⟨s, le_rfl, congrFun h s⟩
      · exact .inr ⟨min s r, min_le_left _ _, congrFun h s⟩
    · rcases stopIndicator_path_cases (κ n) A ω with ⟨-, h⟩ | ⟨-, h⟩ | ⟨r, -, h⟩
      · exact (congrFun h s).trans_le (h3.ge.trans (h2.1 zero_le))
      · exact (congrFun h s).le
      · exact (congrFun h s).trans_le (h2.1 (min_le_left _ _))

/-- The first good-`λ` estimate, for real levels `0 ≤ k < k'`: `P(sup ‖M‖ > k', A_T ≤ c²) ≤
c² / (k' - k)² P(sup ‖M‖ > k)`, the suprema over `[0, T]`. -/
private theorem measure_exists_lt_norm_and_le_le_of_locally
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) {k k' : ℝ} (hk0 : 0 ≤ k) (hk : k < k') (c : ℝ) (T : ℝ≥0) :
    P {ω | (∃ s ≤ T, k' < ‖M s ω‖) ∧ A T ω ≤ c ^ 2} ≤
      ENNReal.ofReal (c ^ 2 / (k' - k) ^ 2) * P {ω | ∃ s ≤ T, k < ‖M s ω‖} := by
  obtain ⟨Z, V, hZ, hev⟩ := exists_increasing_stages hM hMc hMA hA hA0
  -- for large `n`, the event for `M` is contained in the event for the stage `Z n`
  refine measure_le_of_eventually_mem_of_frequently_measure_le (l := atTop)
    (G := fun n ↦ {ω | (∃ s ≤ T, k' < ‖Z n s ω‖) ∧ V n T ω ≤ c ^ 2}) ?_ (.of_forall fun n ↦ ?_)
  · filter_upwards [hev] with ω h ⟨⟨s, hs, hks⟩, hle⟩
    filter_upwards [h T] with n hn
    exact ⟨⟨s, hs, (hn s hs).1 ▸ hks⟩, (hn T le_rfl).2 ▸ hle⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h8⟩ := hZ n
    have h7 : ∀ᵐ ω ∂P, Z n 0 ω = 0 := by
      filter_upwards [h8, hM0] with ω h h0
      exact (h 0).1.elim id fun ⟨u, hu, h'⟩ ↦ h'.trans (nonpos_iff_eq_zero.1 hu ▸ h0)
    refine (measure_exists_lt_norm_and_le_le h1 (h3 T) h4 h2 h5 h6 h7 hk0 hk c).trans
      (mul_le_mul_right (measure_mono_ae ?_) _)
    filter_upwards [h8] with ω h ⟨s, hs, hks⟩
    rcases (h s).1 with h0 | ⟨u, hu, h0⟩
    · rw [h0, norm_zero] at hks
      exact absurd hks (not_lt.2 hk0)
    · exact ⟨u, hu.trans hs, h0 ▸ hks⟩

/-- The second good-`λ` estimate, for real levels `0 ≤ k < k'`: `P(A_T > k', sup ‖M‖ ≤ c) ≤
c² / (k' - k) P(A_T > k)`, the supremum over `[0, T]`. -/
private theorem measure_lt_and_forall_norm_le_le_of_locally
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    {k k' : ℝ} (hk0 : 0 ≤ k) (hk : k < k') (c : ℝ) (T : ℝ≥0) :
    P {ω | k' < A T ω ∧ ∀ s ≤ T, ‖M s ω‖ ≤ c} ≤
      ENNReal.ofReal (c ^ 2 / (k' - k)) * P {ω | k < A T ω} := by
  obtain ⟨Z, V, hZ, hev⟩ := exists_increasing_stages hM hMc hMA hA hA0
  -- for large `n`, the event for `A` is contained in the event for the stage `V n`
  refine measure_le_of_eventually_mem_of_frequently_measure_le (l := atTop)
    (G := fun n ↦ {ω | k' < V n T ω ∧ ∀ s ≤ T, ‖Z n s ω‖ ≤ c}) ?_ (.of_forall fun n ↦ ?_)
  · filter_upwards [hev] with ω h ⟨hlt, hle⟩
    filter_upwards [h T] with n hn
    exact ⟨(hn T le_rfl).2 ▸ hlt, fun s hs ↦ (hn s hs).1 ▸ hle s hs⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h8⟩ := hZ n
    refine (measure_lt_and_forall_norm_le_le h1 (h3 T) h4 h2 h5 h6 hk0 hk c).trans
      (mul_le_mul_right (measure_mono_ae ?_) _)
    filter_upwards [h8] with ω h hω using hω.trans_le (h T).2

/-- **The good-`λ` estimate for the maximal function.** Let `M` be a continuous local martingale
with values in a Banach space, started at zero, and `A` a continuous increasing process started at
zero with `‖M‖² - A` a local martingale. For `β > 1` and `δ, l ≥ 0`,
`P(sup_{s ≤ T} ‖M_s‖ > β l, √A_T ≤ δ l) ≤ δ² / (β - 1)² P(sup_{s ≤ T} ‖M_s‖ > l)`. -/
theorem Locally.measure_mul_lt_iSup_eNorm_and_le
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) (T : ℝ≥0) {β : ℝ≥0} (hβ : 1 < β) (δ l : ℝ≥0) :
    P {ω | (β * l : ℝ≥0) < ⨆ s ≤ T, ‖M s ω‖ₑ ∧ ENNReal.ofReal √(A T ω) ≤ (δ * l : ℝ≥0)} ≤
      (δ ^ 2 / (β - 1) ^ 2 : ℝ≥0) * P {ω | (l : ℝ≥0∞) < ⨆ s ≤ T, ‖M s ω‖ₑ} := by
  refine measure_mul_lt_and_le_le_of_forall_pos (fun l hl ↦ ?_) l
  simp only [lt_iSup_iff, coe_lt_eNorm, ← NNReal.coe_lt_coe, coe_nnNorm, exists_prop,
    ENNReal.ofReal_le_coe, Real.sqrt_le_iff, NNReal.coe_nonneg, true_and]
  have hβ' : (0 : ℝ) < β - 1 := sub_pos.2 (by exact_mod_cast hβ)
  have : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : ((β * l : ℝ≥0) : ℝ) - l = (β - 1) * l := by push_cast; ring
  refine (measure_exists_lt_norm_and_le_le_of_locally hM hMc hMA hA hM0 hA0 l.coe_nonneg
    (by rw [← sub_pos, h1]; positivity) _ T).trans_eq ?_
  rw [h1, ← ENNReal.ofReal_coe_nnreal]
  congr 2
  push_cast [NNReal.coe_sub hβ.le]
  field_simp

/-- **The good-`λ` estimate for the compensator of the squared norm.** Let `M` be a continuous local
martingale with values in a Banach space, and `A` a continuous increasing process started at zero
with `‖M‖² - A` a local martingale. For `β > 1` and `δ, l ≥ 0`,
`P(√A_T > β l, sup_{s ≤ T} ‖M_s‖ ≤ δ l) ≤ δ² / (β² - 1) P(√A_T > l)`. The initial value of `M` is
arbitrary. -/
theorem Locally.measure_mul_lt_sqrt_and_iSup_eNorm_le
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (T : ℝ≥0) {β : ℝ≥0} (hβ : 1 < β) (δ l : ℝ≥0) :
    P {ω | (β * l : ℝ≥0) < ENNReal.ofReal √(A T ω) ∧ ⨆ s ≤ T, ‖M s ω‖ₑ ≤ (δ * l : ℝ≥0)} ≤
      (δ ^ 2 / (β ^ 2 - 1) : ℝ≥0) * P {ω | (l : ℝ≥0∞) < ENNReal.ofReal √(A T ω)} := by
  refine measure_mul_lt_and_le_le_of_forall_pos (fun l hl ↦ ?_) l
  simp only [iSup_le_iff, eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, ← not_le,
    ENNReal.ofReal_le_coe, Real.sqrt_le_iff, NNReal.coe_nonneg, true_and]
  simp only [not_le]
  have hβ' : (0 : ℝ) < β ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ (by exact_mod_cast hβ) two_ne_zero)
  have : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : ((β * l : ℝ≥0) : ℝ) ^ 2 - (l : ℝ) ^ 2 = (β ^ 2 - 1) * l ^ 2 := by push_cast; ring
  refine (measure_lt_and_forall_norm_le_le_of_locally hM hMc hMA hA hA0 (sq_nonneg _)
    (by rw [← sub_pos, h1]; positivity) _ T).trans_eq ?_
  rw [h1, ← ENNReal.ofReal_coe_nnreal]
  congr 2
  push_cast [NNReal.coe_sub (one_le_pow₀ hβ.le : 1 ≤ β ^ 2)]
  field_simp

end LocalMartingale

end ProbabilityTheory
