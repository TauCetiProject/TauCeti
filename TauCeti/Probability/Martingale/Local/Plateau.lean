/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Martingale.Local.Bounded
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Martingale.Local.Version
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Process.HittingTime.Sampled
import TauCeti.Topology.ContinuousOn.Dense
import TauCeti.Topology.Order.LeftRight

/-!
# Continuous local martingales and the plateaus of their quadratic variation

Let `M` be a continuous local martingale with values in a real Hilbert space, and let `A` be a
continuous nondecreasing process such that `‖M‖² - A` is a local martingale. Almost surely, `M` and
`A` have the same intervals of constancy: for all times `s ≤ t` simultaneously, `A s = A t` if and
only if `M` is constant on `[s, t]`. For a real-valued `M` such an `A` is, up to its initial value,
the quadratic variation of `M`.

In particular `M` does not move while `A` is constant. A time change of `M` by an inverse of `A`
jumps over the plateaus of `A`, and this is what makes the time-changed process continuous.

The filtration is raw: it need not be right-continuous or complete. A local martingale is a process
which satisfies `ProbabilityTheory.Locally` for the property of being a martingale; the localized
martingales need not have càdlàg paths. The process `A` need not be adapted, and it need not start
from zero.

## Main results

* `ProbabilityTheory.Locally.ae_forall_apply_eq_iff_forall_mem_Icc`: almost surely, for all `s ≤ t`,
  `A s = A t` if and only if `M` is constant on `[s, t]`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §1.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped NNReal Topology

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {q r : ℝ≥0}

/-- Let `X` and `Y` be real processes such that `Y` is adapted, vanishes up to time `q` and has
almost surely continuous paths. Suppose that `X` and `Y`, stopped at any stopping time `τ > q` with
countable range, have the same expectation at time `r`, that the stopped values of `X` are
nonnegative, and that those of `Y` have a common integrable bound. Then `X r = 0` almost surely on
the event that `Y` vanishes up to time `r`. -/
private theorem ae_eq_zero_of_integral_stoppedProcess_eq [IsFiniteMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} {b : Ω → ℝ} (hb : Integrable b P) (hYa : StronglyAdapted 𝓕 Y)
    (hY0 : ∀ ω, ∀ s ≤ q, Y s ω = 0) (hYc : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (h : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ → (range τ).Countable → (∀ ω, q < τ ω) →
      Integrable (stoppedProcess X τ r) P ∧ 0 ≤ᵐ[P] stoppedProcess X τ r ∧
      Integrable (stoppedProcess Y τ r) P ∧ (∀ᵐ ω ∂P, ‖stoppedProcess Y τ r ω‖ ≤ b ω) ∧
      ∫ ω, stoppedProcess X τ r ω ∂P = ∫ ω, stoppedProcess Y τ r ω ∂P) :
    ∀ᵐ ω ∂P, (∀ s ≤ r, Y s ω = 0) → X r ω = 0 := by
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := Nat.one_div_pos_of_nat
  -- sampling times in a dense sequence containing the times isolated on the left
  obtain ⟨D, hDc, hD, hiso⟩ :=
    TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ℝ≥0ᵒᵈ
  obtain ⟨e, rfl⟩ := hDc.exists_eq_range hD.nonempty
  let τ (k n : ℕ) : Ω → WithTop ℝ≥0 := sampledHit Y (Ioi (ε k)) ((Finset.range n).image e)
  have hτ {ω : Ω} {t : ℝ≥0} (ht : ∀ s ≤ t, Y s ω = 0) (k n : ℕ) : t < τ k n ω :=
    lt_sampledHit_iff.2 fun s _ hs ↦ notMem_Ioi.2 ((ht s hs).trans_le (hε k).le)
  have key (k n : ℕ) := h (τ k n) (hYa.adapted.isStoppingTime_sampledHit measurableSet_Ioi _)
    (finite_range_sampledHit _ _ _).countable fun ω ↦ hτ (hY0 ω) k n
  -- dominated convergence for the overshoot `max Y (2 ε)` gives times with small expectation of `X`
  have hsmall (k : ℕ) :
      ∃ n, ∫ ω, stoppedProcess X (τ k n) r ω ∂P < P.real univ * (2 * ε k) + ε k := by
    have hlim : Tendsto (fun n ↦ ∫ ω, max (stoppedProcess Y (τ k n) r ω) (2 * ε k) ∂P) atTop
        (𝓝 (∫ _, 2 * ε k ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ b ω + 2 * ε k)
        (fun n ↦ ((key k n).2.2.1.sup (integrable_const _)).aestronglyMeasurable)
        (hb.add (integrable_const _)) (fun n ↦ ?_) ?_
      · filter_upwards [(key k n).2.2.2.1] with ω hω
        have := hε k
        rw [Real.norm_eq_abs, abs_le] at hω ⊢
        exact ⟨by linarith [le_max_right (stoppedProcess Y (τ k n) r ω) (2 * ε k)],
          max_le (by linarith) (by linarith)⟩
      · filter_upwards [hYc] with ω hω
        refine tendsto_const_nhds.congr' ((DenseRange.eventually_forall_stoppedProcess_sampledHit_le
          (ι := ℝ≥0) hD hiso hω ((hY0 ω ⊥ bot_le).trans_le ?_) (lt_two_mul_self (hε k))).mono
            fun n hn ↦ (max_eq_right (hn r)).symm)
        exact (mul_pos two_pos (hε k)).le
    rw [integral_const, smul_eq_mul] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (lt_add_of_pos_right _ (hε k))).exists
    exact ⟨n, ((key k n).2.2.2.2.trans_le (TauCeti.MeasureTheory.integral_le_integral_max
      (key k n).2.2.1 (integrable_const _))).trans_lt hn⟩
  choose n hn using hsmall
  have hε0 : Tendsto (fun k ↦ P.real univ * (2 * ε k) + ε k) atTop (𝓝 0) := by
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [ε] using ((hlim.const_mul 2).const_mul (P.real univ)).add hlim
  filter_upwards [ae_liminf_ofReal_eq_zero_of_frequently_integral_lt (l := atTop)
    (F := fun k ↦ stoppedProcess X (τ k (n k)) r) (.of_forall fun k ↦ (key k _).1)
    (.of_forall fun k ↦ (key k _).2.1) fun δ hδ ↦ ((hε0.eventually_lt_const hδ).mono
      fun k hk ↦ (hn k).trans hk).frequently, (key 0 0).2.1] with ω hω h0 hY
  -- where `Y = 0` up to `r`, no sampled hit occurs by time `r`
  have hX (k n : ℕ) : stoppedProcess X (τ k n) r ω = X r ω := stoppedProcess_eq_of_le (hτ hY k n).le
  simp only [hX, liminf_const, ENNReal.ofReal_eq_zero] at hω
  exact hω.antisymm (hX 0 0 ▸ h0)

variable [IsFiniteMeasure P] [NormedAddCommGroup E]

section Bounded

variable {Z : ℝ≥0 → Ω → E} {V : ℝ≥0 → Ω → ℝ} {C : ℝ}

/-- If `Z` is a bounded martingale and `‖Z‖² - V` is a martingale, then `V` is integrable at every
time. -/
private theorem integrable_of_bounded [NormedSpace ℝ E] [CompleteSpace E]
    (hZ : Martingale Z 𝓕 P)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω‖ ≤ C) (hN : Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕 P)
    (t : ℝ≥0) : Integrable (V t) P :=
  ((MemLp.of_bound (hZ.integrable t).aestronglyMeasurable C
    (hC.mono fun _ h ↦ h t)).norm.integrable_sq.sub (hN.integrable t)).congr
      (.of_forall fun _ ↦ sub_sub_cancel _ _)

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Let `Z` be a bounded martingale such that `‖Z‖² - V` is a martingale. After a time `q`, and
stopped at a stopping time `τ > q` with countable range, the squared increment of `Z` and the
increment of `V` have the same expectation. -/
private theorem integral_stoppedProcess_norm_sub_sq (hZ : Martingale Z 𝓕 P)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω‖ ≤ C) (hN : Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕 P)
    (hqr : q ≤ r) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hcτ : (range τ).Countable)
    (hq : ∀ ω, q < τ ω) :
    Integrable (stoppedProcess (fun t ω ↦ ‖Z (max t q) ω - Z q ω‖ ^ 2) τ r) P ∧
    Integrable (stoppedProcess (fun t ω ↦ V (max t q) ω - V q ω) τ r) P ∧
    ∫ ω, stoppedProcess (fun t ω ↦ ‖Z (max t q) ω - Z q ω‖ ^ 2) τ r ω ∂P =
      ∫ ω, stoppedProcess (fun t ω ↦ V (max t q) ω - V q ω) τ r ω ∂P := by
  have hle (ω : Ω) : q ≤ (min (r : WithTop ℝ≥0) (τ ω)).untopA :=
    (WithTop.le_untopA_iff (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))).2
      (le_min (WithTop.coe_le_coe.2 hqr) (hq ω).le)
  have eZ : stoppedProcess (fun t ω ↦ ‖Z (max t q) ω - Z q ω‖ ^ 2) τ r =
      fun ω ↦ ‖stoppedProcess Z τ r ω - Z q ω‖ ^ 2 := by
    ext ω
    simp only [stoppedProcess, max_eq_left (hle ω)]
  have eV : stoppedProcess (fun t ω ↦ V (max t q) ω - V q ω) τ r =
      fun ω ↦ stoppedProcess V τ r ω - V q ω := by
    ext ω
    simp only [stoppedProcess, max_eq_left (hle ω)]
  have hZτ := hZ.stoppedProcess_of_countable_range hτ hcτ
  have hNτ := hN.stoppedProcess_of_countable_range hτ hcτ
  have hLp : MemLp (stoppedProcess Z τ r) 2 P :=
    .of_bound (hZτ.integrable r).aestronglyMeasurable C (hC.mono fun _ h ↦ h _)
  have hLq : MemLp (Z q) 2 P :=
    .of_bound (hZ.integrable q).aestronglyMeasurable C (hC.mono fun _ h ↦ h _)
  have hVr : Integrable (stoppedProcess V τ r) P :=
    integrable_of_bounded hZτ (hC.mono fun _ h _ ↦ h _) hNτ r
  have hVq := integrable_of_bounded hZ hC hN q
  have h1 := hZτ.integral_norm_sq_eq_add hqr hLp
  have hZq : stoppedProcess Z τ q = Z q := funext fun ω ↦ stoppedProcess_eq_of_le (hq ω).le
  rw [hZq] at h1
  have h2 : ∫ ω, (‖stoppedProcess Z τ r ω‖ ^ 2 - stoppedProcess V τ r ω) ∂P =
      ∫ ω, (‖Z q ω‖ ^ 2 - V q ω) ∂P := by
    have := (hNτ.setIntegral_eq hqr MeasurableSet.univ).symm
    rw [setIntegral_univ, setIntegral_univ] at this
    exact this.trans (integral_congr_ae (.of_forall fun ω ↦ stoppedProcess_eq_of_le (hq ω).le))
  rw [integral_sub hLp.norm.integrable_sq hVr, integral_sub hLq.norm.integrable_sq hVq] at h2
  rw [eZ, eV]
  refine ⟨(hLp.sub hLq).norm.integrable_sq, hVr.sub hVq, ?_⟩
  rw [integral_sub hVr hVq]
  linarith

/-- Let `Z` be a bounded martingale and `V` a continuous nondecreasing process such that `‖Z‖² - V`
is a martingale. For fixed `q ≤ r`, almost surely `V q = V r` implies `Z q = Z r`. -/
private theorem ae_apply_eq_of_apply_eq_of_bounded (hZ : Martingale Z 𝓕 P)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω‖ ≤ C) (hN : Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕 P)
    (hV : ∀ᵐ ω ∂P, Monotone (V · ω) ∧ Continuous (V · ω)) (hqr : q ≤ r) :
    ∀ᵐ ω ∂P, V q ω = V r ω → Z q ω = Z r ω := by
  have hVa : StronglyAdapted 𝓕 V := fun t ↦ by
    simpa [Pi.sub_def] using
      ((hZ.stronglyMeasurable t).norm.pow 2).sub (hN.stronglyMeasurable t)
  have h := ae_eq_zero_of_integral_stoppedProcess_eq (q := q) (r := r)
    (X := fun t ω ↦ ‖Z (max t q) ω - Z q ω‖ ^ 2) (Y := fun t ω ↦ V (max t q) ω - V q ω)
    ((integrable_of_bounded hZ hC hN r).sub (integrable_of_bounded hZ hC hN q))
    (hVa.max_sub q)
    (fun ω s hs ↦ by simp [max_eq_right hs])
    (hV.mono fun ω hω ↦ (hω.2.comp (continuous_id.max continuous_const)).sub continuous_const)
    fun τ hτ hcτ hq ↦ by
      obtain ⟨h1, h2, h3⟩ := integral_stoppedProcess_norm_sub_sq hZ hC hN hqr hτ hcτ hq
      refine ⟨h1, .of_forall fun ω ↦ sq_nonneg _, h2, ?_, h3⟩
      filter_upwards [hV] with ω hω
      refine (Real.norm_of_nonneg (sub_nonneg.2 (hω.1 (le_max_right _ _)))).trans_le
        (sub_le_sub_right (hω.1 (max_le (WithTop.untopA_le (min_le_left _ _)) hqr)) _)
  filter_upwards [h, hV] with ω hω hVω hqrω
  have h0 := hω fun s hs ↦ sub_eq_zero.2 <|
    hVω.1.eq_of_ge_of_le hqrω (le_max_right _ _) (max_le hs hqr)
  rw [max_eq_left hqr, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  exact h0.symm

/-- Let `Z` be a bounded continuous martingale and `V` a nondecreasing process such that
`‖Z‖² - V` is a martingale. For fixed `q ≤ r`, almost surely `V q = V r` if `Z` is constant on
`[q, r]`. -/
private theorem ae_apply_eq_of_forall_apply_eq_of_bounded (hZ : Martingale Z 𝓕 P)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω‖ ≤ C) (hN : Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕 P)
    (hZc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (hV : ∀ᵐ ω ∂P, Monotone (V · ω)) (hqr : q ≤ r) :
    ∀ᵐ ω ∂P, (∀ u ∈ Icc q r, Z u ω = Z q ω) → V q ω = V r ω := by
  have h := ae_eq_zero_of_integral_stoppedProcess_eq (q := q) (r := r)
    (X := fun t ω ↦ V (max t q) ω - V q ω) (Y := fun t ω ↦ ‖Z (max t q) ω - Z q ω‖ ^ 2)
    (integrable_const ((2 * C) ^ 2))
    (fun t ↦ (hZ.stronglyAdapted.max_sub q t).norm.pow 2)
    (fun ω s hs ↦ by simp [max_eq_right hs])
    (hZc.mono fun ω hω ↦
      ((hω.comp (continuous_id.max continuous_const)).sub continuous_const).norm.pow 2)
    fun τ hτ hcτ hq ↦ by
      obtain ⟨h1, h2, h3⟩ := integral_stoppedProcess_norm_sub_sq hZ hC hN hqr hτ hcτ hq
      refine ⟨h2, ?_, h1, ?_, h3.symm⟩
      · filter_upwards [hV] with ω hω using sub_nonneg.2 (hω (le_max_right _ _))
      · filter_upwards [hC] with ω hω
        refine (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        exact (norm_sub_le_of_le (hω _) (hω q)).trans_eq (two_mul C).symm
  filter_upwards [h] with ω hω hqrω
  have h0 := hω fun s hs ↦ by simp [hqrω _ ⟨le_max_right s q, max_le hs hqr⟩]
  rw [max_eq_left hqr, sub_eq_zero] at h0
  exact h0.symm

/-- A bounded continuous martingale `Z` and a continuous nondecreasing process `V` such that
`‖Z‖² - V` is a martingale have the same intervals of constancy, almost surely. -/
private theorem ae_forall_apply_eq_iff_of_bounded (hZ : Martingale Z 𝓕 P)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω‖ ≤ C) (hN : Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - V t ω) 𝓕 P)
    (hZc : ∀ᵐ ω ∂P, Continuous (Z · ω))
    (hV : ∀ᵐ ω ∂P, Monotone (V · ω) ∧ Continuous (V · ω)) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → (V s ω = V t ω ↔ ∀ u ∈ Icc s t, Z u ω = Z s ω) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have key : ∀ᵐ ω ∂P, ∀ q ∈ D, ∀ r ∈ D, q ≤ r → (V q ω = V r ω → Z q ω = Z r ω) ∧
      ((∀ u ∈ Icc q r, Z u ω = Z q ω) → V q ω = V r ω) := by
    refine (ae_ball_iff hDc).2 fun q _ ↦ (ae_ball_iff hDc).2 fun r _ ↦ ?_
    by_cases hqr : q ≤ r
    · filter_upwards [ae_apply_eq_of_apply_eq_of_bounded hZ hC hN hV hqr,
        ae_apply_eq_of_forall_apply_eq_of_bounded hZ hC hN hZc (hV.mono fun _ h ↦ h.1) hqr]
        with ω h1 h2 _ using ⟨h1, h2⟩
    · exact .of_forall fun ω h ↦ absurd h hqr
  filter_upwards [key, hZc, hV] with ω hω hZω hVω s t hst
  constructor
  · intro h
    refine fun u hu ↦ hD.apply_eq_of_mem_Icc hZω.continuousOn (fun q hq r hr hsq hqr hrt ↦
      (hω q hq r hr hqr).1 ?_) hu
    exact (hVω.1 hqr).antisymm ((hVω.1 hrt.le).trans (h.ge.trans (hVω.1 hsq.le)))
  · intro h
    refine (hD.apply_eq_of_mem_Icc hVω.2.continuousOn (fun q hq r hr hsq hqr hrt ↦
      (hω q hq r hr hqr).2 fun u hu ↦ ?_) ⟨hst, le_rfl⟩).symm
    rw [h u ⟨hsq.le.trans hu.1, hu.2.trans hrt.le⟩, h q ⟨hsq.le, hqr.trans hrt.le⟩]

end Bounded

/-- Let `M` be a continuous local martingale and `A` a continuous process such that `‖M‖² - A` is a
local martingale. If `M` and `‖M‖² - A` are strongly progressive, they have a common localizing
sequence, along which the stopped processes are a bounded martingale and a process compensating its
squared norm to a martingale. -/
private theorem exists_isLocalizingSequence_stages [NormedSpace ℝ E] [CompleteSpace E]
    {M : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → ℝ} (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hMp : IsStronglyProgressive 𝓕 M)
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hMAp : IsStronglyProgressive 𝓕 fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) :
    ∃ κ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 κ P ∧ ∀ n,
      Martingale (stopIndicator (κ n) M) 𝓕 P ∧
      Martingale (fun t ω ↦ ‖stopIndicator (κ n) M t ω‖ ^ 2 - stopIndicator (κ n) A t ω) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ‖stopIndicator (κ n) M t ω‖ ≤ 2 * (n : ℝ) + 1 := by
  obtain ⟨ρ, hρ, -, hρb⟩ := hM.exists_isLocalizingSequence_bounded_martingale hMc
    (.of_forall fun _ _ _ h ↦ absurd h not_covBy_of_denselyOrdered)
  replace hM := (hMp.locally_iff_locally_isStronglyProgressive_ae_continuous hMc _).1 hM
  replace hMA := (hMAp.locally_iff_locally_isStronglyProgressive_ae_continuous
    (by filter_upwards [hMc, hAc] with ω h1 h2 using (h1.norm.pow 2).sub h2) _).1 hMA
  let κ : ℕ → Ω → WithTop ℝ≥0 := min (min hM.localSeq hMA.localSeq) ρ
  have hκ : IsLocalizingSequence 𝓕 κ P :=
    (hM.isLocalizingSequence_localSeq.min hMA.isLocalizingSequence_localSeq).min hρ
  refine ⟨κ, hκ, fun n ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (𝓕.isStable_martingale_isStronglyProgressive_ae_continuous.stopIndicator_of_le
      (hκ.isStoppingTime n) (fun _ ↦ (min_le_left _ _).trans (min_le_left _ _))
      (hM.stopIndicator_localSeq n)).1
  · have := (𝓕.isStable_martingale_isStronglyProgressive_ae_continuous.stopIndicator_of_le
      (hκ.isStoppingTime n) (fun _ ↦ (min_le_left _ _).trans (min_le_right _ _))
      (hMA.stopIndicator_localSeq n)).1
    rwa [stopIndicator_comp₂ _ M A (fun x a ↦ ‖x‖ ^ 2 - a) (by simp)] at this
  · exact (isStable_ae_path (p := fun f : ℝ≥0 → E ↦ ∀ t, ‖f t‖ ≤ 2 * (n : ℝ) + 1)
      (fun t ↦ by simp only [Pi.zero_apply, norm_zero]; positivity)
      fun f u _ hf t ↦ hf _).stopIndicator_of_le (hκ.isStoppingTime n)
        (fun _ ↦ min_le_right _ _) (hρb.mono fun ω hω t ↦ (hω n t).2)

/-- **A continuous local martingale and its quadratic variation have the same intervals of
constancy.** Let `M` be a local martingale with values in a real Hilbert space and almost surely
continuous paths, and let `A` have almost surely continuous nondecreasing paths, with `‖M‖² - A` a
local martingale. Then almost surely, for all `s ≤ t` simultaneously, `A s = A t` if and only if
`M` is constant on `[s, t]`. The filtration need not be right-continuous or complete. -/
theorem Locally.ae_forall_apply_eq_iff_forall_mem_Icc [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → ℝ} (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hA : ∀ᵐ ω ∂P, Monotone (A · ω) ∧ Continuous (A · ω)) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → (A s ω = A t ω ↔ ∀ u ∈ Icc s t, M u ω = M s ω) := by
  -- replace `M` and `‖M‖² - A` by predictable versions
  wlog hp : IsStronglyProgressive 𝓕 M ∧ IsStronglyProgressive 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω)
    generalizing M A
  · obtain ⟨M', hM'p, hM'M, hM'⟩ :=
      hM.exists_isStronglyPredictable_indist_locally_martingale_of_ae_isLeftContinuous_of_covBy
        (hMc.mono fun _ h ↦ h.isLeftContinuous)
        (.of_forall fun _ _ _ h ↦ absurd h not_covBy_of_denselyOrdered)
    obtain ⟨N, hNp, hNM, hN⟩ :=
      hMA.exists_isStronglyPredictable_indist_locally_martingale_of_ae_isLeftContinuous_of_covBy
        (by filter_upwards [hMc, hA] with ω h1 h2 using ((h1.norm.pow 2).sub h2.2).isLeftContinuous)
        (.of_forall fun _ _ _ h ↦ absurd h not_covBy_of_denselyOrdered)
    have hN' : (fun t ω ↦ ‖M' t ω‖ ^ 2 - (‖M' t ω‖ ^ 2 - N t ω)) = N := by
      simp only [sub_sub_cancel]
    have hM'c : ∀ᵐ ω ∂P, Continuous (M' · ω) := by
      filter_upwards [hM'M, hMc] with ω h1 h2
      simpa only [h1] using h2
    have hA' : ∀ᵐ ω ∂P, Monotone (fun t ↦ ‖M' t ω‖ ^ 2 - N t ω) ∧
        Continuous (fun t ↦ ‖M' t ω‖ ^ 2 - N t ω) := by
      filter_upwards [hM'M, hNM, hA] with ω h1 h2 h3
      simpa only [h1, h2, sub_sub_cancel] using h3
    filter_upwards [hM'M, hNM, this hM' hM'c (hN'.symm ▸ hN) hA'
      ⟨hM'p.isStronglyProgressive, hN'.symm ▸ hNp.isStronglyProgressive⟩] with ω h1 h2 h
    simpa only [h1, h2, sub_sub_cancel] using h
  obtain ⟨κ, hκ, hstage⟩ :=
    exists_isLocalizingSequence_stages hM hMc hp.1 hMA (hA.mono fun _ h ↦ h.2) hp.2
  have hZc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (stopIndicator (κ n) M · ω) :=
    isStable_iff_stopIndicator.1 (𝓕.isStable_ae_continuous P) M hMc _ (hκ.isStoppingTime n)
  have hV (n : ℕ) : ∀ᵐ ω ∂P, Monotone (stopIndicator (κ n) A · ω) ∧
      Continuous (stopIndicator (κ n) A · ω) := by
    filter_upwards [hA, isStable_iff_stopIndicator.1 (𝓕.isStable_ae_continuous P) A
      (hA.mono fun _ h ↦ h.2) _ (hκ.isStoppingTime n)] with ω hω hc using ⟨hω.1.stopIndicator, hc⟩
  have key := ae_all_iff.2 fun n ↦
    ae_forall_apply_eq_iff_of_bounded (hstage n).1 (hstage n).2.2 (hstage n).2.1 (hZc n) (hV n)
  filter_upwards [key, hκ.ae_eventually_eqOn_stopIndicator (X := A),
    hκ.ae_eventually_eqOn_stopIndicator (X := M)] with ω hω hωA hωM s t hst
  obtain ⟨n, hAn, hMn⟩ := ((hωA t).and (hωM t)).exists
  have h := hω n s t hst
  simp only [EqOn, mem_Iic] at hAn hMn
  rw [hAn hst, hAn le_rfl] at h
  exact h.trans (forall₂_congr fun u hu ↦ by rw [hMn hu.2, hMn hst])

end ProbabilityTheory
