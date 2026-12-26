/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stopping.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Additive drift and the mean of a stopping time

For an adapted real process with conditional expected decrease at least `δ > 0` per step,
the initial mean divided by `δ` bounds the mean stopping time from above if the process
stays nonnegative through the stopping step. The reverse drift inequality gives a lower
bound if the potential ends nonpositive and the conditional expected absolute step is bounded.

These are versions of T. Kötzing and M. S. Krejca, *First-hitting times under additive drift*
(arXiv:1805.09415v1), Theorems 5 and 7, for arbitrary discrete stopping times. Integrating
over any event known at time zero gives bounds conditional on the initial information.
The drift assumptions compare the conditional expectation of the next value directly with
the current value, so adaptedness of the potential is unnecessary. Throughout, drift means
`X t - μ[X (t + 1) | ℱ t]`. For an adapted process this is the conditional expected decrease.

We use `MeasureTheory.stoppedProcess_sub_stoppedProcess_succ` to isolate the steps taken
before stopping and `MeasureTheory.lintegral_enat_eq_tsum` to count them in expectation.
-/

public section

open scoped ENNReal

namespace MeasureTheory.IsStoppingTime

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {A : Set Ω}

section OneStep

variable {ι : Type*} [LinearOrder ι] [SuccOrder ι] [Nonempty ι]
  {ℱ : Filtration ι m} {τ : Ω → WithTop ι}

/-- The integral of the stopped process's decrease over an event known at time `t` equals
the integral of the one-step drift over the part of that event where the process is still
running. -/
theorem setIntegral_stoppedProcess_sub_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E} (hτ : IsStoppingTime ℱ τ)
    {t : ι} [SigmaFinite (μ.trim (ℱ.le t))]
    (ht : IntegrableOn (X t) (A ∩ {ω | (t : WithTop ι) < τ ω}) μ)
    (hs : Integrable (X (Order.succ t)) μ)
    (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, (stoppedProcess X τ t - stoppedProcess X τ (Order.succ t)) ω ∂μ =
      ∫ ω in A ∩ {ω | (t : WithTop ι) < τ ω}, (X t ω - μ[X (Order.succ t) | ℱ t] ω) ∂μ := by
  rw [stoppedProcess_sub_stoppedProcess_succ X τ t,
    setIntegral_indicator (ℱ.le t _ (hτ.measurableSet_gt t)),
    integral_sub' ht hs.integrableOn]
  rw [integral_sub ht integrable_condExp.integrableOn]
  exact congrArg (_ - ·) (setIntegral_condExp (ℱ.le t) hs (hA.inter (hτ.measurableSet_gt t))).symm

private theorem setIntegral_stoppedProcess_sub_succ_le
    {X : ι → Ω → ℝ} {δ : ℝ} (hτ : IsStoppingTime ℱ τ) {t : ι}
    [SigmaFinite (μ.trim (ℱ.le t))]
    (ht : IntegrableOn (X t) (A ∩ {ω | (t : WithTop ι) < τ ω}) μ)
    (hs : Integrable (X (Order.succ t)) μ)
    (hdrift : ∀ᵐ ω ∂μ, (t : WithTop ι) < τ ω → X t ω - δ ≤ μ[X (Order.succ t) | ℱ t] ω)
    (hA : MeasurableSet[ℱ t] A) (hfin : μ (A ∩ {ω | (t : WithTop ι) < τ ω}) ≠ ∞) :
    ∫ ω in A, (stoppedProcess X τ t - stoppedProcess X τ (Order.succ t)) ω ∂μ ≤
      (μ.restrict A).real {ω | (t : WithTop ι) < τ ω} * δ := by
  rw [hτ.setIntegral_stoppedProcess_sub_succ ht hs hA]
  refine (ht.sub integrable_condExp.integrableOn).setIntegral_inter_le_of_ae_le_const
    (ℱ.le t _ (hτ.measurableSet_gt t)) hfin ?_
  filter_upwards [hdrift] with ω hω hlt using sub_le_comm.mp (hω hlt)

/-- If the conditional expected step length is at most `c` before stopping, the integral of
the stopped step length over an event known at time `t` is at most `c` times the mass
of the paths still running there, provided this mass is finite. -/
theorem setIntegral_norm_stoppedProcess_sub_succ_le {E : Type*} [SeminormedAddGroup E]
    {Y : ι → Ω → E} (hτ : IsStoppingTime ℱ τ) {t : ι} {c : ℝ}
    [SigmaFinite (μ.trim (ℱ.le t))]
    (hint : Integrable (fun ω ↦ ‖Y (Order.succ t) ω - Y t ω‖) μ)
    (hstep : ∀ᵐ ω ∂μ, (t : WithTop ι) < τ ω →
      μ[fun ω' ↦ ‖Y (Order.succ t) ω' - Y t ω'‖ | ℱ t] ω ≤ c)
    (hA : MeasurableSet[ℱ t] A) (hfin : μ (A ∩ {ω | (t : WithTop ι) < τ ω}) ≠ ∞) :
    ∫ ω in A, ‖(stoppedProcess Y τ t - stoppedProcess Y τ (Order.succ t)) ω‖ ∂μ ≤
      (μ.restrict A).real {ω | (t : WithTop ι) < τ ω} * c := by
  have hm := hA.inter (hτ.measurableSet_gt t)
  rw [stoppedProcess_sub_stoppedProcess_succ Y τ t]
  simp only [norm_indicator_eq_indicator_norm, Pi.sub_apply, norm_sub_rev (Y t _)]
  rw [setIntegral_indicator (ℱ.le t _ (hτ.measurableSet_gt t)),
    ← setIntegral_condExp (ℱ.le t) hint hm]
  exact IntegrableOn.setIntegral_inter_le_of_ae_le_const integrable_condExp.integrableOn
    (ℱ.le t _ (hτ.measurableSet_gt t)) hfin hstep

end OneStep

-- Specializing the one-step estimates uses the definitional equality of ℕ∞ and WithTop ℕ.
-- The two simpa using! steps identify their orders and casts (see ENat.some_eq_natCast).
variable {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ] {τ : Ω → ℕ∞} {X : ℕ → Ω → ℝ} {δ : ℝ}

/-- **Additive drift upper bound.** If the potential is nonnegative up to and including
`τ` and has drift at least `δ > 0` before `τ`, the integral of `τ` over any event known
at time zero is at most the integral of `X 0` over the same event divided by `δ`. -/
theorem additiveDrift_upper (hτ : IsStoppingTime ℱ τ) (hint : ∀ t, Integrable (X t) μ)
    (hδ : 0 < δ) (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω → μ[X (t + 1) | ℱ t] ω ≤ X t ω - δ)
    (hA : MeasurableSet[ℱ 0] A) :
    ∫⁻ ω in A, ENat.toENNReal (τ ω) ∂μ ≤ ENNReal.ofReal ((∫ ω in A, X 0 ω ∂μ) / δ) := by
  have hY := integrable_stoppedProcess hτ hint
  have hpos (n : ℕ) : 0 ≤ ∫ ω in A, stoppedProcess X τ n ω ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hnonneg)] with ω hω
    exact stoppedProcess_mem (s := Set.Ici 0) hω n
  have hmass (t : ℕ) : μ {ω | (t : ℕ∞) < τ ω} ≠ ∞ := by
    have hi : Integrable (X t - μ[X (t + 1) | ℱ t]) μ := (hint t).sub integrable_condExp
    refine ne_top_of_le_ne_top (hi.measure_ge_lt_top hδ).ne (measure_mono_ae ?_)
    filter_upwards [hdrift t] with ω hω hlt using le_sub_comm.mp (hω hlt)
  have hstep (t : ℕ) :
      (μ.restrict A).real {ω | (t : ℕ∞) < τ ω} * δ ≤
        (∫ ω in A, stoppedProcess X τ t ω ∂μ) - ∫ ω in A, stoppedProcess X τ (t + 1) ω ∂μ := by
    -- Negating the potential reverses the drift bound.
    have hneg : ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω → (-X) t ω - -δ ≤ μ[(-X) (t + 1) | ℱ t] ω := by
      filter_upwards [hdrift t, condExp_neg (μ := μ) (X (t + 1)) (ℱ t)] with ω hω heq hlt
      simp only [Pi.neg_apply, heq]
      linarith [hω hlt]
    rw [← integral_sub' (hY t).integrableOn (hY (t + 1)).integrableOn,
      ← neg_le_neg_iff, ← integral_neg, ← mul_neg]
    simpa only [stoppedProcess_neg (u := X) (τ := τ), Pi.neg_apply, Pi.sub_apply,
      neg_sub_neg, neg_sub, Order.succ_eq_add_one] using!
      hτ.setIntegral_stoppedProcess_sub_succ_le (X := -X) (hint t).neg.integrableOn
        (hint _).neg hneg (ℱ.mono (Nat.zero_le t) _ hA)
        (ne_top_of_le_ne_top (hmass t) (measure_mono Set.inter_subset_right))
  rw [lintegral_enat_eq_tsum _ (f := τ) (fun t ↦ ℱ.le t _ (hτ.measurableSet_gt t)),
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ ?_
  have hinit := hpos 0
  rw [stoppedProcess_zero X τ] at hinit
  have hfin (t : ℕ) : μ.restrict A {ω | (t : ℕ∞) < τ ω} ≠ ∞ :=
    ne_top_of_le_ne_top (hmass t) (Measure.restrict_apply_le _ _)
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.mpr fun t _ ↦ hfin t)
    (div_nonneg hinit hδ.le), ENNReal.toReal_sum (fun t _ ↦ hfin t),
    le_div_iff₀ hδ, Finset.sum_mul]
  refine (Finset.sum_le_sum fun t _ ↦ hstep t).trans ?_
  rw [Finset.sum_range_sub' (fun t ↦ ∫ ω in A, stoppedProcess X τ t ω ∂μ),
    stoppedProcess_zero X τ]
  exact sub_le_self _ (hpos n)

/-- **Additive drift lower bound.** Suppose the potential is nonpositive when stopping
at any finite time. If before stopping its drift is at most `δ > 0` and its conditional
expected absolute step is bounded, the integral of `τ` over any event known at time zero
is at least the integral of `X 0` over the same event divided by `δ`. -/
theorem additiveDrift_lower (hτ : IsStoppingTime ℱ τ) (hint : ∀ t, Integrable (X t) μ)
    {c : ℝ} (hδ : 0 < δ) (hstop : ∀ᵐ ω ∂μ, ∀ t : ℕ, τ ω = t → X t ω ≤ 0)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω → X t ω - δ ≤ μ[X (t + 1) | ℱ t] ω)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω →
      μ[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c)
    (hA : MeasurableSet[ℱ 0] A) :
    ENNReal.ofReal ((∫ ω in A, X 0 ω ∂μ) / δ) ≤ ∫⁻ ω in A, ENat.toENNReal (τ ω) ∂μ := by
  by_cases hfin : (∫⁻ ω in A, ENat.toENNReal (τ ω) ∂μ) = ∞
  · exact hfin ▸ le_top
  have hlt := ae_lt_top ((measurable_of_countable (fun t : WithTop ℕ ↦
    ENat.toENNReal t)).comp hτ.measurable') hfin
  rw [ENNReal.ofReal_le_iff_le_toReal hfin, div_le_iff₀ hδ]
  have htail := lintegral_enat_eq_tsum (μ.restrict A) (f := τ)
    (fun t ↦ ℱ.le t _ (hτ.measurableSet_gt t))
  rw [htail] at hfin ⊢
  have hmass (t : ℕ) : μ (A ∩ {ω | (t : ℕ∞) < τ ω}) ≠ ∞ := by
    rw [Set.inter_comm, ← Measure.restrict_apply' (ℱ.le 0 _ hA)]
    exact ne_top_of_tsum_ne_top hfin t
  rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
  have hs := ENNReal.summable_toReal hfin
  let D (t : ℕ) := stoppedProcess X τ t - stoppedProcess X τ (t + 1)
  have hY := integrable_stoppedProcess hτ hint
  have hD (t : ℕ) : Integrable (D t) (μ.restrict A) :=
    ((hY t).sub (hY (t + 1))).restrict
  -- The absolute-step bound makes the series of decreases absolutely integrable.
  have hnorm : Summable fun t ↦ ∫ ω in A, ‖D t ω‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
      (hs.mul_right c)
    intro t
    exact hτ.setIntegral_norm_stoppedProcess_sub_succ_le ((hint (t + 1)).sub (hint t)).norm
      (by simpa only [Real.norm_eq_abs, Order.succ_eq_add_one] using! hstep t)
      (ℱ.mono (Nat.zero_le t) _ hA) (hmass t)
  -- On a path stopping at n the decreases telescope, with every later term zero.
  have hpath : ∀ᵐ ω ∂μ.restrict A, Summable (fun t ↦ D t ω) ∧ X 0 ω ≤ ∑' t, D t ω := by
    filter_upwards [hlt, ae_restrict_of_ae hstop] with ω hω hstopω
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ENat.toENNReal_lt_top.mp hω).ne
    have hz : ∀ t ∉ Finset.range n, D t ω = 0 := by
      intro t ht
      have ht' : τ ω ≤ (t : ℕ∞) := hn ▸ Nat.cast_le.mpr (by simpa using ht)
      have hs' := ht'.trans (Nat.cast_le.mpr (Nat.le_succ t))
      simp only [D, Pi.sub_apply, stoppedProcess_eq_of_ge (i := t) ht',
        stoppedProcess_eq_of_ge (i := t + 1) hs', sub_self]
    refine ⟨summable_of_ne_finset_zero hz, ?_⟩
    rw [tsum_eq_sum hz]
    simp only [D, Pi.sub_apply, Finset.sum_range_sub' (fun t ↦ stoppedProcess X τ t ω),
      stoppedProcess_eq_of_le (i := n) hn.le, stoppedProcess_zero X τ]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (hstopω n hn.symm))
  have hi := TauCeti.integrable_of_hasSum_of_summable_integral_norm hD hnorm
    (hpath.mono fun _ h ↦ h.1.hasSum)
  refine (integral_mono_ae (hint 0).restrict hi (hpath.mono fun _ h ↦ h.2)).trans ?_
  refine hasSum_le ?_ (hasSum_integral_of_summable_integral_norm hD hnorm) (hs.hasSum.mul_right δ)
  intro t
  exact hτ.setIntegral_stoppedProcess_sub_succ_le (hint t).integrableOn (hint _) (hdrift t)
    (ℱ.mono (Nat.zero_le t) _ hA) (hmass t)

end MeasureTheory.IsStoppingTime
