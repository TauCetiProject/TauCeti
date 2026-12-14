/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Process.Stopping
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

We use `MeasureTheory.stoppedProcess_succ_sub_stoppedProcess` to isolate the steps taken
before stopping and `MeasureTheory.lintegral_enat_eq_tsum` to count them in expectation.
-/

public section

open scoped ENNReal

namespace MeasureTheory.IsStoppingTime

-- The stopping API uses WithTop ℕ. Its WithTop.some agrees with the natural cast into ℕ∞
-- by ENat.some_eq_natCast, so the same time comparisons apply to stoppedProcess.
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m} {τ : Ω → ℕ∞} {A : Set Ω}

private theorem stoppedProcess_sub_succ {E : Type*} [AddGroup E] (X : ℕ → Ω → E)
    (τ : Ω → WithTop ℕ) (t : ℕ) :
    stoppedProcess X τ t - stoppedProcess X τ (t + 1) =
      {ω | WithTop.some t < τ ω}.indicator (X t - X (t + 1)) := by
  rw [← neg_sub, ← Order.succ_eq_add_one t, stoppedProcess_succ_sub_stoppedProcess X τ t,
    ← Set.indicator_neg', neg_sub]

/-- The integral of the stopped process's decrease over an event known at time `t` equals
the integral of the one-step drift over the part of that event where the process is still
running. -/
theorem setIntegral_stoppedProcess_sub_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : ℕ → Ω → E} (hτ : IsStoppingTime ℱ τ)
    {t : ℕ} [SigmaFinite (μ.trim (ℱ.le t))]
    (ht : Integrable (X t) μ) (hs : Integrable (X (t + 1)) μ)
    (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, (stoppedProcess X τ t - stoppedProcess X τ (t + 1)) ω ∂μ =
      ∫ ω in A ∩ {ω | (t : ℕ∞) < τ ω}, (X t ω - μ[X (t + 1) | ℱ t] ω) ∂μ := by
  rw [stoppedProcess_sub_succ X τ t, setIntegral_indicator (ℱ.le t _ (hτ.measurableSet_gt t)),
    integral_sub' ht.integrableOn hs.integrableOn]
  rw [integral_sub ht.integrableOn integrable_condExp.integrableOn]
  exact congrArg (_ - ·) (setIntegral_condExp (ℱ.le t) hs (hA.inter (hτ.measurableSet_gt t))).symm

variable [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {δ : ℝ}

private theorem setIntegral_le_of_le_before (hτ : IsStoppingTime ℱ τ) {t : ℕ} {c : ℝ}
    {f : Ω → ℝ} (hA : MeasurableSet A) (hf : IntegrableOn f (A ∩ {ω | (t : ℕ∞) < τ ω}) μ)
    (hle : ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω → f ω ≤ c) :
    ∫ ω in A ∩ {ω | (t : ℕ∞) < τ ω}, f ω ∂μ ≤ (μ.restrict A).real {ω | (t : ℕ∞) < τ ω} * c := by
  rw [measureReal_restrict_apply' hA, Set.inter_comm _ A, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on_ae hf (integrable_const c).integrableOn
    (hA.inter (ℱ.le t _ (hτ.measurableSet_gt t))) ?_
  filter_upwards [hle] with ω hω hmem using hω hmem.2

private theorem setIntegral_stoppedProcess_sub_succ_le (hτ : IsStoppingTime ℱ τ) {t : ℕ}
    (ht : Integrable (X t) μ) (hs : Integrable (X (t + 1)) μ)
    (hdrift : ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω → X t ω - δ ≤ μ[X (t + 1) | ℱ t] ω)
    (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, (stoppedProcess X τ t - stoppedProcess X τ (t + 1)) ω ∂μ ≤
      (μ.restrict A).real {ω | (t : ℕ∞) < τ ω} * δ := by
  rw [hτ.setIntegral_stoppedProcess_sub_succ ht hs hA]
  refine hτ.setIntegral_le_of_le_before (ℱ.le t _ hA) (ht.sub integrable_condExp).integrableOn ?_
  filter_upwards [hdrift] with ω hω hlt using sub_le_comm.mp (hω hlt)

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
      neg_sub_neg, neg_sub] using
      hτ.setIntegral_stoppedProcess_sub_succ_le (X := -X) (hint t).neg (hint _).neg hneg
        (ℱ.mono (Nat.zero_le t) _ hA)
  rw [lintegral_enat_eq_tsum _ (f := τ) (fun t ↦ ℱ.le t _ (hτ.measurableSet_gt t)),
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ ?_
  have hinit := hpos ⊥
  rw [stoppedProcess_bot X τ, Nat.bot_eq_zero] at hinit
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
    (div_nonneg hinit hδ.le), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    le_div_iff₀ hδ, Finset.sum_mul]
  refine (Finset.sum_le_sum fun t _ ↦ hstep t).trans ?_
  rw [Finset.sum_range_sub' (fun t ↦ ∫ ω in A, stoppedProcess X τ t ω ∂μ),
    ← Nat.bot_eq_zero, stoppedProcess_bot X τ, Nat.bot_eq_zero]
  exact sub_le_self _ (hpos n)

/-- If the conditional expected step length is at most `c` before stopping, the integral of
the stopped step length over an event known at time `t` is at most `c` times the mass
of the paths still running there. -/
theorem setIntegral_norm_stoppedProcess_sub_succ_le {E : Type*} [NormedAddCommGroup E]
    {Y : ℕ → Ω → E} (hτ : IsStoppingTime ℱ τ) {t : ℕ} {c : ℝ}
    (hint : Integrable (fun ω ↦ ‖Y (t + 1) ω - Y t ω‖) μ)
    (hstep : ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω →
      μ[fun ω' ↦ ‖Y (t + 1) ω' - Y t ω'‖ | ℱ t] ω ≤ c)
    (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, ‖(stoppedProcess Y τ t - stoppedProcess Y τ (t + 1)) ω‖ ∂μ ≤
      (μ.restrict A).real {ω | (t : ℕ∞) < τ ω} * c := by
  have hm := hA.inter (hτ.measurableSet_gt t)
  rw [stoppedProcess_sub_succ Y τ t]
  simp only [norm_indicator_eq_indicator_norm, Pi.sub_apply, norm_sub_rev (Y t _)]
  rw [setIntegral_indicator (ℱ.le t _ (hτ.measurableSet_gt t)),
    ← setIntegral_condExp (ℱ.le t) hint hm]
  exact hτ.setIntegral_le_of_le_before (ℱ.le t _ hA) integrable_condExp.integrableOn hstep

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
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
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
      (by simpa only [Real.norm_eq_abs] using hstep t) (ℱ.mono (Nat.zero_le t) _ hA)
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
      stoppedProcess_eq_of_le (i := n) hn.le, ← Nat.bot_eq_zero, stoppedProcess_bot X τ]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (hstopω n hn.symm))
  have hi := TauCeti.integrable_of_hasSum_of_summable_integral_norm hD hnorm
    (hpath.mono fun _ h ↦ h.1.hasSum)
  refine (integral_mono_ae (hint 0).restrict hi (hpath.mono fun _ h ↦ h.2)).trans ?_
  refine hasSum_le ?_ (hasSum_integral_of_summable_integral_norm hD hnorm) (hs.hasSum.mul_right δ)
  intro t
  exact hτ.setIntegral_stoppedProcess_sub_succ_le (hint t) (hint _) (hdrift t)
    (ℱ.mono (Nat.zero_le t) _ hA)

end MeasureTheory.IsStoppingTime
