/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.Basic.ENNReal.Real
import TauCeti.Data.Set.Finite
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Optional sampling for submartingales at countable-range stopping times

Let `X` be a submartingale and let `σ` and `τ` be stopping times with countable range, `τ` almost
surely bounded. This file proves the optional sampling inequality `X_{σ ∧ τ} ≤ E[X_τ | ℱ_σ]` and
its consequences. The time index is an arbitrary linear order, possibly uncountable and without a
topology, the filtration is σ-finite, and nothing is assumed of the paths of `X`. In particular the
results apply to discrete-grid stopping times of continuous-time processes.
`TauCeti.Probability.Martingale.CountableStopping` contains the corresponding identities for
martingales.

For values in an ordered Banach space, the inequality needs only the integrability of `X_τ`.
For real submartingales this integrability is proved here, when `τ` is bounded below: on an index
with a least element it always holds.

## Main statements

Values in an ordered Banach space:

* `MeasureTheory.Submartingale.stoppedValue_min_ae_le_condExp_of_countable_range` and
  `MeasureTheory.Supermartingale.condExp_ae_le_stoppedValue_min_of_countable_range`: optional
  sampling, `X_{σ ∧ τ} ≤ E[X_τ | ℱ_σ]` for a submartingale and the reverse inequality for a
  supermartingale. The versions for the index `ℕ`, where `X_τ` is always integrable, are
  `MeasureTheory.Submartingale.stoppedValue_min_ae_le_condExp_nat` and
  `MeasureTheory.Supermartingale.condExp_ae_le_stoppedValue_min_nat`.
* `MeasureTheory.Submartingale.stoppedValue_ae_le_condExp_of_le_const_of_countable_range`:
  `X_τ ≤ E[X_T | ℱ_τ]` if `τ ≤ T`.
* `MeasureTheory.Submartingale.setIntegral_stoppedValue_le_of_countable_range` and
  `MeasureTheory.Submartingale.expected_stoppedValue_mono_of_countable_range`: integrals of `X`
  over an event known at `σ`, and expected values, do not decrease from `σ` to `τ ≥ σ`, if the
  stopped values are integrable.
* `MeasureTheory.Submartingale.integral_bot_le_integral_stoppedValue_of_mem_finset`:
  `E[X_⊥] ≤ E[X_τ]` if the index has a least element and `τ` takes values in a finite set.
* `MeasureTheory.Submartingale.stoppedProcess_of_countable_range_of_integrable`: the stopped process
  is a submartingale if it is integrable.

Values in a Banach lattice:

* `MeasureTheory.Submartingale.uniformIntegrable_stoppedValue_of_countable_range`: if `X` is bounded
  below by a function in `Lᵖ`, for instance if `X ≥ 0`, and if its values at the horizons `T k` are
  uniformly `Lᵖ` integrable, then so are its values at countable-range stopping times `τ k ≤ T k`.

Real values:

* `MeasureTheory.Submartingale.integrable_stoppedValue_of_countable_range` and
  `MeasureTheory.Submartingale.integral_abs_stoppedValue_le_of_countable_range`: if `r ≤ τ ≤ T`
  almost surely, then `X_τ` is integrable and `E|X_τ| ≤ 2 E[X_T⁺] - E[X_r]`.
* `MeasureTheory.Submartingale.lintegral_ofReal_stoppedValue_le_of_countable_range`:
  `E[X_τ⁺] ≤ E[X_T⁺]`, with a version over the events known at `τ`.
* `MeasureTheory.Submartingale.tendsto_eLpNorm_stoppedValue_of_countable_range`: for a finite
  measure and `X` bounded below by an integrable function, if the values of `X` converge almost
  surely along a sequence of countable-range stopping times bounded by `T`, then they converge in
  `L¹`.
* `MeasureTheory.Submartingale.stoppedProcess_of_countable_range` and
  `MeasureTheory.Submartingale.stopIndicator_of_countable_range`: on an index with a least element,
  the stopped process is a submartingale, also with the indicator of `{⊥ < τ}`
  (`MeasureTheory.stopIndicator`) that appears in `ProbabilityTheory.IsStable` and
  `ProbabilityTheory.Locally`.
* `MeasureTheory.Supermartingale.lintegral_ofReal_stoppedValue_le_of_countable_range`: on an index
  with a least element, `E[X_τ] ≤ E[X_⊥]` for a nonnegative supermartingale `X`.

## Implementation notes

The case of a constant time `σ` and of a time `τ` with finitely many values is an induction on the
set of values. A countable-range time `τ ≤ T` is approximated by times `ρ n` with finitely many
values, equal at each point to `τ` or to `T`
(`MeasureTheory.IsStoppingTime.exists_seq_mem_finset_of_countable_range`). If `X_τ` is integrable,
the values `X_{ρ n}` are dominated by `‖X_τ‖ + ‖X_T‖`, and the inequality passes to the limit. For
real submartingales, the integrability of `X_τ` follows from the bounds on `E|X_{ρ n}|` by Fatou's
lemma. The general case is obtained by restricting to the level sets of `σ`.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Chapter II.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.3.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι] [Nonempty ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [ClosedIciTopology E]
  {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} {τ σ : Ω → WithTop ι}

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [ClosedIciTopology E] in
/-- Optional sampling at a deterministic time `j` for a time which can only take one value
after `j`. -/
private theorem Submartingale.stoppedProcess_ae_le_condExp_of_eq (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) (hint : Integrable (stoppedValue X τ) μ)
    {j a : ι} (hja : j ≤ a) (ha : ∀ ω, j < τ ω → τ ω = a) :
    stoppedProcess X τ j ≤ᵐ[μ] μ[stoppedValue X τ | ℱ j] := by
  have hA : MeasurableSet[ℱ j] {ω | τ ω ≤ j} := hτ.measurableSet_le j
  refine ae_of_ae_restrict_of_ae_restrict_compl {ω | τ ω ≤ j} ?_ ?_
  · -- before `j` the value at `τ` is known at time `j`
    have heq : EqOn (stoppedValue X τ) (stoppedProcess X τ j) {ω | τ ω ≤ j} := fun ω hω ↦
      (stoppedProcess_eq_of_ge hω).symm
    have hmeas : StronglyMeasurable[ℱ j] ({ω | τ ω ≤ j}.indicator (stoppedValue X τ)) := by
      rw [indicator_congr heq]
      exact (hX.stronglyAdapted.stoppedProcess_of_countable_range hτ hc j).indicator hA
    filter_upwards [condExp_ae_eq_restrict_of_aestronglyMeasurable_indicator (ℱ.le j) hint hA
      hmeas.aestronglyMeasurable, ae_restrict_mem (ℱ.le j _ hA)] with ω hω hmem
    rw [hω, heq hmem]
  · -- after `j` the value at `τ` is the value at time `a`
    have hind : {ω | τ ω ≤ j}ᶜ.indicator (stoppedValue X τ) =
        {ω | τ ω ≤ j}ᶜ.indicator (X a) :=
      indicator_congr fun ω hω ↦ stoppedValue_of_eq (ha ω (not_le.1 hω))
    have hcond : μ[stoppedValue X τ | ℱ j] =ᵐ[μ.restrict {ω | τ ω ≤ j}ᶜ] μ[X a | ℱ j] := by
      rw [ae_eq_restrict_iff_indicator_ae_eq (ℱ.le j _ hA.compl)]
      refine (condExp_indicator hint hA.compl).symm.trans ?_
      rw [hind]
      exact condExp_indicator (hX.integrable a) hA.compl
    filter_upwards [hcond, ae_restrict_of_ae (hX.ae_le_condExp hja),
      ae_restrict_mem (ℱ.le j _ hA.compl)] with ω hω hle hmem
    rw [hω, stoppedProcess_eq_of_le (not_le.1 hmem).le]
    exact hle

/-- Optional sampling at a deterministic time for a stopping time with finitely many values. -/
private theorem Submartingale.stoppedProcess_ae_le_condExp_of_mem_finset
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {s : Finset ι}
    (hs : ∀ ω, τ ω ∈ WithTop.some '' (s : Set ι)) (i : ι) :
    stoppedProcess X τ i ≤ᵐ[μ] μ[stoppedValue X τ | ℱ i] := by
  classical
  induction s using Finset.induction_on_max generalizing τ i with
  | empty => exact ae_of_all _ fun ω ↦ by simpa using hs ω
  | insert a s has ih =>
    have hint := integrable_stoppedValue_of_mem_finset hτ hX.integrable hs
    have hc := (Finset.countable_toSet _).range_of_forall_mem_image hs
    -- if no value of `τ` before `a` is after `i`, then `τ` can only be equal to `a` after `i`
    by_cases hi : ∃ j ∈ s, i < j
    swap
    · refine hX.stoppedProcess_ae_le_condExp_of_eq hτ hc hint (le_max_left i a) fun ω hω ↦ ?_
      obtain ⟨k, hk, hkω⟩ := hs ω
      have hik : i < k := WithTop.coe_lt_coe.1 (hkω ▸ hω)
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hk) with rfl | hk
      · rw [← hkω, max_eq_right hik.le]
      · exact absurd ⟨k, hk, hik⟩ hi
    -- otherwise, first condition at the last value `j` of `τ` before `a`
    obtain ⟨j₀, hj₀, hij₀⟩ := hi
    set j := s.max' ⟨j₀, hj₀⟩
    have hij : i ≤ j := hij₀.le.trans (s.le_max' j₀ hj₀)
    have hja : j < a := has j (s.max'_mem _)
    have hmin : ∀ ω, min (τ ω) j ∈ WithTop.some '' (s : Set ι) := fun ω ↦ by
      obtain ⟨k, hk, hkω⟩ := hs ω
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hk) with rfl | hk
      · exact ⟨j, s.max'_mem _, by rw [← hkω, min_eq_right (WithTop.coe_le_coe.2 hja.le)]⟩
      · exact ⟨k, hk, by rw [← hkω, min_eq_left (WithTop.coe_le_coe.2 (s.le_max' k hk))]⟩
    have hstep : stoppedValue X (fun ω ↦ min (τ ω) j) ≤ᵐ[μ] μ[stoppedValue X τ | ℱ j] := by
      have h := hX.stoppedProcess_ae_le_condExp_of_eq hτ hc hint hja.le fun ω hω ↦ by
        obtain ⟨k, hk, hkω⟩ := hs ω
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hk) with rfl | hk
        · exact hkω.symm
        · exact absurd (WithTop.coe_lt_coe.1 (hkω ▸ hω)) (s.le_max' k hk).not_gt
      simpa only [stoppedProcess_eq_stoppedValue, min_comm] using h
    have heq : stoppedProcess X (fun ω ↦ min (τ ω) j) i = stoppedProcess X τ i := by
      simpa only [min_comm] using stoppedProcess_min_eq_stoppedProcess X τ hij
    rw [← heq]
    exact (ih (hτ.min_const j) hmin i).trans ((condExp_mono
      (integrable_stoppedValue_of_mem_finset (hτ.min_const j) hX.integrable hmin)
      integrable_condExp hstep).trans (condExp_condExp_of_le (ℱ.mono hij) (ℱ.le j)).le)

/-- Optional sampling at a deterministic time for a countable-range stopping time. -/
private theorem Submartingale.stoppedProcess_ae_le_condExp_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι}
    (hb : ∀ ω, τ ω ≤ T) (hint : Integrable (stoppedValue X τ) μ) (i : ι) :
    stoppedProcess X τ i ≤ᵐ[μ] μ[stoppedValue X τ | ℱ i] := by
  obtain ⟨ρ, s, hρ, hρs, hρT, hρτ⟩ := hτ.exists_seq_mem_finset_of_countable_range hc hb
  refine ae_le_condExp_of_dominated_convergence (f := fun n ↦ stoppedProcess X (ρ n) i)
    (g := fun n ↦ stoppedValue X (ρ n)) (fun ω ↦ ‖stoppedValue X τ ω‖ + ‖X T ω‖)
    (fun n ↦ (integrable_stoppedValue_of_mem_finset (hρ n) hX.integrable
      (hρs n)).aestronglyMeasurable)
    (hint.norm.add (hX.integrable T).norm) (fun n ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    fun n ↦ hX.stoppedProcess_ae_le_condExp_of_mem_finset (hρ n) (hρs n) i
  · rcases hρT n ω with h | h
    · simp only [stoppedValue, h, le_add_iff_nonneg_right, norm_nonneg]
    · simp only [stoppedValue_of_eq h, le_add_iff_nonneg_left, norm_nonneg]
  · exact tendsto_const_nhds.congr' <| (hρτ ω).mono fun n hn ↦ by simp only [stoppedProcess, hn]
  · exact tendsto_const_nhds.congr' <| (hρτ ω).mono fun n hn ↦ by simp only [stoppedValue, hn]

/-! ### Optional sampling in ordered Banach spaces -/

/-- **Optional sampling for submartingales.** Let `X` be a submartingale with values in an ordered
Banach space, and let `σ` and `τ` be stopping times with countable range, `τ` almost surely
bounded. If `X_τ` is integrable, then `X_{σ ∧ τ} ≤ E[X_τ | ℱ_σ]` almost surely. The time `σ` may be
infinite. For a real submartingale the integrability of `X_τ` follows from a lower bound on `τ`;
see `MeasureTheory.Submartingale.integrable_stoppedValue_of_countable_range`. -/
theorem Submartingale.stoppedValue_min_ae_le_condExp_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hcτ : (range τ).Countable) (hcσ : (range σ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
    (hint : Integrable (stoppedValue X τ) μ) :
    stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[μ] μ[stoppedValue X τ | hσ.measurableSpace] := by
  have := hσ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hcσ
  -- it suffices to prove the inequality on each of the countably many level sets of `σ`
  suffices h : ∀ v, ∀ᵐ ω ∂μ, σ ω = v → stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ω ≤
      (μ[stoppedValue X τ | hσ.measurableSpace]) ω by
    filter_upwards [(ae_ball_iff hcσ).2 fun v _ ↦ h v] with ω hω
    exact hω (σ ω) (mem_range_self ω) rfl
  intro v
  have hv : MeasurableSet[hσ.measurableSpace] {ω | σ ω = v} :=
    hσ.measurableSet_stopping_eq_of_countable_range hcσ v
  cases v with
  | coe i =>
    -- on `{σ = i}`, conditioning on `ℱ_σ` is conditioning on `ℱ i`
    have hcond := (ae_restrict_iff' (hσ.measurableSpace_le _ hv)).1
      (condExp_stopping_time_ae_eq_restrict_eq_of_countable_range (μ := μ)
        (f := stoppedValue X τ) hσ hcσ i)
    have hcap := stoppedValue_min_const_ae_eq (u := X) hb
    have hle := hX.stoppedProcess_ae_le_condExp_of_countable_range (hτ.min_const T)
      (hcτ.range_comp₂ (countable_singleton (T : WithTop ι) |>.mono range_const_subset) min)
      (fun _ ↦ min_le_right _ _) (hint.congr hcap.symm) i
    filter_upwards [hcond, hle, condExp_congr_ae (m := ℱ i) hcap, hb] with ω h₁ h₂ h₃ hω hσω
    rw [h₁ hσω, ← h₃]
    refine le_of_eq_of_le ?_ h₂
    rw [stoppedProcess_apply, stoppedValue, hσω, min_eq_left hω]
  | top =>
    -- on `{σ = ⊤}`, the value at `τ` is known at time `σ`
    have heq : EqOn (stoppedValue X τ) (stoppedValue X fun ω ↦ min (σ ω) (τ ω)) {ω | σ ω = ⊤} :=
      fun ω (hω : σ ω = ⊤) ↦ by simp only [stoppedValue, hω, min_eq_right le_top]
    have hmeas : StronglyMeasurable[hσ.measurableSpace]
        ({ω | σ ω = ⊤}.indicator (stoppedValue X τ)) := by
      rw [indicator_congr heq]
      exact ((hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range (hσ.min hτ)
        (hcσ.range_comp₂ hcτ min)).mono
          ((hσ.min hτ).measurableSpace_mono hσ fun _ ↦ min_le_left _ _)).indicator hv
    have hcond := (ae_restrict_iff' (hσ.measurableSpace_le _ hv)).1
      (condExp_ae_eq_restrict_of_aestronglyMeasurable_indicator hσ.measurableSpace_le hint hv
        hmeas.aestronglyMeasurable)
    filter_upwards [hcond] with ω h₁ hσω
    rw [h₁ hσω, heq hσω]

/-- **Optional sampling for supermartingales.** Let `X` be a supermartingale with values in an
ordered Banach space, and let `σ` and `τ` be stopping times with countable range, `τ` almost surely
bounded. If `X_τ` is integrable, then `E[X_τ | ℱ_σ] ≤ X_{σ ∧ τ}` almost surely. -/
theorem Supermartingale.condExp_ae_le_stoppedValue_min_of_countable_range
    (hX : Supermartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hcτ : (range τ).Countable) (hcσ : (range σ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
    (hint : Integrable (stoppedValue X τ) μ) :
    μ[stoppedValue X τ | hσ.measurableSpace] ≤ᵐ[μ] stoppedValue X fun ω ↦ min (σ ω) (τ ω) := by
  have hle := hX.neg.stoppedValue_min_ae_le_condExp_of_countable_range hτ hσ hcτ hcσ hb
    (by simpa only [stoppedValue_neg] using hint.neg)
  simp only [stoppedValue_neg] at hle
  filter_upwards [hle, condExp_neg (stoppedValue X τ) hσ.measurableSpace (μ := μ)] with ω h h'
  exact neg_le_neg_iff.1 (h.trans_eq h')

/-- A submartingale evaluated at a countable-range stopping time `τ` almost surely bounded by `T`
satisfies `X_τ ≤ E[X_T | ℱ_τ]` almost surely. Integrability of `X_τ` is not needed. -/
theorem Submartingale.stoppedValue_ae_le_condExp_of_le_const_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hc : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    stoppedValue X τ ≤ᵐ[μ] μ[X T | hτ.measurableSpace] := by
  have hle := hX.stoppedValue_min_ae_le_condExp_of_countable_range (isStoppingTime_const ℱ T) hτ
    ((countable_singleton _).mono range_const_subset) hc (ae_of_all _ fun _ ↦ le_rfl)
    (by simpa only [stoppedValue_const] using hX.integrable T)
  rw [stoppedValue_const] at hle
  exact (stoppedValue_min_const_ae_eq hb).symm.le.trans hle

/-- A supermartingale evaluated at a countable-range stopping time `τ` almost surely bounded by `T`
satisfies `E[X_T | ℱ_τ] ≤ X_τ` almost surely. Integrability of `X_τ` is not needed. -/
theorem Supermartingale.condExp_ae_le_stoppedValue_of_le_const_of_countable_range
    (hX : Supermartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hc : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    μ[X T | hτ.measurableSpace] ≤ᵐ[μ] stoppedValue X τ := by
  have hle := hX.neg.stoppedValue_ae_le_condExp_of_le_const_of_countable_range hτ hc hb
  rw [stoppedValue_neg] at hle
  filter_upwards [hle, condExp_neg (X T) hτ.measurableSpace (μ := μ)] with ω h h'
  exact neg_le_neg_iff.1 (h.trans_eq h')

/-- The set integral of a submartingale over an event `A` known at the stopping time `σ` does not
decrease from `σ` to a stopping time `τ` which is almost surely at least `σ` on `A`, for stopping
times with countable range, `τ` almost surely bounded, such that `X_σ` is integrable on `A` and
`X_τ` is integrable. Constant times `σ` or `τ` are allowed. -/
theorem Submartingale.setIntegral_stoppedValue_le_of_countable_range
    (hX : Submartingale X ℱ μ) (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hcσ : (range σ).Countable) (hcτ : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hintσ : IntegrableOn (stoppedValue X σ) A μ) (hintτ : Integrable (stoppedValue X τ) μ)
    (hle : ∀ᵐ ω ∂μ, ω ∈ A → σ ω ≤ τ ω) :
    ∫ ω in A, stoppedValue X σ ω ∂μ ≤ ∫ ω in A, stoppedValue X τ ω ∂μ := by
  have := hσ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hcσ
  rw [← setIntegral_condExp hσ.measurableSpace_le hintτ hA]
  refine setIntegral_mono_ae_restrict hintσ integrable_condExp.integrableOn ?_
  refine (ae_restrict_iff' (hσ.measurableSpace_le _ hA)).2 ?_
  filter_upwards [hle, hX.stoppedValue_min_ae_le_condExp_of_countable_range hτ hσ hcτ hcσ hb
    hintτ] with ω h₁ h₂ hω
  refine le_of_eq_of_le ?_ h₂
  simp only [stoppedValue, min_eq_left (h₁ hω)]

/-- The expected value of a submartingale does not decrease from a stopping time `σ` to a stopping
time `τ ≥ σ`, for stopping times with countable range, `τ` almost surely bounded, such that `X_σ`
and `X_τ` are integrable. -/
theorem Submartingale.expected_stoppedValue_mono_of_countable_range
    (hX : Submartingale X ℱ μ) (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hcσ : (range σ).Countable) (hcτ : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
    (hintσ : Integrable (stoppedValue X σ) μ) (hintτ : Integrable (stoppedValue X τ) μ)
    (hle : σ ≤ᵐ[μ] τ) : ∫ ω, stoppedValue X σ ω ∂μ ≤ ∫ ω, stoppedValue X τ ω ∂μ := by
  simpa only [setIntegral_univ] using hX.setIntegral_stoppedValue_le_of_countable_range hσ hτ hcσ
    hcτ hb MeasurableSet.univ hintσ.integrableOn hintτ (hle.mono fun _ h _ ↦ h)

/-- A submartingale stopped at a countable-range stopping time is a submartingale as soon as the
stopped process is integrable at every time. For real submartingales on an index with a least
element the integrability is automatic; see
`MeasureTheory.Submartingale.stoppedProcess_of_countable_range`. -/
theorem Submartingale.stoppedProcess_of_countable_range_of_integrable
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable)
    (hint : ∀ i, Integrable (stoppedProcess X τ i) μ) :
    Submartingale (stoppedProcess X τ) ℱ μ := by
  refine ⟨hX.stronglyAdapted.stoppedProcess_of_countable_range hτ hc, fun {i j} hij ↦ ?_, hint⟩
  have h := hX.stoppedProcess_ae_le_condExp_of_countable_range ((isStoppingTime_const ℱ j).min hτ)
    (((countable_singleton (j : WithTop ι)).mono range_const_subset).range_comp₂ hc min)
    (fun _ ↦ min_le_left _ _) (by simpa only [stoppedProcess_eq_stoppedValue] using hint j) i
  have hj : stoppedProcess X τ j = stoppedValue X fun ω ↦ min (j : WithTop ι) (τ ω) := by
    rw [stoppedProcess_eq_stoppedValue]
  rw [hj, ← stoppedProcess_min_eq_stoppedProcess X τ hij]
  exact h

section OrderBot

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]
  {X : ι → Ω → E} {τ : Ω → WithTop ι}

/-- For a submartingale `X` on an index with a least element and a stopping time `τ` with values in
a finite set of times, `E[X_⊥] ≤ E[X_τ]`. -/
theorem Submartingale.integral_bot_le_integral_stoppedValue_of_mem_finset
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {s : Finset ι}
    (hs : ∀ ω, τ ω ∈ WithTop.some '' (s : Set ι)) :
    ∫ ω, X ⊥ ω ∂μ ≤ ∫ ω, stoppedValue X τ ω ∂μ := by
  obtain ⟨_, hb⟩ := s.finite_toSet.exists_forall_le_of_forall_mem_image WithTop.coe_mono hs
  simpa only [stoppedValue_const] using hX.expected_stoppedValue_mono_of_countable_range
    (isStoppingTime_const ℱ ⊥) hτ ((countable_singleton _).mono range_const_subset)
    (s.countable_toSet.range_of_forall_mem_image hs) (ae_of_all _ hb)
    (by simpa only [stoppedValue_const] using hX.integrable ⊥)
    (integrable_stoppedValue_of_mem_finset hτ hX.integrable hs) (ae_of_all _ fun _ ↦ bot_le)

end OrderBot

/-! ### Discrete time -/

section Nat

variable {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ] {X : ℕ → Ω → E} {τ σ : Ω → WithTop ℕ}

/-- **Optional sampling in discrete time.** For a submartingale indexed by `ℕ` with values in an
ordered Banach space and stopping times `σ` and `τ`, `τ` almost surely bounded,
`X_{σ ∧ τ} ≤ E[X_τ | ℱ_σ]` almost surely. -/
theorem Submartingale.stoppedValue_min_ae_le_condExp_nat (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) {N : ℕ}
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ (N : WithTop ℕ)) :
    stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[μ] μ[stoppedValue X τ | hσ.measurableSpace] :=
  hX.stoppedValue_min_ae_le_condExp_of_countable_range hτ hσ (to_countable _) (to_countable _) hb
    (hτ.integrable_stoppedValue_of_ae_le (fun k _ ↦ hX.integrable k) hb)

/-- **Optional sampling in discrete time.** For a supermartingale indexed by `ℕ` with values in an
ordered Banach space and stopping times `σ` and `τ`, `τ` almost surely bounded,
`E[X_τ | ℱ_σ] ≤ X_{σ ∧ τ}` almost surely. -/
theorem Supermartingale.condExp_ae_le_stoppedValue_min_nat (hX : Supermartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) {N : ℕ}
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ (N : WithTop ℕ)) :
    μ[stoppedValue X τ | hσ.measurableSpace] ≤ᵐ[μ] stoppedValue X fun ω ↦ min (σ ω) (τ ω) :=
  hX.condExp_ae_le_stoppedValue_min_of_countable_range hτ hσ (to_countable _) (to_countable _) hb
    (hτ.integrable_stoppedValue_of_ae_le (fun k _ ↦ hX.integrable k) hb)

end Nat

/-! ### Submartingales with values in a Banach lattice -/

section Lattice

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Lattice F]
  [HasSolidNorm F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] {X : ι → Ω → F}

/-- **Uniform integrability of a submartingale at stopping times.** Let `X` be a submartingale with
values in a Banach lattice, for instance a real one, and let `τ k ≤ T k` be countable-range stopping
times. Suppose that `X` is bounded below up to the times `T k` by a function `Z` in `Lᵖ`,
`1 ≤ p < ∞`; for a nonnegative submartingale take `Z = 0`. If the values of `X` at the horizons
`T k` are uniformly `Lᵖ` integrable, then so are its values at the times `τ k`. For a common horizon
`T` this means that `X_T` belongs to `Lᵖ` (`MeasureTheory.uniformIntegrable_const`). The measure is
only assumed σ-finite at every time of the filtration. -/
theorem Submartingale.uniformIntegrable_stoppedValue_of_countable_range {κ : Type*}
    (hX : Submartingale X ℱ μ) {τ : κ → Ω → WithTop ι}
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hc : ∀ k, (range (τ k)).Countable) {T : κ → ι}
    (hb : ∀ k, ∀ᵐ ω ∂μ, τ k ω ≤ T k) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hT : UniformIntegrable (fun k ↦ X (T k)) p μ) {Z : Ω → F} (hZ : MemLp Z p μ)
    (hZX : ∀ k, ∀ i ≤ T k, Z ≤ᵐ[μ] X i) :
    UniformIntegrable (fun k ↦ stoppedValue X (τ k)) p μ := by
  have (k : κ) := (hτ k).sigmaFinite_stopping_time_of_countable_range (μ := μ) (hc k)
  -- `X_τ` lies between `Z` and `E[X_T | ℱ_τ]`
  have hcond := hT.of_isRelativeCondExp (fun k ↦ (hτ k).measurableSpace_le)
    (fun k ↦ (hX.integrable (T k)).isRelativeCondExp_condExp (hm := (hτ k).measurableSpace_le))
    hp hp_top
  have hUI : UniformIntegrable
      (fun k ω ↦ ‖Z ω‖ + ‖(μ[X (T k) | (hτ k).measurableSpace]) ω‖) p μ :=
    (uniformIntegrable_const hp hp_top hZ.norm).add
      (hcond.ae_mono (fun k ↦ integrable_condExp.norm.1) fun k ↦ ae_of_all _ fun ω ↦
        (eNorm_norm _).le)
  refine hUI.ae_mono (fun k ↦
    ((hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range (hτ k) (hc k)).mono
      (hτ k).measurableSpace_le).aestronglyMeasurable) fun k ↦ ?_
  have hlow : ∀ᵐ ω ∂μ, ∀ v ∈ range (τ k), v ≤ T k → Z ω ≤ X v.untopA ω := by
    refine (ae_ball_iff (hc k)).2 fun v _ ↦ ?_
    by_cases hv : v ≤ T k
    · exact (hZX k _ (WithTop.untopA_le hv)).mono fun ω h _ ↦ h
    · exact ae_of_all _ fun ω h ↦ absurd h hv
  filter_upwards [hlow, hb k, hX.stoppedValue_ae_le_condExp_of_le_const_of_countable_range (hτ k)
    (hc k) (hb k)] with ω h₁ h₂ h₃
  have h₁ : Z ω ≤ stoppedValue X (τ k) ω := by
    simpa only [stoppedValue] using h₁ _ (mem_range_self ω) h₂
  set c := (μ[X (T k) | (hτ k).measurableSpace]) ω
  have habs : |stoppedValue X (τ k) ω| ≤ |(|Z ω| + |c|)| :=
    (abs_le'.2 ⟨(h₃.trans (le_abs_self c)).trans (le_add_of_nonneg_left (abs_nonneg _)),
      ((neg_le_neg h₁).trans (neg_le_abs _)).trans (le_add_of_nonneg_right (abs_nonneg _))⟩).trans
      (le_abs_self _)
  rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (by positivity : 0 ≤ ‖Z ω‖ + ‖c‖)]
  calc ‖stoppedValue X (τ k) ω‖ ≤ ‖|Z ω| + |c|‖ := norm_le_norm_of_abs_le_abs habs
    _ ≤ ‖Z ω‖ + ‖c‖ := by simpa only [norm_abs_eq_norm] using norm_add_le |Z ω| |c|

end Lattice

/-! ### Real submartingales -/

section Real

variable {X : ι → Ω → ℝ}

/-- The integral of the positive part of a real submartingale over an event known at a
countable-range stopping time `τ` almost surely bounded by `T` is at most its integral at `T`. -/
theorem Submartingale.setLIntegral_ofReal_stoppedValue_le_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hc : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ ω in A, ENNReal.ofReal (stoppedValue X τ ω) ∂μ ≤ ∫⁻ ω in A, ENNReal.ofReal (X T ω) ∂μ := by
  have := hτ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hc
  have hle := hX.pos.stoppedValue_ae_le_condExp_of_le_const_of_countable_range hτ hc hb
  rw [stoppedValue_posPart] at hle
  calc ∫⁻ ω in A, ENNReal.ofReal (stoppedValue X τ ω) ∂μ
      ≤ ∫⁻ ω in A, ‖(μ[X⁺ T | hτ.measurableSpace]) ω‖ₑ ∂μ :=
        lintegral_mono_ae <| ae_restrict_of_ae <| hle.mono fun ω h ↦
          (ENNReal.ofReal_le_ofReal ((le_posPart (stoppedValue X τ ω)).trans h)).trans
            (Real.ofReal_le_eNorm _)
    _ ≤ ∫⁻ ω in A, ‖X⁺ T ω‖ₑ ∂μ :=
        ((hX.pos.integrable T).isRelativeCondExp_condExp
          (hm := hτ.measurableSpace_le)).setLIntegral_eNorm_le hA
            (hX.pos.integrable T).integrableOn.sigmaIntegrable
    _ = ∫⁻ ω in A, ENNReal.ofReal (X T ω) ∂μ := by
        simp only [Pi.posPart_apply, Real.eNorm_of_nonneg (posPart_nonneg _),
          ENNReal.ofReal_posPart]

/-- For a real submartingale `X` and a countable-range stopping time `τ` almost surely bounded by
`T`, `E[X_τ⁺] ≤ E[X_T⁺]`. -/
theorem Submartingale.lintegral_ofReal_stoppedValue_le_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hc : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (stoppedValue X τ ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (X T ω) ∂μ := by
  simpa only [setLIntegral_univ] using
    hX.setLIntegral_ofReal_stoppedValue_le_of_countable_range hτ hc hb MeasurableSet.univ

/-- The bound of `Submartingale.integral_abs_stoppedValue_le_of_countable_range`, for a stopping
time at which the submartingale is known to be integrable. -/
private theorem Submartingale.integral_abs_stoppedValue_le_of_integrable
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {r T : ι}
    (hr : ∀ᵐ ω ∂μ, r ≤ τ ω) (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) (hint : Integrable (stoppedValue X τ) μ) :
    ∫ ω, |stoppedValue X τ ω| ∂μ ≤ 2 * ∫ ω, (X T ω)⁺ ∂μ - ∫ ω, X r ω ∂μ := by
  have hlow : ∫ ω, X r ω ∂μ ≤ ∫ ω, stoppedValue X τ ω ∂μ := by
    simpa only [stoppedValue_const] using hX.expected_stoppedValue_mono_of_countable_range
      (isStoppingTime_const ℱ r) hτ ((countable_singleton _).mono range_const_subset) hc hb
      (by simpa only [stoppedValue_const] using hX.integrable r) hint hr
  have hhigh : ∫ ω, (stoppedValue X τ ω)⁺ ∂μ ≤ ∫ ω, (X T ω)⁺ ∂μ := by
    simpa only [stoppedValue_const, stoppedValue_posPart, Pi.posPart_apply] using
      hX.pos.expected_stoppedValue_mono_of_countable_range hτ (isStoppingTime_const ℱ T) hc
        ((countable_singleton _).mono range_const_subset) (ae_of_all _ fun _ ↦ le_rfl)
        (by rw [stoppedValue_posPart, posPart_def]; exact hint.sup (integrable_zero Ω ℝ μ))
        (by simpa only [stoppedValue_const] using hX.pos.integrable T) hb
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral hint]
  linarith

/-- A real submartingale is integrable at a countable-range stopping time which is almost surely
bounded below by `r` and above by `T`. If the index has a least element, the lower bound holds with
`r = ⊥`. -/
theorem Submartingale.integrable_stoppedValue_of_countable_range (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {r T : ι} (hr : ∀ᵐ ω ∂μ, r ≤ τ ω)
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) : Integrable (stoppedValue X τ) μ := by
  -- cap `τ` at a time larger than `r`, and approximate it by times with finitely many values
  have hb' : ∀ᵐ ω ∂μ, τ ω ≤ (max r T : ι) :=
    hb.mono fun ω h ↦ h.trans (WithTop.coe_le_coe.2 (le_max_right r T))
  have hcap := hτ.min_const (max r T)
  have hccap := hc.range_comp₂ ((countable_singleton ((max r T : ι) : WithTop ι)).mono
    range_const_subset) min
  obtain ⟨ρ, s, hρ, hρs, hρT, hρτ⟩ :=
    hcap.exists_seq_mem_finset_of_countable_range hccap fun _ ↦ min_le_right _ _
  have hrT : (r : WithTop ι) ≤ (max r T : ι) := WithTop.coe_le_coe.2 (le_max_left r T)
  have hint (n : ℕ) := integrable_stoppedValue_of_mem_finset (hρ n) hX.integrable (hρs n)
  have habs : Integrable (fun ω ↦ |stoppedValue X (fun ω ↦ min (τ ω) (max r T : ι)) ω|) μ := by
    refine TauCeti.integrable_of_tendsto_of_integral_le (l := atTop)
      (F := fun n ω ↦ |stoppedValue X (ρ n) ω|)
      (D := 2 * ∫ ω, (X (max r T) ω)⁺ ∂μ - ∫ ω, X r ω ∂μ) (.of_forall fun n ↦ (hint n).abs)
      (.of_forall fun n ↦ ae_of_all _ fun ω ↦ abs_nonneg _) (ae_of_all _ fun ω ↦ ?_)
      (.of_forall fun n ↦ ?_)
    · exact tendsto_const_nhds.congr' <| (hρτ ω).mono fun n hn ↦ by simp only [stoppedValue, hn]
    · refine hX.integral_abs_stoppedValue_le_of_integrable (hρ n)
        ((s n).countable_toSet.range_of_forall_mem_image (hρs n))
        (hr.mono fun ω hω ↦ ?_) (ae_of_all _ fun ω ↦ ?_) (hint n)
      · rcases hρT n ω with h | h <;> rw [h]
        exacts [le_min hω hrT, hrT]
      · rcases hρT n ω with h | h <;> rw [h]
        exact min_le_right _ _
  have hmeas := (hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hcap
    hccap).mono hcap.measurableSpace_le
  exact ((integrable_norm_iff hmeas.aestronglyMeasurable).1
    (by simpa only [Real.norm_eq_abs] using habs)).congr (stoppedValue_min_const_ae_eq hb')

/-- For a real submartingale `X` and a countable-range stopping time `τ` almost surely bounded
below by `r` and above by `T`, `E|X_τ| ≤ 2 E[X_T⁺] - E[X_r]`. If the index has a least element,
the lower bound holds with `r = ⊥`. -/
theorem Submartingale.integral_abs_stoppedValue_le_of_countable_range (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {r T : ι} (hr : ∀ᵐ ω ∂μ, r ≤ τ ω)
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    ∫ ω, |stoppedValue X τ ω| ∂μ ≤ 2 * ∫ ω, (X T ω)⁺ ∂μ - ∫ ω, X r ω ∂μ :=
  hX.integral_abs_stoppedValue_le_of_integrable hτ hc hr hb
    (hX.integrable_stoppedValue_of_countable_range hτ hc hr hb)

omit [SigmaFiniteFiltration μ ℱ] in
/-- Let `X` be a real submartingale for a finite measure which up to time `T` is bounded below by an
integrable function `Z`. If the values of `X` along a sequence of countable-range stopping times
almost surely bounded by `T` converge almost surely, then they converge in `L¹` to the same limit.
The limit is integrable, by `uniformIntegrable_stoppedValue_of_countable_range` and
`MeasureTheory.UniformIntegrable.memLp_of_ae_tendsto`. -/
theorem Submartingale.tendsto_eLpNorm_stoppedValue_of_countable_range [IsFiniteMeasure μ]
    (hX : Submartingale X ℱ μ) {τ : ℕ → Ω → WithTop ι} (hτ : ∀ n, IsStoppingTime ℱ (τ n))
    (hc : ∀ n, (range (τ n)).Countable) {T : ι} (hb : ∀ n, ∀ᵐ ω ∂μ, τ n ω ≤ T) {Z : Ω → ℝ}
    (hZ : Integrable Z μ) (hZX : ∀ i ≤ T, Z ≤ᵐ[μ] X i) {g : Ω → ℝ}
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue X (τ n) ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n ↦ eLpNorm (stoppedValue X (τ n) - g) 1 μ) atTop (𝓝 0) := by
  have hui := hX.uniformIntegrable_stoppedValue_of_countable_range hτ hc hb le_rfl
    ENNReal.one_ne_top (uniformIntegrable_const le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 (hX.integrable T))) (memLp_one_iff_integrable.2 hZ) fun _ ↦ hZX
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.aestronglyMeasurable
    (hui.memLp_of_ae_tendsto hlim one_ne_zero) hui.unifIntegrable hlim

section OrderBot

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]
  {X : ι → Ω → ℝ} {τ : Ω → WithTop ι}

/-- Stopping a real submartingale at a countable-range stopping time preserves the submartingale
property in the original filtration. The time index may be uncountable; no path regularity or
usual-filtration hypotheses are imposed, and the stopping time may be unbounded. -/
theorem Submartingale.stoppedProcess_of_countable_range (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Submartingale (stoppedProcess X τ) ℱ μ :=
  hX.stoppedProcess_of_countable_range_of_integrable hτ hc fun i ↦ by
    simpa only [stoppedProcess_eq_stoppedValue] using
      hX.integrable_stoppedValue_of_countable_range ((isStoppingTime_const ℱ i).min hτ)
        (((countable_singleton (i : WithTop ι)).mono range_const_subset).range_comp₂ hc min)
        (ae_of_all _ fun _ ↦ bot_le) (ae_of_all _ fun _ ↦ min_le_left _ _)

/-- Stopping a real supermartingale at a countable-range stopping time preserves the
supermartingale property in the original filtration. -/
theorem Supermartingale.stoppedProcess_of_countable_range (hX : Supermartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Supermartingale (stoppedProcess X τ) ℱ μ := by
  simpa only [stoppedProcess_neg, neg_neg] using
    (hX.neg.stoppedProcess_of_countable_range hτ hc).neg

/-- The expectation of a nonnegative supermartingale at a countable-range stopping time which is
almost surely bounded by `T` is at most its initial expectation. -/
theorem Supermartingale.lintegral_ofReal_stoppedValue_le_of_countable_range
    (hX : Supermartingale X ℱ μ) (hpos : ∀ t, 0 ≤ᵐ[μ] X t) (hτ : IsStoppingTime ℱ τ)
    (hc : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (stoppedValue X τ ω) ∂μ ≤ ENNReal.ofReal (∫ ω, X ⊥ ω ∂μ) := by
  have hstop := hX.stoppedProcess_of_countable_range hτ hc
  have hT : stoppedProcess X τ T =ᵐ[μ] stoppedValue X τ := by
    filter_upwards [hb] with ω h
    rw [stoppedProcess_eq_of_ge h, stoppedValue]
  have hnn : 0 ≤ᵐ[μ] stoppedValue X τ := by
    filter_upwards [(ae_ball_iff hc).2 fun i _ ↦ hpos i.untopA] with ω hω
    exact hω (τ ω) (mem_range_self ω)
  rw [← ofReal_integral_eq_lintegral_ofReal ((hstop.integrable T).congr hT) hnn,
    ← integral_congr_ae hT]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [setIntegral_univ, stoppedProcess_bot] using
    hstop.setIntegral_le (bot_le : ⊥ ≤ T) MeasurableSet.univ

/-- On an index with a least element, a real submartingale stopped at a countable-range stopping
time `τ` and multiplied by the indicator of `{⊥ < τ}` (`MeasureTheory.stopIndicator`, the form used
by `ProbabilityTheory.IsStable` and `ProbabilityTheory.Locally`) is a submartingale. On `{τ = ⊥}`
the process is zero. -/
theorem Submartingale.stopIndicator_of_countable_range (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Submartingale (stopIndicator τ X) ℱ μ := by
  rw [stopIndicator_eq_indicator']
  refine (hX.stoppedProcess_of_countable_range hτ hc).indicator (fun t ↦ ℱ.mono bot_le _ ?_)
  simpa only [Set.compl_ofPred, not_le, WithTop.coe_bot] using (hτ ⊥).compl

end OrderBot

end Real

end MeasureTheory
