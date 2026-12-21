/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppedValue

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
  over an event known at `σ`, and expected values, do not decrease from `σ` to `τ ≥ σ`.
* `MeasureTheory.Submartingale.stoppedProcess_of_countable_range_of_integrable`: the stopped process
  is a submartingale if it is integrable.

Real values:

* `MeasureTheory.Submartingale.integrable_stoppedValue_of_countable_range` and
  `MeasureTheory.Submartingale.integral_abs_stoppedValue_le_of_countable_range`: if `r ≤ τ ≤ T`,
  then `X_τ` is integrable and `E|X_τ| ≤ 2 E[X_T⁺] - E[X_r]`.
* `MeasureTheory.Submartingale.lintegral_ofReal_stoppedValue_le_of_countable_range`:
  `E[X_τ⁺] ≤ E[X_T⁺]`, with a version over the events known at `τ`.
* `MeasureTheory.Submartingale.uniformIntegrable_stoppedValue_of_countable_range`: if `X` is bounded
  below by an integrable function, its values at the countable-range stopping times bounded by `T`
  are uniformly integrable.
* `MeasureTheory.Submartingale.stoppedProcess_of_countable_range` and
  `MeasureTheory.Submartingale.stoppedProcess_indicator_of_countable_range`: on an index with a
  least element, the stopped process is a submartingale, also with the indicator of `{⊥ < τ}` that
  appears in `ProbabilityTheory.IsStable` and `ProbabilityTheory.Locally`.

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

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι] [Nonempty ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [ClosedIciTopology E]
  {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} {τ σ : Ω → WithTop ι}

/-- On an event `A` of `𝓖` on which `f` agrees with a function `g` whose restriction to `A` is
`𝓖`-strongly measurable, the conditional expectation of `f` given `𝓖` is `f`. -/
private theorem condExp_ae_eq_restrict_of_eqOn {Ω E : Type*} {𝓖 mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hm : 𝓖 ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {f g : Ω → E} (hf : Integrable f μ) {A : Set Ω}
    (hA : MeasurableSet[𝓖] A) (hg : StronglyMeasurable[𝓖] (A.indicator g)) (hfg : EqOn f g A) :
    μ[f | 𝓖] =ᵐ[μ.restrict A] f := by
  rw [ae_eq_restrict_iff_indicator_ae_eq (hm _ hA)]
  refine (condExp_indicator hf hA).symm.trans ?_
  rw [← indicator_congr hfg] at hg
  exact (condExp_of_stronglyMeasurable hm hg (hf.indicator (hm _ hA))).eventuallyEq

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
    filter_upwards [condExp_ae_eq_restrict_of_eqOn (ℱ.le j) hint hA
      ((hX.stronglyAdapted.stoppedProcess_of_countable_range hτ hc j).indicator hA) heq,
      ae_restrict_mem (ℱ.le j _ hA)] with ω hω hmem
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
  have hcount {ρ : Ω → WithTop ι} {t : Finset ι} (ht : ∀ ω, ρ ω ∈ WithTop.some '' (t : Set ι)) :
      (range ρ).Countable :=
    (t.finite_toSet.image _).countable.mono (range_subset_iff.2 ht)
  induction s using Finset.induction_on_max generalizing τ i with
  | empty => exact ae_of_all _ fun ω ↦ by simpa using hs ω
  | insert a s has ih =>
    have hint := integrable_stoppedValue_of_mem_finset hτ hX.integrable hs
    -- if no value of `τ` before `a` is after `i`, then `τ` can only be equal to `a` after `i`
    by_cases hi : ∃ j ∈ s, i < j
    swap
    · refine hX.stoppedProcess_ae_le_condExp_of_eq hτ (hcount hs) hint (le_max_left i a)
        fun ω hω ↦ ?_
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
      have h := hX.stoppedProcess_ae_le_condExp_of_eq hτ (hcount hs) hint hja.le fun ω hω ↦ by
        obtain ⟨k, hk, hkω⟩ := hs ω
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hk) with rfl | hk
        · exact hkω.symm
        · exact absurd (WithTop.coe_lt_coe.1 (hkω ▸ hω)) (s.le_max' k hk).not_gt
      simpa only [stoppedProcess_eq_stoppedValue, min_comm] using h
    have heq : stoppedProcess X (fun ω ↦ min (τ ω) j) i = stoppedProcess X τ i := by
      ext ω
      rw [stoppedProcess_apply, stoppedProcess_apply, min_comm (τ ω), ← min_assoc,
        min_eq_left (WithTop.coe_le_coe.2 hij)]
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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [ClosedIciTopology E] in
private theorem stoppedValue_min_const_ae_eq {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    stoppedValue X (fun ω ↦ min (τ ω) T) =ᵐ[μ] stoppedValue X τ := by
  filter_upwards [hb] with ω hω
  simp only [stoppedValue, min_eq_left hω]

/-! ### Optional sampling in ordered Banach spaces -/

/-- **Optional sampling for submartingales.** Let `X` be a submartingale with values in an ordered
Banach space, and let `σ` and `τ` be stopping times with countable range, `τ` almost surely
bounded. If `X_τ` is integrable, then `X_{σ ∧ τ} ≤ E[X_τ | ℱ_σ]` almost surely. The time `σ` may be
infinite. For a real submartingale the integrability of `X_τ` follows from a lower bound on `τ`;
see `MeasureTheory.Submartingale.integrable_stoppedValue_of_countable_range`. -/
theorem Submartingale.stoppedValue_min_ae_le_condExp_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    [SigmaFinite (μ.trim hσ.measurableSpace_le)] (hcτ : (range τ).Countable)
    (hcσ : (range σ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
    (hint : Integrable (stoppedValue X τ) μ) :
    stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[μ] μ[stoppedValue X τ | hσ.measurableSpace] := by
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
    have hcap := stoppedValue_min_const_ae_eq (X := X) hb
    have hle := hX.stoppedProcess_ae_le_condExp_of_countable_range (hτ.min_const T)
      (hcτ.range_comp₂ (countable_singleton (T : WithTop ι) |>.mono range_const_subset) min)
      (fun _ ↦ min_le_right _ _) (hint.congr hcap.symm) i
    filter_upwards [hcond, hle, condExp_congr_ae (m := ℱ i) hcap, hb] with ω h₁ h₂ h₃ hω hσω
    rw [h₁ hσω, ← h₃]
    refine le_of_eq_of_le ?_ h₂
    rw [stoppedProcess_apply, stoppedValue, hσω, min_eq_left hω]
  | top =>
    -- on `{σ = ⊤}`, the value at `τ` is known at time `σ`
    have hmeas : StronglyMeasurable[hσ.measurableSpace]
        ({ω | σ ω = ⊤}.indicator (stoppedValue X τ)) := by
      have hτm := (hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hτ
        hcτ).mono (fun _ ht ↦ ht.1 : hτ.measurableSpace ≤ ⨆ i, ℱ i)
      refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hv.1
        (fun t ht ↦ ⟨ht, fun i ↦ ?_⟩) (hτm.indicator hv.1)
        fun ω hω ↦ indicator_of_notMem hω _
      convert @MeasurableSet.empty Ω (ℱ i)
      exact eq_empty_of_forall_notMem fun ω ⟨⟨h, _⟩, hi⟩ ↦
        WithTop.coe_ne_top (top_le_iff.1 (h.symm.trans_le hi))
    have hcond := (ae_restrict_iff' (hσ.measurableSpace_le _ hv)).1
      (condExp_ae_eq_restrict_of_eqOn hσ.measurableSpace_le hint hv hmeas fun _ _ ↦ rfl)
    filter_upwards [hcond] with ω h₁ hσω
    rw [h₁ hσω, stoppedValue, hσω, min_eq_right le_top, stoppedValue]

/-- **Optional sampling for supermartingales.** Let `X` be a supermartingale with values in an
ordered Banach space, and let `σ` and `τ` be stopping times with countable range, `τ` almost surely
bounded. If `X_τ` is integrable, then `E[X_τ | ℱ_σ] ≤ X_{σ ∧ τ}` almost surely. -/
theorem Supermartingale.condExp_ae_le_stoppedValue_min_of_countable_range
    (hX : Supermartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    [SigmaFinite (μ.trim hσ.measurableSpace_le)] (hcτ : (range τ).Countable)
    (hcσ : (range σ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
    (hint : Integrable (stoppedValue X τ) μ) :
    μ[stoppedValue X τ | hσ.measurableSpace] ≤ᵐ[μ] stoppedValue X fun ω ↦ min (σ ω) (τ ω) := by
  filter_upwards [hX.neg.stoppedValue_min_ae_le_condExp_of_countable_range hτ hσ hcτ hcσ hb
    hint.neg, condExp_neg (stoppedValue X τ) hσ.measurableSpace (μ := μ)] with ω h h'
  exact neg_le_neg_iff.1 (h.trans_eq h')

/-- A submartingale evaluated at a countable-range stopping time `τ` almost surely bounded by `T`
satisfies `X_τ ≤ E[X_T | ℱ_τ]` almost surely. Integrability of `X_τ` is not needed. -/
theorem Submartingale.stoppedValue_ae_le_condExp_of_le_const_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    [SigmaFinite (μ.trim hτ.measurableSpace_le)] (hc : (range τ).Countable) {T : ι}
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    stoppedValue X τ ≤ᵐ[μ] μ[X T | hτ.measurableSpace] :=
  (stoppedValue_min_const_ae_eq hb).symm.le.trans <|
    hX.stoppedValue_min_ae_le_condExp_of_countable_range (isStoppingTime_const ℱ T) hτ
      ((countable_singleton _).mono range_const_subset) hc (ae_of_all _ fun _ ↦ le_rfl)
      (hX.integrable T)

/-- A supermartingale evaluated at a countable-range stopping time `τ` almost surely bounded by `T`
satisfies `E[X_T | ℱ_τ] ≤ X_τ` almost surely. Integrability of `X_τ` is not needed. -/
theorem Supermartingale.condExp_ae_le_stoppedValue_of_le_const_of_countable_range
    (hX : Supermartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    [SigmaFinite (μ.trim hτ.measurableSpace_le)] (hc : (range τ).Countable) {T : ι}
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    μ[X T | hτ.measurableSpace] ≤ᵐ[μ] stoppedValue X τ := by
  filter_upwards [hX.neg.stoppedValue_ae_le_condExp_of_le_const_of_countable_range hτ hc hb,
    condExp_neg (X T) hτ.measurableSpace (μ := μ)] with ω h h'
  exact neg_le_neg_iff.1 (h.trans_eq h')

/-- The set integral of a submartingale over an event `A` known at the stopping time `σ` does not
decrease from `σ` to a stopping time `τ` which is at least `σ` on `A`, for stopping times with
countable range, `τ` almost surely bounded. Constant times `σ` or `τ` are allowed. -/
theorem Submartingale.setIntegral_stoppedValue_le_of_countable_range
    (hX : Submartingale X ℱ μ) (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    [SigmaFinite (μ.trim hσ.measurableSpace_le)] (hcσ : (range σ).Countable)
    (hcτ : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hintσ : IntegrableOn (stoppedValue X σ) A μ) (hintτ : Integrable (stoppedValue X τ) μ)
    (hle : ∀ᵐ ω ∂μ, ω ∈ A → σ ω ≤ τ ω) :
    ∫ ω in A, stoppedValue X σ ω ∂μ ≤ ∫ ω in A, stoppedValue X τ ω ∂μ := by
  rw [← setIntegral_condExp hσ.measurableSpace_le hintτ hA]
  refine setIntegral_mono_ae_restrict hintσ integrable_condExp.integrableOn ?_
  refine (ae_restrict_iff' (hσ.measurableSpace_le _ hA)).2 ?_
  filter_upwards [hle, hX.stoppedValue_min_ae_le_condExp_of_countable_range hτ hσ hcτ hcσ hb
    hintτ] with ω h₁ h₂ hω
  refine le_of_eq_of_le ?_ h₂
  simp only [stoppedValue, min_eq_left (h₁ hω)]

/-- The expected value of a submartingale does not decrease from a stopping time `σ` to a stopping
time `τ ≥ σ`, for stopping times with countable range, `τ` almost surely bounded. -/
theorem Submartingale.expected_stoppedValue_mono_of_countable_range
    (hX : Submartingale X ℱ μ) (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    [SigmaFinite (μ.trim hσ.measurableSpace_le)] (hcσ : (range σ).Countable)
    (hcτ : (range τ).Countable) {T : ι} (hb : ∀ᵐ ω ∂μ, τ ω ≤ T)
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
    (fun _ ↦ min_le_left _ _) (hint j) i
  refine (EventuallyEq.of_eq ?_).trans_le h
  ext ω
  simp only [stoppedProcess_apply]
  rw [← min_assoc, min_eq_left (WithTop.coe_le_coe.2 hij)]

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

/-! ### Real submartingales -/

section Real

variable {X : ι → Ω → ℝ}

/-- The integral of the positive part of a real submartingale over an event known at a
countable-range stopping time `τ` almost surely bounded by `T` is at most its integral at `T`. -/
theorem Submartingale.setLIntegral_ofReal_stoppedValue_le_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    [SigmaFinite (μ.trim hτ.measurableSpace_le)] (hc : (range τ).Countable) {T : ι}
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ ω in A, ENNReal.ofReal (stoppedValue X τ ω) ∂μ ≤ ∫⁻ ω in A, ENNReal.ofReal (X T ω) ∂μ := by
  have hle := hX.pos.stoppedValue_ae_le_condExp_of_le_const_of_countable_range hτ hc hb
  have hnonneg : 0 ≤ᵐ[μ] μ[X⁺ T | hτ.measurableSpace] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ posPart_nonneg (X T ω))
  calc ∫⁻ ω in A, ENNReal.ofReal (stoppedValue X τ ω) ∂μ
      ≤ ∫⁻ ω in A, ENNReal.ofReal ((μ[X⁺ T | hτ.measurableSpace]) ω) ∂μ :=
        lintegral_mono_ae <| ae_restrict_of_ae <| hle.mono fun ω h ↦
          ENNReal.ofReal_le_ofReal ((le_posPart (stoppedValue X τ ω)).trans h)
    _ = ENNReal.ofReal (∫ ω in A, X⁺ T ω ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
          (ae_restrict_of_ae hnonneg),
          setIntegral_condExp hτ.measurableSpace_le (hX.pos.integrable T) hA]
    _ = ∫⁻ ω in A, ENNReal.ofReal (X T ω) ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal (hX.pos.integrable T).integrableOn
          (ae_of_all _ fun ω ↦ posPart_nonneg (X T ω))]
        exact lintegral_congr fun ω ↦ by simp [posPart_def]

/-- For a real submartingale `X` and a countable-range stopping time `τ` almost surely bounded by
`T`, `E[X_τ⁺] ≤ E[X_T⁺]`. -/
theorem Submartingale.lintegral_ofReal_stoppedValue_le_of_countable_range
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    [SigmaFinite (μ.trim hτ.measurableSpace_le)] (hc : (range τ).Countable) {T : ι}
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (stoppedValue X τ ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (X T ω) ∂μ := by
  simpa only [setLIntegral_univ] using
    hX.setLIntegral_ofReal_stoppedValue_le_of_countable_range hτ hc hb MeasurableSet.univ

/-- The bound of `Submartingale.integral_abs_stoppedValue_le_of_countable_range`, for a stopping
time at which the submartingale is known to be integrable. -/
private theorem Submartingale.integral_abs_stoppedValue_le_of_integrable
    (hX : Submartingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {r T : ι}
    (hr : ∀ ω, r ≤ τ ω) (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) (hint : Integrable (stoppedValue X τ) μ) :
    ∫ ω, |stoppedValue X τ ω| ∂μ ≤ 2 * ∫ ω, (X T ω)⁺ ∂μ - ∫ ω, X r ω ∂μ := by
  have : SigmaFinite (μ.trim hτ.measurableSpace_le) :=
    sigmaFiniteTrim_mono hτ.measurableSpace_le (hτ.le_measurableSpace_of_const_le hr)
  have hrm := (isStoppingTime_const ℱ r).measurableSpace_le
  have : SigmaFinite (μ.trim hrm) :=
    sigmaFiniteTrim_mono hrm (IsStoppingTime.measurableSpace_const ℱ r).ge
  have hlow : ∫ ω, X r ω ∂μ ≤ ∫ ω, stoppedValue X τ ω ∂μ :=
    hX.expected_stoppedValue_mono_of_countable_range (isStoppingTime_const ℱ r) hτ
      ((countable_singleton _).mono range_const_subset) hc hb (hX.integrable r) hint
      (ae_of_all _ hr)
  have hhigh : ∫ ω, (stoppedValue X τ ω)⁺ ∂μ ≤ ∫ ω, (X T ω)⁺ ∂μ :=
    (integral_mono_ae hint.pos_part integrable_condExp
      (hX.pos.stoppedValue_ae_le_condExp_of_le_const_of_countable_range hτ hc hb)).trans_eq
      (integral_condExp hτ.measurableSpace_le)
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral hint]
  linarith

/-- A real submartingale is integrable at a countable-range stopping time which is almost surely
bounded above by `T` and bounded below by `r`. If the index has a least element, the lower bound
holds with `r = ⊥`. -/
theorem Submartingale.integrable_stoppedValue_of_countable_range (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {r T : ι} (hr : ∀ ω, r ≤ τ ω)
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
        (((s n).finite_toSet.image _).countable.mono (range_subset_iff.2 (hρs n))) (fun ω ↦ ?_)
        (ae_of_all _ fun ω ↦ ?_) (hint n)
      · rcases hρT n ω with h | h <;> rw [h]
        exacts [le_min (hr ω) hrT, hrT]
      · rcases hρT n ω with h | h <;> rw [h]
        exact min_le_right _ _
  have hmeas := (hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hcap
    hccap).mono hcap.measurableSpace_le
  exact ((integrable_norm_iff hmeas.aestronglyMeasurable).1 habs).congr
    (stoppedValue_min_const_ae_eq hb')

/-- For a real submartingale `X` and a countable-range stopping time `τ`, bounded below by `r` and
almost surely bounded above by `T`, `E|X_τ| ≤ 2 E[X_T⁺] - E[X_r]`. If the index has a least element,
the lower bound holds with `r = ⊥`. -/
theorem Submartingale.integral_abs_stoppedValue_le_of_countable_range (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {r T : ι} (hr : ∀ ω, r ≤ τ ω)
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    ∫ ω, |stoppedValue X τ ω| ∂μ ≤ 2 * ∫ ω, (X T ω)⁺ ∂μ - ∫ ω, X r ω ∂μ :=
  hX.integral_abs_stoppedValue_le_of_integrable hτ hc hr hb
    (hX.integrable_stoppedValue_of_countable_range hτ hc hr hb)

/-- **Uniform integrability of a submartingale at stopping times.** Let `X` be a real submartingale
which up to time `T` is bounded below by an integrable function `Z`, for instance by a constant.
Then the values of `X` at any family of countable-range stopping times almost surely bounded by `T`
are uniformly integrable. -/
theorem Submartingale.uniformIntegrable_stoppedValue_of_countable_range [IsFiniteMeasure μ]
    {κ : Type*} (hX : Submartingale X ℱ μ) {τ : κ → Ω → WithTop ι}
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hc : ∀ k, (range (τ k)).Countable) {T : ι}
    (hb : ∀ k, ∀ᵐ ω ∂μ, τ k ω ≤ T) {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (hZX : ∀ i ≤ T, Z ≤ᵐ[μ] X i) :
    UniformIntegrable (fun k ↦ stoppedValue X (τ k)) 1 μ := by
  -- `X_τ` lies between `Z` and `E[X_T | ℱ_τ]`
  have hcond := (memLp_one_iff_integrable.2 (hX.integrable T)).uniformIntegrable_condExp le_rfl
    ENNReal.one_ne_top fun k ↦ (hτ k).measurableSpace_le
  have hUI : UniformIntegrable
      (fun k ω ↦ ‖Z ω‖ + ‖(μ[X T | (hτ k).measurableSpace]) ω‖) 1 μ :=
    (uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hZ.norm)).add
      (hcond.ae_mono (fun k ↦ integrable_condExp.norm.1) fun k ↦ ae_of_all _ fun ω ↦
        (eNorm_norm _).le)
  have hmeas (k : κ) := hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
    (hτ k) (hc k)
  refine hUI.ae_mono
    (fun k ↦ ((hmeas k).mono (hτ k).measurableSpace_le).aestronglyMeasurable) fun k ↦ ?_
  have hlow : ∀ᵐ ω ∂μ, ∀ v ∈ range (τ k), v ≤ T → Z ω ≤ X v.untopA ω := by
    refine (ae_ball_iff (hc k)).2 fun v _ ↦ ?_
    by_cases hv : v ≤ T
    · exact (hZX _ (WithTop.untopA_le hv)).mono fun ω h _ ↦ h
    · exact ae_of_all _ fun ω h ↦ absurd h hv
  filter_upwards [hlow, hb k, hX.stoppedValue_ae_le_condExp_of_le_const_of_countable_range (hτ k)
    (hc k) (hb k)] with ω h₁ h₂ h₃
  have h₁ : Z ω ≤ stoppedValue X (τ k) ω := h₁ _ (mem_range_self ω) h₂
  rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (by positivity : 0 ≤ ‖Z ω‖ + _)]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (Z ω), norm_nonneg ((μ[X T | (hτ k).measurableSpace]) ω),
      Real.norm_eq_abs (Z ω)]
  · linarith [Real.le_norm_self ((μ[X T | (hτ k).measurableSpace]) ω), norm_nonneg (Z ω)]

section OrderBot

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]
  {X : ι → Ω → ℝ} {τ : Ω → WithTop ι}

/-- Stopping a real submartingale at a countable-range stopping time preserves the submartingale
property in the original filtration. The time index may be uncountable; no path regularity or
usual-filtration hypotheses are imposed, and the stopping time may be unbounded. -/
theorem Submartingale.stoppedProcess_of_countable_range (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Submartingale (stoppedProcess X τ) ℱ μ :=
  hX.stoppedProcess_of_countable_range_of_integrable hτ hc fun i ↦
    hX.integrable_stoppedValue_of_countable_range ((isStoppingTime_const ℱ i).min hτ)
      (((countable_singleton (i : WithTop ι)).mono range_const_subset).range_comp₂ hc min)
      (fun _ ↦ bot_le) (ae_of_all _ fun _ ↦ min_le_left _ _)

/-- Stopping a real supermartingale at a countable-range stopping time preserves the
supermartingale property in the original filtration. -/
theorem Supermartingale.stoppedProcess_of_countable_range (hX : Supermartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Supermartingale (stoppedProcess X τ) ℱ μ := by
  have hneg : stoppedProcess (-X) τ = -stoppedProcess X τ := rfl
  simpa only [hneg, neg_neg] using (hX.neg.stoppedProcess_of_countable_range hτ hc).neg

/-- The indicator-stopped form appearing in `ProbabilityTheory.IsStable` and
`ProbabilityTheory.Locally`, for a real submartingale and a countable-range stopping time. On paths
stopped at the bottom time the whole process is zero. -/
theorem Submartingale.stoppedProcess_indicator_of_countable_range (hX : Submartingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    Submartingale (stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (X t)) τ) ℱ μ := by
  rw [stoppedProcess_indicator_comm']
  refine (hX.stoppedProcess_of_countable_range hτ hc).indicator (fun t ↦ ℱ.mono bot_le _ ?_)
  simpa only [Set.compl_ofPred, not_le, WithTop.coe_bot] using (hτ ⊥).compl

end OrderBot

end Real

end MeasureTheory
