/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.CountableStopping

/-!
# Martingales are characterized by their expected stopped values

For a σ-finite filtration, an adapted integrable process `X` is a martingale if and only if its
expected value `E[X_τ]` is the same for all stopping times `τ` with values in a finite set of times;
in particular `τ` does not take the value `⊤`. The time set is any linear order, or more generally
any directed partial order, and `X` takes values in a Banach space.

The converse implication needs very few stopping times. For `s ≤ t` and an event `A` known at time
`s`, the time equal to `s` on `A` and to `t` off `A` is a stopping time, and
`E[X_τ] = ∫_A X_s + ∫_{Aᶜ} X_t`. If this does not depend on `s`, `t` and `A`, then taking `A = ∅`
gives `E[X_t] = E[X_τ]`, that is `∫_A X_s = ∫_A X_t`, which is the martingale property. This is the
convenient way to prove that a process is a martingale when its stopped values are better
understood than its increments, as for the inner product of two martingales.

## Main statements

* `MeasureTheory.Martingale.integral_stoppedValue_eq_of_mem_finset`: `E[X_τ] = E[X_t]` for a
  martingale `X`, a stopping time `τ` with values in a finite set of times and any time `t`.
* `MeasureTheory.Martingale.integral_stoppedValue_eq_of_countable_range`: the same for a bounded
  stopping time with countably many values, on a linearly ordered time set.
* `MeasureTheory.StronglyAdapted.martingale_of_forall_integral_stoppedValue_piecewise`: if `X` is
  adapted and integrable and `E[X_τ]` is constant over the stopping times equal to `s` on an event
  known at time `s` and to `t ≥ s` off it, then `X` is a martingale.
* `MeasureTheory.StronglyAdapted.martingale_iff_forall_integral_stoppedValue_of_mem_finset` and
  `MeasureTheory.StronglyAdapted.martingale_iff_forall_integral_stoppedValue_of_countable_range`:
  the resulting characterizations.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter II, Proposition 3.5.

## Provenance

The use of stopping times with two values follows Mathlib's
`MeasureTheory.submartingale_of_expected_stoppedValue_mono`
(`Mathlib/Probability/Martingale/OptionalStopping.lean`, by Kexing Ying), which treats real
submartingales indexed by `ℕ`.
-/

public section

open Set

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [Nonempty ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {X : ι → Ω → E} {τ : Ω → WithTop ι}

section Forward

/-- **Optional stopping at a time with values in a finite set**: the expected value of a martingale
at a stopping time with values in a finite set of times is its expected value at any fixed time.
The time set is a directed partial order. -/
theorem Martingale.integral_stoppedValue_eq_of_mem_finset [PartialOrder ι] [IsDirectedOrder ι]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) {s : Finset ι} (hs : ∀ ω, τ ω ∈ WithTop.some '' (s : Set ι))
    (t : ι) : ∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X t ω ∂μ := by
  classical
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE]
  have hc : (range τ).Countable :=
    ((s.finite_toSet.image _).subset (range_subset_iff.2 hs)).countable
  have hmeas (i : ι) : MeasurableSet[ℱ i] {ω | τ ω = i} :=
    hτ.measurableSet_eq_of_countable_range hc i
  -- the integral at `τ` is computed on the level sets of `τ`
  have hsum (Y : ι → Ω → E) (hY : ∀ i, Integrable (Y i) μ) :
      ∫ ω, stoppedValue Y τ ω ∂μ = ∑ i ∈ s, ∫ ω in {ω | τ ω = i}, Y i ω ∂μ := by
    simp only [stoppedValue_eq_of_mem_finset hs, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hY i).indicator (ℱ.le i _ (hmeas i))]
    exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (ℱ.le i _ (hmeas i))
  obtain ⟨T, hT⟩ := (insert t s).exists_le
  calc
    ∫ ω, stoppedValue X τ ω ∂μ = ∑ i ∈ s, ∫ ω in {ω | τ ω = i}, X T ω ∂μ := by
      rw [hsum X hX.integrable]
      exact Finset.sum_congr rfl fun i hi ↦
        hX.setIntegral_eq (hT i (Finset.mem_insert_of_mem hi)) (hmeas i)
    _ = ∫ ω, X T ω ∂μ := (hsum (fun _ ↦ X T) fun _ ↦ hX.integrable T).symm
    _ = ∫ ω, X t ω ∂μ := by
      simpa using (hX.setIntegral_eq (hT t (Finset.mem_insert_self t s)) .univ).symm

/-- **Optional stopping at a bounded time with countably many values**: the expected value of a
martingale at such a stopping time is its expected value at any fixed time. The filtration is
σ-finite; no regularity of the paths and no topology on the time set are assumed. -/
theorem Martingale.integral_stoppedValue_eq_of_countable_range [LinearOrder ι]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι} (hT : ∀ ω, τ ω ≤ T) (t : ι) :
    ∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X t ω ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE]
  have := hτ.sigmaFinite_stopping_time_of_countable_range (μ := μ) hc
  rw [integral_congr_ae (hX.stoppedValue_ae_eq_condExp_of_countable_range_of_le_const hτ hc hT),
    integral_condExp hτ.measurableSpace_le]
  simpa using hX.integral_stoppedValue_eq_of_mem_finset (isStoppingTime_const ℱ T) (s := {T})
    (by simp) t

end Forward

namespace StronglyAdapted

variable [CompleteSpace E]

open scoped Classical in
/-- **Two-valued stopping times detect martingales**: an adapted integrable process `X` whose
expected value is the same constant at every stopping time equal to `s` on an event `A` known at
time `s` and to `t ≥ s` off `A` is a martingale. -/
theorem martingale_of_forall_integral_stoppedValue_piecewise [Preorder ι] {ℱ : Filtration ι m}
    [SigmaFiniteFiltration μ ℱ] (hX : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) μ) {c : E}
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      ∫ ω, stoppedValue X (A.piecewise (fun _ ↦ (s : WithTop ι)) fun _ ↦ (t : WithTop ι)) ω ∂μ
        = c) :
    Martingale X ℱ μ := by
  refine (hX.martingale_iff_setIntegral_eq hint).2 fun s t hst A hA ↦ ?_
  have hA' := ℱ.le s _ hA
  have hτ := h s t hst A hA
  have ht := h t t le_rfl ∅ (@MeasurableSet.empty _ (ℱ t))
  rw [stoppedValue_piecewise_const, integral_piecewise hA' (hint s).integrableOn
    (hint t).integrableOn] at hτ
  rw [piecewise_empty, stoppedValue_const, ← integral_add_compl hA' (hint t)] at ht
  exact add_right_cancel (hτ.trans ht.symm)

/-- An adapted integrable process is a martingale if and only if its expected value at every
stopping time with values in a finite set of times, hence never equal to `⊤`, is its expected value
at a fixed time `t₀`. -/
theorem martingale_iff_forall_integral_stoppedValue_of_mem_finset [PartialOrder ι]
    [IsDirectedOrder ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) μ) (t₀ : ι) :
    Martingale X ℱ μ ↔ ∀ (τ : Ω → WithTop ι) (s : Finset ι), IsStoppingTime ℱ τ →
      (∀ ω, τ ω ∈ WithTop.some '' (s : Set ι)) →
      ∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X t₀ ω ∂μ := by
  classical
  refine ⟨fun h τ s hτ hs ↦ h.integral_stoppedValue_eq_of_mem_finset hτ hs t₀, fun h ↦ ?_⟩
  refine hX.martingale_of_forall_integral_stoppedValue_piecewise hint
    (c := ∫ ω, X t₀ ω ∂μ) fun s t hst A hA ↦ ?_
  convert h _ {s, t} (isStoppingTime_piecewise_const hst hA) fun ω ↦ ?_
  by_cases hω : ω ∈ A <;> simp [hω]

/-- An adapted integrable process is a martingale if and only if its expected value at every bounded
stopping time with countably many values is its expected value at a fixed time `t₀`. If the time
set is countable, these are all the bounded stopping times. -/
theorem martingale_iff_forall_integral_stoppedValue_of_countable_range [LinearOrder ι]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) μ) (t₀ : ι) :
    Martingale X ℱ μ ↔ ∀ τ : Ω → WithTop ι, IsStoppingTime ℱ τ → (range τ).Countable →
      (∃ T : ι, ∀ ω, τ ω ≤ T) → ∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X t₀ ω ∂μ := by
  refine ⟨fun h τ hτ hc ⟨_, hT⟩ ↦ h.integral_stoppedValue_eq_of_countable_range hτ hc hT t₀,
    fun h ↦ ?_⟩
  refine (hX.martingale_iff_forall_integral_stoppedValue_of_mem_finset hint t₀).2 fun τ s hτ hs ↦ ?_
  refine h τ hτ ((s.finite_toSet.image _).subset (range_subset_iff.2 hs)).countable ?_
  obtain ⟨T, hT⟩ := s.exists_le
  refine ⟨T, fun ω ↦ ?_⟩
  obtain ⟨i, hi, hiω⟩ := hs ω
  exact hiω ▸ WithTop.coe_le_coe.2 (hT i hi)

end StronglyAdapted

end MeasureTheory
