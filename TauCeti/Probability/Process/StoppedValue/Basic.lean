/-
Copyright (c) 2023 Rémy Degenne, 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Function.Piecewise
public import TauCeti.Data.Set.Countable
import TauCeti.Data.Set.FiniteExhaustion
import TauCeti.Probability.Process.Stopping

/-!
# Measurability of stopped values

For a process `u` and a random time `τ : Ω → WithTop ι`, Mathlib's `stoppedValue u τ` is the value
`u (τ ω) ω`, with an arbitrary index used where `τ ω = ⊤`. Mathlib proves that it is measurable
for the σ-algebra of a stopping time when `u` is progressively measurable with values in a
pseudo-metrizable Borel space (`MeasureTheory.measurable_stoppedValue`).

When time is countable, neither progressive measurability nor a topology on the values is needed:
the stopped value is pieced together from the countably many events `{τ = i}`, as recorded by the
preimage decomposition `MeasureTheory.stoppedValue_preimage_eq`. This file proves that

* `stoppedValue u τ` is measurable whenever `τ` and every `u i` are
  (`MeasureTheory.measurable_stoppedValue_of_countable`), which applies to processes, such as the
  shifted paths of a chain, that are not adapted to the filtration of `τ`;
* `stoppedValue u τ` is measurable for the σ-algebra of the stopping time `τ` whenever `u` is
  adapted in the measurable sense (`MeasureTheory.Adapted.measurable_stoppedValue`).

These are the measurability facts needed to state the strong Markov property of a chain with values
in an arbitrary measurable space.

Even for uncountable time, a random time with countable range and measurable level sets—in
particular any countable-range stopping time, whose infinite level set belongs to the stopping
σ-algebra by `MeasureTheory.IsStoppingTime.measurableSet_eq_top_of_countable_range`—makes the
stopped value of a coordinatewise measurable process measurable in the ambient σ-algebra
(`MeasureTheory.IsStoppingTime.measurable_stoppedValue_of_countable_range`), and permits strongly
measurable gluing for adapted processes without any topology on time and without a separability
assumption or any algebraic structure on the values. Capping such a time at each deterministic
horizon shows that a strongly adapted process remains strongly adapted after stopping, including on
a raw filtration. Events known at such a time `τ` are known at `min τ σ` once restricted to
`{τ < σ}`
(`MeasureTheory.IsStoppingTime.measurableSet_inter_lt_of_countable_range`), and also once restricted
to `{τ ≤ σ}` if each event `{σ < i}` is known at time `i` and the event where both times are
infinite is measurable for `⨆ i, ℱ i`
(`MeasureTheory.IsStoppingTime.measurableSet_inter_le_of_countable_range`), again with no topology
on time. For such `τ` and `σ`, an integrable variable known at `τ` is unchanged on `{τ ≤ σ}` by
conditioning on the past of `σ`
(`MeasureTheory.condExp_stopping_time_ae_eq_restrict_le_of_countable_range`). If moreover `σ` has
countable range, conditioning a variable known at `τ` on the past of `σ` or of `min σ τ` gives the
same result (`MeasureTheory.condExp_min_stopping_time_ae_eq_of_countable_range`).

Stopping commutes with inner products of processes (`MeasureTheory.stoppedValue_inner`,
`MeasureTheory.stoppedProcess_inner`).

For restarted increments `u (τ + t) - u τ`,
`MeasureTheory.stoppedValue_add_const_sub_stoppedValue`,
`MeasureTheory.stoppedValue_add_const_sub_stoppedValue_of_eq_top`, and
`MeasureTheory.continuous_stoppedValue_add_const_sub_stoppedValue` relate the difference of stopped
values to the stopped increment family on `{τ ≠ ⊤}`, record its vanishing at `⊤`, and show that it
preserves pathwise continuity.

For everywhere-continuous processes with coordinatewise strongly measurable evaluations on a
second-countable metrizable ordered Borel time domain, evaluating `stoppedValue` at any measurable
random time yields a strongly measurable map
(`MeasureTheory.stronglyMeasurable_stoppedValue_of_continuous`), with no filtration, stopping-time,
or Borel state-space assumption.

More generally, sampling along a random time reduces to sets: if the event that `τ` is finite and
`(τ ω, ω) ∈ B` is `m'`-measurable for every `m`-measurable `B ⊆ ι × Ω`, then for every `m`-strongly
measurable `f` the function equal to `f (τ ω, ω)` on `{τ ≠ ⊤}` and to `0` elsewhere is `m'`-strongly
measurable (`MeasureTheory.stronglyMeasurable_indicator_comp_of_measurableSet`).

If a process is bounded by `a` before a random time `τ`, the norm of the process stopped at `τ` is
at each time at most the maximum of `a` and its norm at any later time
(`MeasureTheory.eNorm_stoppedProcess_le_max`), and its supremum up to time `t` is at most `a` plus
the norm of the value at `min τ t` (`MeasureTheory.iSup_eNorm_stoppedProcess_le_add`). Without any
bound, the supremum up to time `t` of the norm of the process stopped at `τ` is the supremum of the
norm of the process up to time `min t τ` (`MeasureTheory.biSup_eNorm_stoppedProcess`).

For a strongly progressive process on a second-countable linear order, the stopped value at any
stopping time is strongly measurable for the σ-algebra of that stopping time
(`MeasureTheory.IsStronglyProgressive.stronglyMeasurable_stoppedValue`). If only the process
stopped at a stopping time `τ` is strongly adapted, with pseudo-metrizable values on a linear order,
then the value of the process at `min τ σ` is strongly measurable for the σ-algebra of `min τ σ`,
for every finite stopping time `σ` with countable range
(`MeasureTheory.StronglyAdapted.stronglyMeasurable_stoppedValue_min_of_stoppedProcess`).

Two processes which are
almost everywhere equal at each time have almost everywhere equal values at a random time with
countable range (`MeasureTheory.stoppedValue_ae_eq_of_countable_range`). If the process has almost
everywhere strongly measurable values and the level sets of such a time are null-measurable, then
the stopped value is almost everywhere strongly measurable
(`MeasureTheory.aestronglyMeasurable_stoppedValue_of_countable_range_of_nullMeasurableSet_eq`), in
particular if the time is almost everywhere measurable
(`AEMeasurable.aestronglyMeasurable_stoppedValue_of_countable_range`).

For a random time with countable time set and measurable level sets, the integral of a stopped
value over the part of a measurable set `A` where the time is finite is the sum of the integrals
over the pieces `A ∩ {τ = j}` (`MeasureTheory.setLIntegral_stoppedValue_eq_tsum`), and Markov's
inequality holds for stopped values of processes that are only a.e. measurable
(`MeasureTheory.mul_measure_inter_le_setLIntegral_stoppedValue`).

For integer time, a stopping time `τ ≥ k` on an `ℱₖ`-measurable set `A` is finite on `A` exactly
on the disjoint `ℱ_{k+i}`-measurable sets `A ∩ {τ = k + i}`, `i : ℕ`
(`MeasureTheory.inter_setOf_ne_top_eq_iUnion_inter_setOf_eq_add`,
`MeasureTheory.pairwise_disjoint_inter_setOf_eq_add`,
`MeasureTheory.IsStoppingTime.measurableSet_inter_eq_add`), and the integral decomposition is
indexed by these pieces (`MeasureTheory.setLIntegral_stoppedValue_eq_tsum_add`).

A countable-range stopping time bounded by `T` is the pointwise stationary limit of stopping times
with finitely many values (`MeasureTheory.IsStoppingTime.exists_seq_mem_finset_of_countable_range`).
This reduces statements about countable-range stopping times to inductions over a finite set of
times. A measure which is σ-finite at every time of the filtration is σ-finite on the σ-algebra of a
countable-range stopping time
(`MeasureTheory.IsStoppingTime.sigmaFinite_stopping_time_of_countable_range`).

For an `ℕ∞`-valued random time `τ`, a sequence `g` stopped at `min τ n` is `g 0` plus the sum of
the increments `g (m + 1) - g m` over the times `m < n` with `m < τ`
(`MeasureTheory.apply_toNat_min_eq_add_sum_indicator`).

The value of a progressive process with almost surely nondecreasing paths at a stopping time which
is almost surely between `r` and `T` lies between its values at `r` and at `T`, so it is integrable
as soon as these two are
(`MeasureTheory.IsStronglyProgressive.integrable_stoppedValue_of_ae_monotone`).

A random time may be infinite, and then `X_τ 1_{τ < ∞}` is the meaningful value of a process `X` at
`τ`. For a measurable `τ`, a bounded strongly measurable process and a finite measure this variable
is integrable (`MeasureTheory.integrable_indicator_stoppedValue_of_norm_le`). Restricting `τ` to an
event `A` multiplies it by the indicator of `A`
(`MeasureTheory.indicator_stoppedValue_piecewise_top`). For the product of a scalar process and a
process, it is the product of the two values (`MeasureTheory.indicator_stoppedValue_smul`).

Let the measure be σ-finite on every σ-algebra of a filtration `𝓕`, and let `τ` be a stopping time
with countable range. If `X_τ 1_{τ < ∞}` and, for every finite value `t` of `τ`, the variables `X_t`
are integrable, then the conditional expectation of `X_τ 1_{τ < ∞}` given `𝓕_τ` is `Y_τ 1_{τ < ∞}`
for any process `Y` with `Y_t = E[X_t | 𝓕_t]` almost surely for every finite value `t` of `τ`
(`MeasureTheory.IsStoppingTime.indicator_stoppedValue_ae_eq_condExp_of_countable_range`). More
generally, `𝓕_τ` and the `𝓕_t` can be replaced by sub-σ-algebras `G` and `G' t` of the ambient
σ-algebra on which the measure is σ-finite, for a random time `τ` with countable range, if for every
finite time `t` the event `{τ = t}` belongs to both `G` and `G' t` and their traces on it agree
(`MeasureTheory.indicator_stoppedValue_ae_eq_condExp_of_countable_range`).

The sum over a finite set of times `i` of functions `f i`, each restricted to the event `{τ = i}`,
is `f_τ 1_{τ < ∞}` if the set contains the finite values of `τ`
(`MeasureTheory.sum_indicator_eq_recTopCoe`).

On the event that a stopping time `τ` is infinite, `𝓕_τ` is the σ-algebra generated by the whole
filtration (`MeasureTheory.IsStoppingTime.measurableSet_inter_eq_top_iff`).

## Provenance

`MeasureTheory.integrable_indicator_stoppedValue_of_norm_le` is adapted from
`integrable_indicator_stoppedValue_of_bdd`, and `MeasureTheory.indicator_stoppedValue_piecewise_top`
from a step of the proof of `ProjectionSetting.IsAdmissible.isProjection_iff_integral_eq`, in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/Projection.lean` by Rémy Degenne.

The proofs of `MeasureTheory.condExp_stopping_time_ae_eq_restrict_le_of_countable_range` and
`MeasureTheory.condExp_min_stopping_time_ae_eq_of_countable_range` adapt those of Rémy Degenne in
Mathlib's `Mathlib.Probability.Martingale.OptionalSampling`, where the random variable is the value
at `τ` of a martingale indexed by a locally finite order.

The statement of `MeasureTheory.stronglyMeasurable_indicator_comp_of_measurableSet` is adapted from
the file `BrownianMotion/GeneralTheory/Optional.lean` by Rémy Degenne in the same repository, at the
same commit and under the same license. The proof is new.
-/

public section

open Filter

namespace MeasureTheory

/-- On the event that a stopping time `τ` is infinite, the σ-algebra of `τ` is the σ-algebra
generated by the whole filtration. This is the counterpart at `⊤` of
`MeasureTheory.IsStoppingTime.measurableSet_inter_eq_iff`. -/
theorem IsStoppingTime.measurableSet_inter_eq_top_iff {Ω ι : Type*} [Preorder ι]
    {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ)
    (s : Set Ω) :
    MeasurableSet[hτ.measurableSpace] (s ∩ {ω | τ ω = ⊤}) ↔
      MeasurableSet[⨆ i, ℱ i] (s ∩ {ω | τ ω = ⊤}) := by
  refine ⟨fun h ↦ hτ.measurableSpace_le' _ h, fun h ↦ ⟨h, fun i ↦ ?_⟩⟩
  have hempty : s ∩ {ω | τ ω = ⊤} ∩ {ω | τ ω ≤ i} = ∅ := by
    ext ω
    cases hω : τ ω <;> simp [hω]
  rw [hempty]
  exact @MeasurableSet.empty _ (ℱ i)

/-- If a random time `τ` has countable range and its level sets `{τ = i}` at the finite times `i`
are measurable, then its infinite level set `{τ = ⊤}` is measurable. -/
theorem measurableSet_eq_top_of_countable_range {Ω ι : Type*} {G : MeasurableSpace Ω}
    {τ : Ω → WithTop ι} (hc : (Set.range τ).Countable)
    (hτ : ∀ i : ι, MeasurableSet {ω | τ ω = i}) : MeasurableSet {ω | τ ω = ⊤} := by
  have hR : {i : ι | (i : WithTop ι) ∈ Set.range τ}.Countable :=
    hc.preimage WithTop.coe_injective
  have htop : {ω | τ ω = ⊤} =
      (⋃ i ∈ {i : ι | (i : WithTop ι) ∈ Set.range τ}, {ω | τ ω = i})ᶜ := by
    ext ω
    cases h : τ ω with
    | top => simp [h]
    | coe i => simpa [h] using (⟨ω, h⟩ : ∃ y, τ y = (i : WithTop ι))
  rw [htop]
  exact (MeasurableSet.biUnion hR fun i _ ↦ hτ i).compl

/-- At a stopping time `τ` with countable range over a partial order, the infinite level set
`{ω | τ ω = ⊤}` is measurable with respect to the stopping σ-algebra `hτ.measurableSpace`. -/
theorem IsStoppingTime.measurableSet_eq_top_of_countable_range {Ω ι : Type*} [PartialOrder ι]
    {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ)
    (hc : (Set.range τ).Countable) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω = ⊤} := by
  refine MeasureTheory.measurableSet_eq_top_of_countable_range hc fun i ↦ ?_
  rw [← Set.univ_inter {ω | τ ω = i}, hτ.measurableSet_inter_eq_iff, Set.univ_inter]
  exact hτ.measurableSet_eq_of_countable_range hc i

variable {Ω ι β : Type*} [Nonempty ι] {m : MeasurableSpace Ω} {u : ι → Ω → β}
  {τ : Ω → WithTop ι}

/-- On a finite-time slice, the stopped value is the value of the process at that time. -/
theorem stoppedValue_of_eq {i : ι} {ω : Ω} (h : τ ω = i) :
    stoppedValue u τ ω = u i ω := by
  simp [stoppedValue, h]

/-- The stopped value at a finite random time `σ` is the value of the process at time `σ`. -/
@[simp]
theorem stoppedValue_coe (u : ι → Ω → β) (σ : Ω → ι) :
    stoppedValue u (fun ω ↦ (σ ω : WithTop ι)) = fun ω ↦ u (σ ω) ω :=
  funext fun _ ↦ stoppedValue_of_eq rfl

/-- The stopped value of the positive part of a process is the positive part of its stopped
value. -/
@[simp]
theorem stoppedValue_posPart [Lattice β] [AddGroup β] :
    stoppedValue u⁺ τ = (stoppedValue u τ)⁺ := by
  funext ω
  simp only [stoppedValue, Pi.posPart_apply]

/-- The stopped value of the pointwise maximum of two processes is the maximum of their stopped
values. -/
@[simp]
theorem stoppedValue_sup [Max β] {v : ι → Ω → β} :
    stoppedValue (u ⊔ v) τ = stoppedValue u τ ⊔ stoppedValue v τ :=
  rfl

/-- Capping a random time at a time `T` which almost surely bounds it does not change the stopped
value, up to a null set. -/
theorem stoppedValue_min_const_ae_eq [LinearOrder ι] {μ : Measure Ω} {T : ι}
    (hb : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    stoppedValue u (fun ω ↦ min (τ ω) T) =ᵐ[μ] stoppedValue u τ := by
  filter_upwards [hb] with ω hω
  simp only [stoppedValue, min_eq_left hω]

/-- Where the stopping time equals `t`, the stopped process at time `i` is the process at time
`min t i`, read in `ι` with `min ⊤ i = i`. -/
theorem stoppedProcess_of_eq [LinearOrder ι] {f : ι → Ω → β} {i : ι} {ω : Ω} {t : WithTop ι}
    (h : τ ω = t) : stoppedProcess f τ i ω = f (min (t.untopD i) i) ω := by
  cases t using WithTop.recTopCoe with
  | top => rw [stoppedProcess_eq_of_le (h ▸ le_top), WithTop.untopD_top, min_self]
  | coe j =>
    rw [WithTop.untopD_coe]
    rcases le_total j i with hji | hij
    · simp [stoppedProcess, h, ← WithTop.coe_min, min_eq_left hji, min_eq_right hji]
    · simp [stoppedProcess, h, ← WithTop.coe_min, min_eq_left hij, min_eq_right hij]

/-- On a finite-time slice of a random time with values in `WithTop ℕ`, the stopped value is the
value of the process at that time, with the time cast to `WithTop ℕ` as a natural number. -/
theorem stoppedValue_of_eq_natCast {u : ℕ → Ω → β} {τ : Ω → WithTop ℕ} {n : ℕ} {ω : Ω}
    (h : τ ω = n) : stoppedValue u τ ω = u n ω :=
  stoppedValue_of_eq (h.trans (Nat.cast_withTop n))

/-- If the extended norm of `u` at time `j` is at most `a` as soon as `j < τ ω`, then the stopped
value at `j` has extended norm at most the maximum of `a` and the extended norm of the stopped value
at any later time `k`: from the time `τ ω` on, the stopped process is constant. -/
theorem eNorm_stoppedProcess_le_max [LinearOrder ι] [ENorm β] {j k : ι} {ω : Ω} {a : ENNReal}
    (ha : j < τ ω → ‖u j ω‖ₑ ≤ a) (hjk : j ≤ k) :
    ‖stoppedProcess u τ j ω‖ₑ ≤ max a ‖stoppedProcess u τ k ω‖ₑ := by
  rcases le_or_gt (τ ω) j with h | h
  · rw [stoppedProcess_eq_of_ge h, stoppedProcess_eq_of_ge (h.trans (WithTop.coe_le_coe.2 hjk))]
    exact le_max_right _ _
  · rw [stoppedProcess_eq_of_le h.le]
    exact (ha h).trans (le_max_left _ _)

/-- If `‖u s ω‖ ≤ a` for all `s < τ ω`, the supremum over the times `s ≤ t` of the norm of `u`
stopped at `τ` is at most `a` plus the norm of the value at `min τ t`: only the value at `τ` is not
controlled by `a`. -/
theorem iSup_eNorm_stoppedProcess_le_add [LinearOrder ι] [ENorm β] {t : ι} {ω : Ω}
    {a : ENNReal}
    (ha : ∀ s : ι, s < τ ω → ‖u s ω‖ₑ ≤ a) :
    ⨆ s ≤ t, ‖stoppedProcess u τ s ω‖ₑ ≤ a + ‖stoppedValue u (fun ω ↦ min (τ ω) t) ω‖ₑ := by
  simp only [min_comm (τ _), ← stoppedProcess_eq_stoppedValue_apply]
  exact iSup₂_le fun s hs ↦ (eNorm_stoppedProcess_le_max (ha s) hs).trans
    (max_le_add_of_nonneg zero_le zero_le)

/-- The running supremum at time `t` of the norm of the process stopped at `τ` is the running
supremum of the norm of the process at time `min t τ`. -/
theorem biSup_eNorm_stoppedProcess [LinearOrder ι] [ENorm β] (u : ι → Ω → β) (τ : Ω → WithTop ι)
    (t : ι) (ω : Ω) :
    ⨆ s ≤ t, ‖stoppedProcess u τ s ω‖ₑ = ⨆ s ≤ (min (t : WithTop ι) (τ ω)).untopA, ‖u s ω‖ₑ := by
  have hne (s : ι) : min (s : WithTop ι) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (iSup₂_le fun s hs ↦ ?_)
  · refine le_iSup₂_of_le (min (s : WithTop ι) (τ ω)).untopA ?_ le_rfl
    exact WithTop.untopA_mono (hne t) (min_le_min_right _ (WithTop.coe_le_coe.2 hs))
  · rw [WithTop.le_untopA_iff (hne t), le_min_iff] at hs
    refine le_iSup₂_of_le s (WithTop.coe_le_coe.1 hs.1) ?_
    rw [stoppedProcess_eq_of_le hs.2]

/-- On the finite-time event `{τ ≠ ⊤}`, subtracting the stopped value from the stopped value at a
translated time agrees with sampling the shifted increment process at `τ`. -/
theorem stoppedValue_add_const_sub_stoppedValue [Add ι] [Sub β] (t : ι) {ω : Ω} (h : τ ω ≠ ⊤) :
    stoppedValue u (fun ω' ↦ τ ω' + t) ω - stoppedValue u τ ω =
      stoppedValue (fun s ω' ↦ u (s + t) ω' - u s ω') τ ω := by
  cases hτ : τ ω with
  | top => exact absurd hτ h
  | coe s => simp [stoppedValue, hτ, ← WithTop.coe_add]

/-- At an infinite stopping time, translating the time by a finite increment leaves both stopped
values at the fallback index, so their difference vanishes. -/
theorem stoppedValue_add_const_sub_stoppedValue_of_eq_top [Add ι] [AddGroup β] (t : ι) {ω : Ω}
    (h : τ ω = ⊤) :
    stoppedValue u (fun ω' ↦ τ ω' + t) ω - stoppedValue u τ ω = 0 := by
  simp [stoppedValue, h]

/-- If `u · ω` is continuous, then for fixed `ω` the restarted increment path
`t ↦ stoppedValue u (fun ω' ↦ τ ω' + t) ω - stoppedValue u τ ω` is continuous: it shifts and
recenters `u · ω` when `τ ω` is finite and vanishes identically when `τ ω = ⊤`. -/
theorem continuous_stoppedValue_add_const_sub_stoppedValue [TopologicalSpace ι] [Add ι]
    [ContinuousAdd ι] [TopologicalSpace β] [AddGroup β] [ContinuousSub β] (τ : Ω → WithTop ι)
    {ω : Ω} (hu : Continuous (u · ω)) :
    Continuous (fun t : ι ↦ stoppedValue u (fun ω' ↦ τ ω' + t) ω - stoppedValue u τ ω) := by
  cases h : τ ω with
  | top =>
    simpa only [stoppedValue_add_const_sub_stoppedValue_of_eq_top _ h] using continuous_const
  | coe s =>
    have heq :
        (fun t : ι ↦ stoppedValue u (fun ω' ↦ τ ω' + t) ω - stoppedValue u τ ω) =
          fun t ↦ u (s + t) ω - u s ω :=
      funext fun t ↦
        (stoppedValue_add_const_sub_stoppedValue (u := u) (τ := τ) t
          (h ▸ WithTop.coe_ne_top)).trans (stoppedValue_of_eq h)
    rw [heq]
    exact (hu.comp (continuous_const.add continuous_id)).sub continuous_const

/-- The preimage of a set under a stopped value, decomposed along the values of the stopping
time. -/
theorem stoppedValue_preimage_eq (t : Set β) :
    stoppedValue u τ ⁻¹' t =
      (⋃ i : ι, {ω | τ ω = i} ∩ u i ⁻¹' t) ∪
        ({ω | τ ω = ⊤} ∩ u (⊤ : WithTop ι).untopA ⁻¹' t) := by
  ext ω
  simp only [stoppedValue, Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  cases h : τ ω with
  | top => simp
  | coe i => simp

omit [Nonempty ι] in
/-- A random time that never takes the value `⊤` is covered by its finite level sets. -/
theorem iUnion_setOf_eq_coe_eq_univ (hτ : ∀ ω, τ ω ≠ ⊤) : ⋃ i : ι, {ω | τ ω = i} = Set.univ :=
  Set.iUnion_eq_univ_iff.2 fun ω ↦ (WithTop.ne_top_iff_exists.1 (hτ ω)).imp fun _ ↦ Eq.symm

/-- Let `s` be a finite set which contains the value `τ ω` if it is finite. The sum over `i ∈ s` of
the functions `f i`, each restricted to the level set `{τ = i}`, is at `ω` the term `f (τ ω) ω`, or
`0` if `τ ω = ⊤`. If `τ` is finite everywhere, see `MeasureTheory.stoppedValue_eq_of_mem_finset`. -/
theorem sum_indicator_eq_recTopCoe {ι Ω M : Type*} [AddCommMonoid M] {τ : Ω → WithTop ι}
    {s : Finset ι} {ω : Ω} (hs : ∀ i : ι, τ ω = i → i ∈ s) (f : ι → Ω → M) :
    ∑ i ∈ s, {ω | τ ω = i}.indicator (f i) ω = (τ ω).recTopCoe 0 (f · ω) := by
  classical
  cases h : τ ω with
  | top => exact Finset.sum_eq_zero fun i _ ↦ by simp [h]
  | coe r =>
    rw [Finset.sum_eq_single_of_mem r (hs r h) fun i _ hi ↦ by simp [h, hi.symm]]
    simp [h]

/-- Sampling along a random time `τ` reduces to sets: if for every `mp`-measurable `B ⊆ ι × Ω` the
event that `τ` is finite and `(τ ω, ω) ∈ B` is `m'`-measurable, then for every `mp`-strongly
measurable `f` the function equal to `f (τ ω, ω)` on `{τ ≠ ⊤}` and to `0` elsewhere is
`m'`-strongly measurable. No measurability of `τ` and no metrizability of the values is assumed. -/
theorem stronglyMeasurable_indicator_comp_of_measurableSet {E : Type*} [TopologicalSpace E]
    [Zero E] {mp : MeasurableSpace (ι × Ω)} {m' : MeasurableSpace Ω}
    (h : ∀ B, MeasurableSet[mp] B →
      MeasurableSet[m'] {ω | ∃ t : ι, (t : WithTop ι) = τ ω ∧ (t, ω) ∈ B})
    {f : ι × Ω → E} (hf : StronglyMeasurable[mp] f) :
    StronglyMeasurable[m'] ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ f ((τ ω).untopA, ω)) := by
  have hs : MeasurableSet[m'] {ω | τ ω ≠ ⊤} := by
    simpa [WithTop.ne_top_iff_exists] using h Set.univ .univ
  -- on the event `{τ ≠ ⊤}` the sampling map is measurable, since the preimage of `B` is the trace
  -- of the event in the hypothesis
  have hg : Measurable[Subtype.instMeasurableSpace, mp]
      fun ω : {ω | τ ω ≠ ⊤} ↦ ((τ ω).untopA, (ω : Ω)) := by
    refine fun B hB ↦ ⟨_, h B hB, ?_⟩
    ext ⟨ω, hω⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    simp [← ht]
  classical
  rw [← Set.piecewise_eq_indicator]
  refine stronglyMeasurable_of_restrict_of_restrict_compl hs ?_ ?_
  · rw [Set.domRestrict_piecewise]
    exact hf.comp_measurable hg
  · rw [Set.domRestrict_piecewise_compl]
    exact stronglyMeasurable_const

/-- The level-set partition used to glue stopped values. -/
private noncomputable def stoppedValuePartition (τ : Ω → WithTop ι) :
    IndexedPartition (fun v : Set.range τ => {ω | τ ω = v.val}) where
  eq_of_mem := fun hv hw => Subtype.ext (hv.symm.trans hw)
  some := fun v => v.property.choose
  some_mem := fun v => v.property.choose_spec
  index := fun ω => ⟨τ ω, ω, rfl⟩
  mem_index := fun _ => rfl

private theorem stoppedValue_eq_partition (ω : Ω) :
    stoppedValue u τ ω = u ((stoppedValuePartition τ).index ω).val.untopA ω := by
  have h := Set.mem_ofPred_eq.mp ((stoppedValuePartition τ).mem_index ω)
  simp only [stoppedValue, h]

section Inner

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The stopped value of a process of inner products is the inner product of the stopped values. -/
@[simp]
theorem stoppedValue_inner (M N : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedValue (fun t ω ↦ inner 𝕜 (M t ω) (N t ω)) τ =
      fun ω ↦ inner 𝕜 (stoppedValue M τ ω) (stoppedValue N τ ω) := rfl

/-- Stopping a process of inner products gives the inner products of the stopped processes. -/
@[simp]
theorem stoppedProcess_inner [LinearOrder ι] (M N : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess (fun t ω ↦ inner 𝕜 (M t ω) (N t ω)) τ =
      fun t ω ↦ inner 𝕜 (stoppedProcess M τ t ω) (stoppedProcess N τ t ω) := rfl

end Inner

/-- If two processes are almost everywhere equal at each time, then so are their values at a random
time with countable range. No measurability is needed. -/
theorem stoppedValue_ae_eq_of_countable_range {μ : Measure Ω} {v : ι → Ω → β}
    (h : ∀ i, u i =ᵐ[μ] v i) (hc : (Set.range τ).Countable) :
    stoppedValue u τ =ᵐ[μ] stoppedValue v τ := by
  filter_upwards [(ae_ball_iff hc).2 fun i _ ↦ h i.untopA] with ω hω using
    hω (τ ω) (Set.mem_range_self ω)

/-- At a random time with countable range whose level sets are null-measurable, the stopped value of
a process with almost everywhere strongly measurable values is almost everywhere strongly
measurable. Neither a topology on time nor adaptation of the process is required. -/
theorem aestronglyMeasurable_stoppedValue_of_countable_range_of_nullMeasurableSet_eq
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] {μ : Measure Ω}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hc : (Set.range τ).Countable)
    (hτ : ∀ v ∈ Set.range τ, NullMeasurableSet {ω | τ ω = v} μ) :
    AEStronglyMeasurable (stoppedValue u τ) μ := by
  have := hc.to_subtype
  have h_univ : ⋃ v : Set.range τ, {ω | τ ω = v.val} = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun ω ↦ ⟨⟨τ ω, Set.mem_range_self ω⟩, rfl⟩
  rw [← Measure.restrict_univ (μ := μ), ← h_univ, aestronglyMeasurable_iUnion_iff]
  -- on the level set of `v`, the stopped value is the value at the time `v`
  refine fun v ↦ (hu v.val.untopA).restrict.congr ?_
  filter_upwards [ae_restrict_mem₀ (hτ v.val v.property)] with ω (hω : τ ω = v.val)
  rw [stoppedValue, hω]

/-- At an almost everywhere measurable random time with countable range, the stopped value of a
process with almost everywhere strongly measurable values is almost everywhere strongly measurable.
Neither a topology on time nor adaptation of the process is required. -/
theorem _root_.AEMeasurable.aestronglyMeasurable_stoppedValue_of_countable_range
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace (WithTop ι)]
    [MeasurableSingletonClass (WithTop ι)] {μ : Measure Ω} (hτ : AEMeasurable τ μ)
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hc : (Set.range τ).Countable) :
    AEStronglyMeasurable (stoppedValue u τ) μ :=
  aestronglyMeasurable_stoppedValue_of_countable_range_of_nullMeasurableSet_eq hu hc
    fun v _ ↦ hτ.nullMeasurableSet_preimage (measurableSet_singleton v)

variable [MeasurableSpace β]

/-- At a random time with countable range whose level sets are measurable, the stopped value of a
coordinatewise measurable process is measurable. Neither a topology on time nor adaptation of the
process is required. -/
theorem measurable_stoppedValue_of_countable_range_of_measurableSet_eq
    (hu : ∀ i, Measurable (u i)) (hc : (Set.range τ).Countable)
    (hτ : ∀ v ∈ Set.range τ, MeasurableSet {ω | τ ω = v}) :
    Measurable (stoppedValue u τ) := by
  intro t ht
  have hpre : stoppedValue u τ ⁻¹' t =
      ⋃ v ∈ Set.range τ, {ω | τ ω = v} ∩ u v.untopA ⁻¹' t := by
    ext ω
    simp only [stoppedValue, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨τ ω, ⟨ω, rfl⟩, rfl, h⟩,
      fun ⟨v, _, hv, h⟩ => by simpa only [hv] using h⟩
  rw [hpre]
  exact MeasurableSet.biUnion hc fun v hv => (hτ v hv).inter (hu v.untopA ht)

/-- At a measurable random time with countable range, the stopped value of a coordinatewise
measurable process is measurable. -/
theorem measurable_stoppedValue_of_countable_range [MeasurableSpace (WithTop ι)]
    [MeasurableSingletonClass (WithTop ι)] (hu : ∀ i, Measurable (u i))
    (hτ : Measurable τ) (hc : (Set.range τ).Countable) :
    Measurable (stoppedValue u τ) :=
  measurable_stoppedValue_of_countable_range_of_measurableSet_eq hu hc
    fun v _ => hτ (measurableSet_singleton v)

/-- In countable time, a stopped value of a measurable process at a measurable random time is
measurable. -/
theorem measurable_stoppedValue_of_countable [Countable ι] [MeasurableSpace (WithTop ι)]
    [MeasurableSingletonClass (WithTop ι)] (hu : ∀ i, Measurable (u i)) (hτ : Measurable τ) :
    Measurable (stoppedValue u τ) :=
  measurable_stoppedValue_of_countable_range hu hτ (Set.to_countable _)

/-- At a stopping time with countable range, the stopped value of a coordinatewise measurable
process is measurable in the ambient σ-algebra. Neither adaptation of the process nor any topology
on time is required; at infinity the stopped value uses `(⊤ : WithTop ι).untopA`. -/
theorem IsStoppingTime.measurable_stoppedValue_of_countable_range [PartialOrder ι]
    {ℱ : Filtration ι m} (hτ : IsStoppingTime ℱ τ) (hc : (Set.range τ).Countable)
    (hu : ∀ i, Measurable (u i)) :
    Measurable (stoppedValue u τ) := by
  refine measurable_stoppedValue_of_countable_range_of_measurableSet_eq hu hc fun v _ ↦ ?_
  cases v with
  | top => exact hτ.measurableSpace_le _ (hτ.measurableSet_eq_top_of_countable_range hc)
  | coe i => exact ℱ.le i _ (hτ.measurableSet_eq_of_countable_range hc i)

omit [Nonempty ι] in
/-- Every level set of a countable-range stopping time, including its infinite-time event,
is measurable for the stopped sigma-algebra, even in a partially ordered time type. -/
theorem IsStoppingTime.measurableSet_stopping_eq_of_countable_range [PartialOrder ι]
    {ℱ : Filtration ι m} (hτ : IsStoppingTime ℱ τ) (hc : (Set.range τ).Countable)
    (v : WithTop ι) : MeasurableSet[hτ.measurableSpace] {ω | τ ω = v} := by
  cases v with
  | top => exact hτ.measurableSet_eq_top_of_countable_range hc
  | coe i =>
    rw [← Set.univ_inter {ω | τ ω = i}, hτ.measurableSet_inter_eq_iff, Set.univ_inter]
    exact hτ.measurableSet_eq_of_countable_range hc i

omit [Nonempty ι] in
/-- Every event described by the value of a countable-range stopping time `τ` is known at `τ`. -/
theorem IsStoppingTime.measurableSet_stopping_preimage_of_countable_range [PartialOrder ι]
    {ℱ : Filtration ι m} (hτ : IsStoppingTime ℱ τ) (hc : (Set.range τ).Countable)
    (s : Set (WithTop ι)) : MeasurableSet[hτ.measurableSpace] (τ ⁻¹' s) := by
  rw [← Set.preimage_inter_range, ← Set.biUnion_preimage_singleton]
  exact MeasurableSet.biUnion (hc.mono Set.inter_subset_right) fun v _ ↦
    hτ.measurableSet_stopping_eq_of_countable_range hc v

omit [Nonempty ι] in
/-- Let `τ` be a countable-range stopping time bounded by `T`. The time equal to `τ` where `τ`
takes a value in a given set `s`, and to `T` elsewhere, is a stopping time. -/
theorem IsStoppingTime.piecewise_preimage_const_of_countable_range [PartialOrder ι]
    {ℱ : Filtration ι m} (hτ : IsStoppingTime ℱ τ) (hc : (Set.range τ).Countable) {T : ι}
    (hb : ∀ ω, τ ω ≤ T) (s : Set (WithTop ι)) [DecidablePred (· ∈ τ ⁻¹' s)] :
    IsStoppingTime ℱ ((τ ⁻¹' s).piecewise τ fun _ ↦ (T : WithTop ι)) :=
  have hs := hτ.measurableSet_stopping_preimage_of_countable_range hc s
  hτ.piecewise (isStoppingTime_const ℱ T) hs
    (hτ.measurableSpace_mono (isStoppingTime_const ℱ T) hb _ hs)

omit [Nonempty ι] in
/-- A countable-range stopping time `τ` bounded by `T` is the limit of stopping times `ρ n` with
finitely many values, each equal at every point to `τ` or to `T`. The limit is stationary: at each
point `ρ n` is equal to `τ` for `n` large. -/
theorem IsStoppingTime.exists_seq_mem_finset_of_countable_range [PartialOrder ι]
    {ℱ : Filtration ι m} (hτ : IsStoppingTime ℱ τ) (hc : (Set.range τ).Countable) {T : ι}
    (hb : ∀ ω, τ ω ≤ T) :
    ∃ (ρ : ℕ → Ω → WithTop ι) (s : ℕ → Finset ι), (∀ n, IsStoppingTime ℱ (ρ n)) ∧
      (∀ n ω, ρ n ω ∈ WithTop.some '' (s n : Set ι)) ∧ (∀ n ω, ρ n ω = τ ω ∨ ρ n ω = T) ∧
      ∀ ω, ∀ᶠ n in atTop, ρ n ω = τ ω := by
  classical
  obtain ⟨F, hF, -, hcov⟩ :=
    (hc.preimage WithTop.coe_injective).exists_monotone_finset_exhaustion
  refine ⟨fun n ↦ (τ ⁻¹' (WithTop.some '' (F n : Set ι))).piecewise τ fun _ ↦ (T : WithTop ι),
    fun n ↦ insert T (F n), fun n ↦ hτ.piecewise_preimage_const_of_countable_range hc hb _,
    fun n ω ↦ ?_, fun n ω ↦ ?_, fun ω ↦ ?_⟩
  · beta_reduce
    by_cases h : ω ∈ τ ⁻¹' (WithTop.some '' (F n : Set ι))
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      exact Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert T (F n))) h
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
      exact Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_insert_self T (F n)))
  · by_cases h : ω ∈ τ ⁻¹' (WithTop.some '' (F n : Set ι))
    · exact .inl (Set.piecewise_eq_of_mem _ _ _ h)
    · exact .inr (Set.piecewise_eq_of_notMem _ _ _ h)
  · obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω))
    obtain ⟨n₀, hn₀⟩ := hcov i ⟨ω, hi.symm⟩
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact Set.piecewise_eq_of_mem _ _ _ ⟨i, hF hn hn₀, hi⟩

/-- If a measure is σ-finite at every time of the filtration, then it is σ-finite on the σ-algebra
of a countable-range stopping time. The time may be infinite, and no least time is needed. -/
theorem IsStoppingTime.sigmaFinite_stopping_time_of_countable_range [PartialOrder ι]
    {ℱ : Filtration ι m} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ] (hτ : IsStoppingTime ℱ τ)
    (hc : (Set.range τ).Countable) : SigmaFinite (μ.trim hτ.measurableSpace_le) := by
  -- on `{τ = v}`, use the sets of finite measure which span the space at time `v`
  let S (v : WithTop ι) (n : ℕ) : Set Ω :=
    spanningSets (μ.trim (ℱ.le v.untopA)) n ∩ {ω | τ ω = v}
  have hS (v : WithTop ι) (n : ℕ) : MeasurableSet[hτ.measurableSpace] (S v n) := by
    have h := measurableSet_spanningSets (μ.trim (ℱ.le v.untopA)) n
    have hv := hτ.measurableSet_stopping_eq_of_countable_range hc v
    cases v with
    | coe i =>
      exact (hτ.measurableSet_inter_eq_iff _ i).2
        ((ℱ.mono (WithTop.untopD_coe _ i).le _ h).inter
          (hτ.measurableSet_eq_of_countable_range hc i))
    | top =>
      refine (hτ.measurableSet _).2
        ⟨(le_iSup ℱ _ _ h).inter (hτ.measurableSpace_le' _ hv), fun i ↦ ?_⟩
      convert @MeasurableSet.empty Ω (ℱ i)
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ WithTop.coe_ne_top (a := i) ?_
      exact top_le_iff.1 (hω.1.2.symm.trans_le hω.2)
  refine Measure.sigmaFinite_of_countable
    (hc.biUnion fun v _ ↦ Set.countable_range (S v)) ?_ (Set.eq_univ_of_forall fun ω ↦ ?_)
  · simp only [Set.mem_iUnion, Set.mem_range]
    rintro _ ⟨v, -, n, rfl⟩
    rw [trim_measurableSet_eq _ (hS v n)]
    refine (measure_mono Set.inter_subset_left).trans_lt ?_
    rw [← trim_measurableSet_eq (ℱ.le v.untopA) (measurableSet_spanningSets _ n)]
    exact measure_spanningSets_lt_top _ n
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1
      ((iUnion_spanningSets (μ.trim (ℱ.le (τ ω).untopA))).symm ▸ Set.mem_univ ω)
    exact Set.mem_sUnion.2 ⟨S (τ ω) n, Set.mem_biUnion (Set.mem_range_self ω)
      (Set.mem_range_self n), hn, rfl⟩

omit [Nonempty ι] in
/-- If `τ` has countable range, then an event known at time `τ`, restricted to an event
`R ⊆ {τ ≤ σ}`, is known at time `min τ σ`, as soon as `R` coincides on each `{τ = i}` with an event
`C i` known at time `i`, and `R ∩ {τ = ⊤}` is measurable for `⨆ i, ℱ i`. -/
private theorem IsStoppingTime.measurableSet_inter_of_forall_eq_of_countable_range [LinearOrder ι]
    {ℱ : Filtration ι m} {σ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hc : (Set.range τ).Countable) {R : Set Ω} {C : ι → Set Ω}
    (hC : ∀ i, MeasurableSet[ℱ i] (C i)) (hCR : ∀ (i : ι) ω, τ ω = i → (ω ∈ C i ↔ ω ∈ R))
    (hle : ∀ ω ∈ R, τ ω ≤ σ ω) (htop : MeasurableSet[⨆ i, ℱ i] (R ∩ {ω | τ ω = ⊤})) {s : Set Ω}
    (hs : MeasurableSet[hτ.measurableSpace] s) :
    MeasurableSet[(hτ.min hσ).measurableSpace] (s ∩ R) := by
  have heq : s ∩ R = s ∩ (R ∩ {ω | τ ω = ⊤}) ∪ ⋃ i ∈ WithTop.some ⁻¹' Set.range τ,
      s ∩ {ω | τ ω = i} ∩ C i ∩ {ω | min (τ ω) (σ ω) = i} := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hω, h⟩ ↦ ?_, ?_⟩
    · by_cases hω_top : τ ω = ⊤
      · exact .inl ⟨hω, h, hω_top⟩
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 hω_top
      exact .inr ⟨i, ⟨ω, hi.symm⟩, ⟨⟨hω, hi.symm⟩, (hCR i ω hi.symm).2 h⟩,
        (min_eq_left (hle ω h)).trans hi.symm⟩
    · rintro (⟨hω, h, _⟩ | ⟨i, _, ⟨⟨hω, hi⟩, h⟩, _⟩)
      exacts [⟨hω, h⟩, ⟨hω, (hCR i ω hi).1 h⟩]
  -- where `τ = ⊤`, also `min τ σ = ⊤`
  have hsub_top : s ∩ (R ∩ {ω | τ ω = ⊤}) ⊆ {ω | min (τ ω) (σ ω) = ⊤} :=
    fun ω ⟨_, h, hω⟩ ↦ (min_eq_left (hle ω h)).trans hω
  have hmin_top := (hτ.min hσ).measurableSet_inter_eq_top_iff (s ∩ (R ∩ {ω | τ ω = ⊤}))
  rw [Set.inter_eq_left.2 hsub_top] at hmin_top
  rw [heq]
  refine .union (hmin_top.2 ((hτ.measurableSpace_le' _ hs).inter htop))
    (.biUnion (hc.preimage WithTop.coe_injective) fun i _ ↦
      ((hτ.min hσ).measurableSet_inter_eq_iff _ i).2 ?_)
  have hsub : s ∩ {ω | τ ω = i} ∩ C i ⊆ {ω | min (τ ω) (σ ω) = i} :=
    fun ω ⟨⟨_, hi⟩, h⟩ ↦ (min_eq_left (hle ω ((hCR i ω hi).1 h))).trans hi
  rw [Set.inter_eq_left.2 hsub]
  exact ((hτ.measurableSet_inter_eq_iff s i).1
    (hs.inter (hτ.measurableSet_stopping_eq_of_countable_range hc i))).inter (hC i)

omit [Nonempty ι] in
/-- If `τ` has countable range, then an event known at time `τ`, restricted to `{τ < σ}`, is known
at time `min τ σ`. Unlike Mathlib's `MeasureTheory.IsStoppingTime.measurableSet_inter_le`, which
concerns `{τ ≤ σ}` and needs a second-countable order topology on time, this needs no topology, only
that `τ` has countable range. -/
theorem IsStoppingTime.measurableSet_inter_lt_of_countable_range [LinearOrder ι]
    {ℱ : Filtration ι m} {σ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hc : (Set.range τ).Countable) {s : Set Ω} (hs : MeasurableSet[hτ.measurableSpace] s) :
    MeasurableSet[(hτ.min hσ).measurableSpace] (s ∩ {ω | τ ω < σ ω}) :=
  hτ.measurableSet_inter_of_forall_eq_of_countable_range hσ hc hσ.measurableSet_gt
    (fun i ω hi ↦ by simp only [Set.mem_ofPred_eq, hi]) (fun _ h ↦ le_of_lt h)
    (by
      convert @MeasurableSet.empty Ω (⨆ i, ℱ i)
      exact Set.eq_empty_of_forall_notMem fun ω ⟨h, hω⟩ ↦ ne_top_of_lt h hω) hs

omit [Nonempty ι] in
/-- If `τ` has countable range, then an event known at time `τ`, restricted to `{τ ≤ σ}`, is known
at time `min τ σ`, as soon as each event `{σ < i}` is known at time `i` and the event where both
times are infinite is measurable for `⨆ i, ℱ i`. The first condition holds if `σ` has countable
range (`IsStoppingTime.measurableSet_lt_of_countable_range`), and for every stopping time if time
has a first-countable order topology (`IsStoppingTime.measurableSet_lt`). The second one holds if
`τ` is finite, and if `σ` has countable range
(`IsStoppingTime.measurableSet_eq_top_of_countable_range`). -/
theorem IsStoppingTime.measurableSet_inter_le_of_countable_range [LinearOrder ι]
    {ℱ : Filtration ι m} {σ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hc : (Set.range τ).Countable) (htop : MeasurableSet[⨆ i, ℱ i] {ω | τ ω = ⊤ ∧ σ ω = ⊤})
    (hlt : ∀ i : ι, MeasurableSet[ℱ i] {ω | σ ω < i}) {s : Set Ω}
    (hs : MeasurableSet[hτ.measurableSpace] s) :
    MeasurableSet[(hτ.min hσ).measurableSpace] (s ∩ {ω | τ ω ≤ σ ω}) :=
  hτ.measurableSet_inter_of_forall_eq_of_countable_range hσ hc (fun i ↦ (hlt i).compl)
    (fun i ω hi ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, hi]) (fun _ h ↦ h)
    (by
      convert htop using 1
      ext ω
      exact ⟨fun ⟨h, hω⟩ ↦ ⟨hω, top_le_iff.1 (hω.symm.trans_le h)⟩,
        fun ⟨hω, h⟩ ↦ ⟨le_top.trans_eq h.symm, hω⟩⟩) hs

omit [Nonempty ι] in
/-- An integrable random variable known at a stopping time `τ` with countable range is also known at
the stopping time `σ` on the event `{τ ≤ σ}`: there it agrees with its conditional expectation given
the past of `σ`. No topology on time is needed. The range of `σ` need not be countable, but each
event `{σ < i}` must be known at time `i`, and the event where both times are infinite must be
measurable for `⨆ i, ℱ i`. See `IsStoppingTime.measurableSet_inter_le_of_countable_range` for
sufficient conditions. -/
theorem condExp_stopping_time_ae_eq_restrict_le_of_countable_range [LinearOrder ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    {ℱ : Filtration ι m} {σ : Ω → WithTop ι} {f : Ω → E} (hτ : IsStoppingTime ℱ τ)
    (hσ : IsStoppingTime ℱ σ) [SigmaFinite (μ.trim hσ.measurableSpace_le)]
    (hc : (Set.range τ).Countable) (htop : MeasurableSet[⨆ i, ℱ i] {ω | τ ω = ⊤ ∧ σ ω = ⊤})
    (hlt : ∀ i : ι, MeasurableSet[ℱ i] {ω | σ ω < i})
    (hf : StronglyMeasurable[hτ.measurableSpace] f) (hint : Integrable f μ) :
    μ[f | hσ.measurableSpace] =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}] f :=
  condExp_stopping_time_ae_eq_restrict_le_of_measurableSet_inter_le hτ hσ
    (fun _ hs ↦ hτ.measurableSet_inter_le_of_countable_range hσ hc htop hlt hs) hf hint

omit [Nonempty ι] in
/-- For a random variable known at a stopping time `τ`, conditioning on the past of a stopping time
`σ` is the same as conditioning on the past of `min σ τ`, if both times have countable range.
Unlike `MeasureTheory.condExp_min_stopping_time_ae_eq_of_stronglyMeasurable`, this needs no
topology on time. -/
theorem condExp_min_stopping_time_ae_eq_of_countable_range [LinearOrder ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    {ℱ : Filtration ι m} {σ : Ω → WithTop ι} {f : Ω → E} (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) [SigmaFinite (μ.trim (hσ.min hτ).measurableSpace_le)]
    (hcσ : (Set.range σ).Countable) (hcτ : (Set.range τ).Countable)
    (hf : StronglyMeasurable[hτ.measurableSpace] f) :
    μ[f | (hσ.min hτ).measurableSpace] =ᵐ[μ] μ[f | hσ.measurableSpace] := by
  by_cases hint : Integrable f μ
  swap
  · rw [condExp_of_not_integrable hint, condExp_of_not_integrable hint]
  have hcmin := hcσ.range_comp₂ hcτ min
  have : SigmaFinite (μ.trim hσ.measurableSpace_le) :=
    sigmaFiniteTrim_mono _ ((hσ.min hτ).measurableSpace_mono hσ fun _ ↦ min_le_left _ _)
  have hlt {t : Set Ω} (ht : MeasurableSet[hσ.measurableSpace] t) :=
    hσ.measurableSet_inter_lt_of_countable_range hτ hcσ ht
  have hA : MeasurableSet[hσ.measurableSpace] {ω | σ ω < τ ω} := by
    simpa only [Set.univ_inter] using ((hσ.measurableSet_min_iff hτ _).1 (hlt .univ)).1
  refine ae_of_ae_restrict_of_ae_restrict_compl {ω | σ ω < τ ω} ?_ ?_
  · -- on `{σ < τ}`, the σ-algebras at `σ` and at `min σ τ` agree
    refine (condExp_ae_eq_restrict_of_measurableSpace_eq_on hσ.measurableSpace_le
      (hσ.min hτ).measurableSpace_le hA fun t ↦
        ⟨fun ht ↦ ?_, fun ht ↦ ((hσ.measurableSet_min_iff hτ _).1 ht).1⟩).symm
    have h := hlt ht
    rwa [Set.inter_right_comm, Set.inter_self] at h
  · -- on `{τ ≤ σ}`, the variable is known both at `σ` and at `min σ τ`
    have htop : MeasurableSet[⨆ i, ℱ i] {ω | τ ω = ⊤ ∧ σ ω = ⊤} :=
      (hτ.measurableSpace_le' _ (hτ.measurableSet_stopping_eq_of_countable_range hcτ ⊤)).inter
        (hσ.measurableSpace_le' _ (hσ.measurableSet_stopping_eq_of_countable_range hcσ ⊤))
    have hle := condExp_stopping_time_ae_eq_restrict_le_of_countable_range hτ hσ hcτ htop
      (hσ.measurableSet_lt_of_countable_range hcσ) hf hint
    have hle' := condExp_stopping_time_ae_eq_restrict_le_of_countable_range hτ (hσ.min hτ) hcτ
      (by simpa +contextual [min_eq_top, and_comm] using htop)
      ((hσ.min hτ).measurableSet_lt_of_countable_range hcmin) hf hint
    simp only [le_min_iff, le_refl, and_true] at hle'
    simp only [Set.compl_ofPred, not_lt]
    exact hle'.trans hle.symm

section CountableTime

variable [PartialOrder ι] [Countable ι] {f : Filtration ι m}

/-- In countable time, a stopped value of an adapted process is measurable for the σ-algebra of
the stopping time. -/
theorem Adapted.measurable_stoppedValue (hu : Adapted f u) (hτ : IsStoppingTime f τ) :
    Measurable[hτ.measurableSpace] (stoppedValue u τ) := by
  intro t ht
  have hu' : ∀ i, MeasurableSet[⨆ j, f j] (u i ⁻¹' t) := fun i =>
    le_iSup f i _ (hu i ht)
  have heq : ∀ i : ι, MeasurableSet[⨆ j, f j] {ω | τ ω = i} := fun i =>
    le_iSup f i _ (hτ.measurableSet_eq_of_countable i)
  have htop : MeasurableSet[⨆ j, f j] {ω | τ ω = ⊤} := by
    have : {ω | τ ω = ⊤} = (⋃ i : ι, {ω | τ ω = i})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      simpa [eq_comm] using WithTop.eq_top_iff_forall_ne (x := τ ω)
    rw [this]
    exact (MeasurableSet.iUnion heq).compl
  refine ⟨?_, fun i => ?_⟩
  · rw [stoppedValue_preimage_eq]
    exact .union (.iUnion fun i => (heq i).inter (hu' i)) (htop.inter (hu' _))
  · -- Before time `i`, only the countably many values `j ≤ i` of the stopping time contribute.
    have : stoppedValue u τ ⁻¹' t ∩ {ω | τ ω ≤ i} =
        ⋃ j : ι, ⋃ (_ : j ≤ i), {ω | τ ω = j} ∩ u j ⁻¹' t := by
      ext ω
      simp only [stoppedValue, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_iUnion, exists_prop]
      cases h : τ ω with
      | top => simp
      | coe k => simp [and_comm]
    rw [this]
    exact .iUnion fun j => .iUnion fun hj =>
      (f.mono hj _ (hτ.measurableSet_eq_of_countable j)).inter (f.mono hj _ (hu j ht))

end CountableTime

/-- An adapted process evaluated at a countable-range stopping time is strongly measurable for the
stopping sigma algebra. Neither path regularity nor a topology on time is required, and the time
may take the value `⊤`, where the stopped value is the process at the junk index
`(⊤ : WithTop ι).untopA`. The countability assumption is on the range of the time, not on all
times. -/
theorem StronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
    {E : Type*} [TopologicalSpace E] [PartialOrder ι]
    {ℱ : Filtration ι m} {X : ι → Ω → E} (hX : StronglyAdapted ℱ X)
    (hτ : IsStoppingTime ℱ τ) (hc : (Set.range τ).Countable) :
    StronglyMeasurable[hτ.measurableSpace] (stoppedValue X τ) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact .of_subsingleton_dom
  -- the gluing below uses indicator functions; any value of the process serves as their zero
  let : Zero E := ⟨X (Classical.arbitrary ι) ω₀⟩
  have := hc.to_subtype
  let s : Set.range τ → Set Ω := fun v ↦ {ω | τ ω = v.val}
  let hs := stoppedValuePartition τ
  have htop := hτ.measurableSet_stopping_eq_of_countable_range hc ⊤
  have hind (v : Set.range τ) :
      StronglyMeasurable[hτ.measurableSpace] ((s v).indicator (X v.val.untopA)) := by
    obtain ⟨v, hv⟩ := v
    induction v using WithTop.recTopCoe with
    | top =>
      refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on
        (m := ⨆ i, ℱ i) (hτ.measurableSpace_le' _ htop) (fun t ht ↦ ?_)
        (((hX _).mono (le_iSup ℱ _)).indicator (hτ.measurableSpace_le' _ htop))
        (fun ω hω ↦ Set.indicator_of_notMem hω _)
      rw [Set.inter_comm, hτ.measurableSet_inter_eq_top_iff, Set.inter_comm]
      exact ht
    | coe i =>
      have hslice : MeasurableSet[ℱ i] (s ⟨i, hv⟩) := hτ.measurableSet_eq_of_countable_range hc i
      refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hslice
        (fun t ht ↦ ?_) ((hX i).indicator hslice) (fun ω hω ↦ Set.indicator_of_notMem hω _)
      rw [Set.inter_comm, hτ.measurableSet_inter_eq_iff, Set.inter_comm]
      exact ht
  have hm (v : Set.range τ) : MeasurableSet[hτ.measurableSpace] (s v) :=
    hτ.measurableSet_stopping_eq_of_countable_range hc v.val
  let : MeasurableSpace Ω := hτ.measurableSpace
  convert hs.stronglyMeasurable_piecewise hm hind using 1
  ext ω
  rw [IndexedPartition.piecewise_apply, Set.indicator_of_mem (hs.mem_index ω)]
  exact stoppedValue_eq_partition ω

/-- Stopping a strongly adapted process at a countable-range stopping time preserves literal
strong adaptation on a raw filtration, with no path regularity or finiteness assumption on
the stopping time. Each deterministic horizon caps the time at a finite value. -/
theorem StronglyAdapted.stoppedProcess_of_countable_range
    {E : Type*} [TopologicalSpace E] [LinearOrder ι]
    {ℱ : Filtration ι m} {X : ι → Ω → E} (hX : StronglyAdapted ℱ X)
    (hτ : IsStoppingTime ℱ τ) (hc : (Set.range τ).Countable) :
    StronglyAdapted ℱ (MeasureTheory.stoppedProcess X τ) := by
  rw [stoppedProcess_eq_stoppedValue]
  intro t
  have hct := ((Set.countable_singleton (t : WithTop ι)).mono Set.range_const_subset).range_comp₂
    hc min
  exact (hX.stronglyMeasurable_stoppedValue_of_countable_range
    ((isStoppingTime_const ℱ t).min hτ) hct).mono
      (((isStoppingTime_const ℱ t).min hτ).measurableSpace_le_of_le_const
        (fun _ ↦ min_le_left _ _))

/-- If the stopped process `X^τ` is strongly adapted, then the value `X_{τ ∧ σ}` is strongly
measurable for the σ-algebra of the stopping time `τ ∧ σ`, for every finite stopping time `σ` with
countable range. Neither adaptedness of `X` itself nor a topology on time is required. -/
theorem StronglyAdapted.stronglyMeasurable_stoppedValue_min_of_stoppedProcess
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [LinearOrder ι]
    {ℱ : Filtration ι m} {X : ι → Ω → E} {σ : Ω → WithTop ι}
    (hX : StronglyAdapted ℱ (MeasureTheory.stoppedProcess X τ)) (hτ : IsStoppingTime ℱ τ)
    (hσ : IsStoppingTime ℱ σ) (hc : (Set.range σ).Countable) (hσ_top : ∀ ω, σ ω ≠ ⊤) :
    StronglyMeasurable[(hτ.min hσ).measurableSpace]
      (stoppedValue X fun ω ↦ min (τ ω) (σ ω)) := by
  borelize E
  have heq {ρ : Ω → WithTop ι} {ω : Ω} (hρ : ρ ω ≠ ⊤) :
      stoppedValue (MeasureTheory.stoppedProcess X τ) ρ ω =
        stoppedValue X (fun ω ↦ min (τ ω) (ρ ω)) ω := by
    rw [stoppedValue_stoppedProcess_apply hρ]
    simp only [min_comm]
  have h := hX.stronglyMeasurable_stoppedValue_of_countable_range hσ hc
  rw [show stoppedValue (MeasureTheory.stoppedProcess X τ) σ = _ from
    funext fun ω ↦ heq (hσ_top ω)] at h
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨fun B hB ↦ ?_, h.isSeparable_range⟩
  -- `h` gives measurability at time `σ`, so it remains to prove it at time `τ`
  refine (hτ.measurableSet_min_iff hσ _).2
    ⟨(hτ.measurableSet _).2 ⟨(h.measurable hB).1, fun u ↦ ?_⟩, h.measurable hB⟩
  -- on `{τ ≤ u}`, the variable is the value of `X^τ` at `σ ∧ u`, which is known at time `u`
  have hu := (hX.stronglyMeasurable_stoppedValue_of_countable_range (hσ.min_const u)
    (hc.range_comp₂ ((Set.countable_singleton (u : WithTop ι)).mono Set.range_const_subset)
      min)).mono ((hσ.min_const u).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _)
  convert (hu.measurable hB).inter (hτ u) using 1
  ext ω
  refine and_congr_left fun hω ↦ ?_
  have hω' : τ ω ≤ u := hω
  rw [Set.mem_preimage, Set.mem_preimage,
    heq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (σ ω) (u : WithTop ι)))]
  simp only [stoppedValue, min_comm (σ ω), ← min_assoc, min_eq_left hω']

/-- Evaluating an everywhere-continuous, coordinatewise strongly measurable process at a measurable
random time yields a strongly measurable random variable. -/
theorem stronglyMeasurable_stoppedValue_of_continuous {ι Ω E : Type*}
    [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
    [TopologicalSpace.MetrizableSpace ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {_ : MeasurableSpace Ω}
    {X : ι → Ω → E} {τ : Ω → WithTop ι}
    (hX : ∀ t, StronglyMeasurable (X t)) (hc : ∀ ω, Continuous (X · ω)) (hτ : Measurable τ) :
    StronglyMeasurable (stoppedValue X τ) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc hX).comp_measurable
    (hτ.untopA.prodMk measurable_id)

/-- The value of a strongly progressive process at a stopping time, possibly infinite, is strongly
measurable for the σ-algebra of the stopping time. This is Mathlib's
`MeasureTheory.measurable_stoppedValue` together with separability of the range. -/
theorem IsStronglyProgressive.stronglyMeasurable_stoppedValue {ι Ω E : Type*}
    [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {m : MeasurableSpace Ω} {ℱ : Filtration ι m}
    {X : ι → Ω → E} {τ : Ω → WithTop ι} (hX : IsStronglyProgressive ℱ X)
    (hτ : IsStoppingTime ℱ τ) : StronglyMeasurable[hτ.measurableSpace] (stoppedValue X τ) := by
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨measurable_stoppedValue hX hτ, ?_⟩
  obtain ⟨s, hs⟩ := (atTop : Filter ι).exists_seq_tendsto
  refine ((TopologicalSpace.IsSeparable.iUnion fun n ↦ (stronglyMeasurable_stoppedValue_of_le hX
    (hτ.min_const (s n)) fun _ ↦ min_le_right _ _).isSeparable_range).union
      (hX.stronglyAdapted (⊤ : WithTop ι).untopA).isSeparable_range).mono ?_
  rintro _ ⟨ω, rfl⟩
  cases h : τ ω with
  | top => exact .inr ⟨ω, by rw [stoppedValue, h]⟩
  | coe i =>
    obtain ⟨n, hn⟩ := (hs.eventually_ge_atTop i).exists
    exact .inl (Set.mem_iUnion.2
      ⟨n, ω, by simp only [stoppedValue, h, min_eq_left (WithTop.coe_le_coe.2 hn)]⟩)

section CountableTimeLIntegral

open scoped ENNReal

variable [Countable ι] {μ : Measure Ω} {A : Set Ω} {τ : Ω → WithTop ι}

/-- For a random time `τ` with countable time set and measurable level sets, the integral of the
stopped value `g_τ` over the part of a measurable set `A` where `τ` is finite is the sum of the
integrals of `g_j` over the sets `A ∩ {τ = j}`. -/
theorem setLIntegral_stoppedValue_eq_tsum (hτ : ∀ j : ι, MeasurableSet {ω | τ ω = j})
    (hA : MeasurableSet A) (g : ι → Ω → ℝ≥0∞) :
    ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, stoppedValue g τ ω ∂μ =
      ∑' j : ι, ∫⁻ ω in A ∩ {ω | τ ω = j}, g j ω ∂μ := by
  have hU : A ∩ {ω | τ ω ≠ ⊤} = ⋃ j : ι, A ∩ {ω | τ ω = j} := by
    ext ω
    simp [WithTop.ne_top_iff_exists, eq_comm]
  rw [hU, lintegral_iUnion (fun j ↦ hA.inter (hτ j)) fun i j hij ↦
    Set.disjoint_left.2 fun ω hi hj ↦ hij (WithTop.coe_injective (hi.2.symm.trans hj.2))]
  exact tsum_congr fun j ↦ setLIntegral_congr_fun (hA.inter (hτ j))
    fun ω hω ↦ stoppedValue_of_eq hω.2

/-- **Markov's inequality for stopped values.** Let `τ` be a random time with countable time set
and measurable level sets, `A` a measurable set, and each `g j` a.e. measurable. Then the part of
`A` where `τ` is finite and `a ≤ g_τ` has `a` times its measure bounded by the integral of `g_τ`
over the part of `A` where `τ` is finite. -/
theorem mul_measure_inter_le_setLIntegral_stoppedValue
    (hτ : ∀ j : ι, MeasurableSet {ω | τ ω = j}) (hA : MeasurableSet A) {g : ι → Ω → ℝ≥0∞}
    (hg : ∀ j, AEMeasurable (g j) μ) (a : ℝ≥0∞) :
    a * μ (A ∩ {ω | ∃ j : ι, τ ω = j ∧ a ≤ g j ω}) ≤
      ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, stoppedValue g τ ω ∂μ := by
  have hsub : A ∩ {ω | ∃ j : ι, τ ω = j ∧ a ≤ g j ω} ⊆
      ⋃ j : ι, A ∩ {ω | τ ω = j} ∩ {ω | a ≤ g j ω} := by
    rintro ω ⟨hω, j, hj, hle⟩
    exact Set.mem_iUnion.2 ⟨j, ⟨hω, hj⟩, hle⟩
  rw [setLIntegral_stoppedValue_eq_tsum hτ hA]
  calc a * μ (A ∩ {ω | ∃ j : ι, τ ω = j ∧ a ≤ g j ω})
      ≤ a * ∑' j : ι, μ (A ∩ {ω | τ ω = j} ∩ {ω | a ≤ g j ω}) := by
        gcongr
        exact (measure_mono hsub).trans (measure_iUnion_le _)
    _ = ∑' j : ι, a * μ (A ∩ {ω | τ ω = j} ∩ {ω | a ≤ g j ω}) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' j : ι, ∫⁻ ω in A ∩ {ω | τ ω = j}, g j ω ∂μ := by
        refine tsum_le_tsum fun j ↦ ?_
        rw [Set.inter_comm, ← Measure.restrict_apply' (hA.inter (hτ j))]
        exact mul_meas_ge_le_lintegral₀ (hg j).restrict a

end CountableTimeLIntegral

section IntegerTime

open scoped ENNReal

variable {A : Set Ω} {k : ℤ}

/-- If `τ ≥ k` on `A`, then `τ` is finite on `A` exactly on the sets `A ∩ {τ = k + i}`,
`i : ℕ`. -/
theorem inter_setOf_ne_top_eq_iUnion_inter_setOf_eq_add {τ : Ω → WithTop ℤ}
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) :
    A ∩ {ω | τ ω ≠ ⊤} = ⋃ i : ℕ, A ∩ {ω | τ ω = ↑(k + i)} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun ⟨hω, hne⟩ ↦ ?_, fun ⟨i, hω, hi⟩ ↦ ⟨hω, by simp [hi]⟩⟩
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 hne
  have hkj : k ≤ j := by simpa [← hj] using hk ω hω
  exact ⟨(j - k).toNat, hω, by rw [← hj]; congr 1; omega⟩

/-- The sets `A ∩ {τ = k + i}`, `i : ℕ`, are pairwise disjoint. -/
theorem pairwise_disjoint_inter_setOf_eq_add (A : Set Ω) (τ : Ω → WithTop ℤ) (k : ℤ) :
    Pairwise (Function.onFun Disjoint fun i : ℕ ↦ A ∩ {ω | τ ω = ↑(k + i)}) := by
  intro i j hij
  refine Set.disjoint_left.2 fun ω hi hj ↦ hij ?_
  have := hi.2.symm.trans hj.2
  rw [WithTop.coe_inj] at this
  omega

/-- For a stopping time `τ` and an `ℱₖ`-measurable set `A`, the set `A ∩ {τ = k + i}` is
`ℱ_{k+i}`-measurable. -/
theorem IsStoppingTime.measurableSet_inter_eq_add {F : Filtration ℤ m} {τ : Ω → WithTop ℤ}
    (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F k] A) (i : ℕ) :
    MeasurableSet[F (k + i)] (A ∩ {ω | τ ω = ↑(k + i)}) :=
  (F.mono (by omega) _ hA).inter (hτ.measurableSet_eq _)

/-- If `τ ≥ k` on a measurable set `A` and `τ` has measurable level sets, the integral of the
stopped value `g_τ` over the part of `A` where `τ` is finite is the sum of the integrals of
`g_{k+i}` over the sets `A ∩ {τ = k + i}`, `i : ℕ`. -/
theorem setLIntegral_stoppedValue_eq_tsum_add {μ : Measure Ω} {τ : Ω → WithTop ℤ}
    (hτ : ∀ j : ℤ, MeasurableSet {ω | τ ω = j}) (hA : MeasurableSet A)
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) (g : ℤ → Ω → ℝ≥0∞) :
    ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤}, stoppedValue g τ ω ∂μ =
      ∑' i : ℕ, ∫⁻ ω in A ∩ {ω | τ ω = ↑(k + i)}, g (k + i) ω ∂μ := by
  rw [setLIntegral_stoppedValue_eq_tsum hτ hA]
  -- Only the times `j ≥ k` contribute, and these are exactly the times `k + i`, `i : ℕ`.
  refine (Function.Injective.tsum_eq (α := ℝ≥0∞) ((add_right_injective k).comp Nat.cast_injective)
    fun j hj ↦ ?_).symm
  obtain ⟨ω, hω, hτω : τ ω = j⟩ : (A ∩ {ω | τ ω = j}).Nonempty :=
    Set.ne_empty_iff_nonempty.1 fun h ↦ hj (by simp [h])
  have hkj : k ≤ j := by simpa [hτω] using hk ω hω
  exact ⟨(j - k).toNat, by simp; omega⟩

end IntegerTime

section NatTime

/-- Telescoping a sequence `g` stopped at `min τ n`, for an `ℕ∞`-valued random time `τ`: the
stopped value is `g 0` plus the increments `g (m + 1) - g m` at the times `m < n` with `m < τ`.
This is the `ℕ∞`-indexed analogue of `MeasureTheory.stoppedValue_sub_eq_sum'`, without a bound
on `τ`. -/
theorem apply_toNat_min_eq_add_sum_indicator {G : Type*} [AddCommGroup G] (τ : Ω → ℕ∞)
    (g : ℕ → Ω → G) (n : ℕ) (ω : Ω) :
    g (min (τ ω) n).toNat ω = g 0 ω +
      ∑ m ∈ Finset.range n, {ω | (m : ℕ∞) < τ ω}.indicator (fun ω ↦ g (m + 1) ω - g m ω) ω := by
  classical
  have hfilter : (Finset.range n).filter (fun m : ℕ ↦ (m : ℕ∞) < τ ω) =
      Finset.range (min (τ ω) n).toNat := by
    ext m
    induction τ ω using ENat.recTopCoe with
    | top => simp
    | coe k =>
      rw [← (Nat.mono_cast (α := ℕ∞)).map_min, ENat.toNat_natCast]
      simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_lt]
      omega
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter, hfilter,
    Finset.sum_range_sub (fun i ↦ g i ω)]
  abel

end NatTime

/-- A progressive process with almost surely nondecreasing paths is integrable at every stopping
time which is almost surely between `r` and `T`, as soon as its values at `r` and at `T` are
integrable. -/
theorem IsStronglyProgressive.integrable_stoppedValue_of_ae_monotone {ι Ω : Type*} [LinearOrder ι]
    [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] {m : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : IsStronglyProgressive ℱ X) (hmono : ∀ᵐ ω ∂P, Monotone (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {r T : ι} (hrτ : ∀ᵐ ω ∂P, r ≤ τ ω)
    (hτT : ∀ᵐ ω ∂P, τ ω ≤ T) (hr : Integrable (X r) P) (hT : Integrable (X T) P) :
    Integrable (stoppedValue X τ) P := by
  have hmeas : AEStronglyMeasurable (stoppedValue X τ) P :=
    ((hX.stronglyMeasurable_stoppedValue hτ).mono hτ.measurableSpace_le).aestronglyMeasurable
  refine integrable_of_le_of_le hmeas (g₁ := X r) (g₂ := X T) ?_ ?_ hr hT
  · filter_upwards [hmono, hrτ, hτT] with ω hω h1 h2
    exact hω ((WithTop.le_untopA_iff (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).2 h1)
  · filter_upwards [hmono, hτT] with ω hω h using hω (WithTop.untopA_le h)

section IndicatorNeTop

variable {E : Type*}

/-- Restrict a random time `τ` to an event `A`: replace it by `⊤` outside `A`. The value of a
process at the restricted time, set to `0` where that time is infinite, is the indicator of `A`
times the value at `τ`, set to `0` where `τ` is infinite. -/
theorem indicator_stoppedValue_piecewise_top [Zero E] (X : ι → Ω → E) (τ : Ω → WithTop ι)
    (A : Set Ω) [∀ ω, Decidable (ω ∈ A)] :
    {ω | A.piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤}.indicator
        (stoppedValue X (A.piecewise τ fun _ ↦ ⊤)) =
      A.indicator ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) := by
  ext ω
  by_cases hω : ω ∈ A <;> by_cases hτω : τ ω = ⊤ <;> simp [hω, hτω, stoppedValue]

/-- The value at a random time `τ` of the product of a scalar process and a process, set to `0`
where `τ` is infinite, is the product of the values, set to `0` where `τ` is infinite. -/
theorem indicator_stoppedValue_smul {R : Type*} [Zero R] [Zero E] [SMulZeroClass R E]
    (Z : ι → Ω → R) (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue (Z • X) τ) =
      {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) • {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) := by
  ext ω
  by_cases hω : τ ω = ⊤ <;> simp [hω, stoppedValue]

variable [NormedAddCommGroup E] {P : Measure Ω}

/-- The value at a measurable random time `τ` of a bounded strongly measurable process, set to `0`
where `τ` is infinite, is integrable for a finite measure. -/
theorem integrable_indicator_stoppedValue_of_norm_le [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [IsFiniteMeasure P]
    {X : ι → Ω → E} (hX : StronglyMeasurable (Function.uncurry X)) {C : ℝ}
    (hC : ∀ t ω, ‖X t ω‖ ≤ C) {τ : Ω → WithTop ι} (hτ : Measurable τ) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P :=
  (Integrable.of_bound (hX.comp_measurable (hτ.untopA.prodMk measurable_id)).aestronglyMeasurable C
    (ae_of_all _ fun _ ↦ hC _ _)).indicator (hτ (measurableSet_singleton ⊤).compl)

/-- Let `τ` be a random time with countable range, and let `G` and `G' t` be sub-σ-algebras of the
ambient σ-algebra on which the measure is σ-finite, such that for every finite time `t` the event
`{τ = t}` belongs to both `G` and `G' t` and the traces of `G` and `G' t` on it agree. Let `Y t` be
a version of the conditional expectation of the integrable variable `X t` given `G' t` for every
finite value `t` of `τ`. If the value of `X` at `τ`, set to `0` where `τ` is infinite, is
integrable, then the value of `Y` at `τ`, set to `0` where `τ` is infinite, is a version of its
conditional expectation given `G`. The σ-algebras `𝓕_τ` and `𝓕 t` of a stopping time are an example.
-/
theorem indicator_stoppedValue_ae_eq_condExp_of_countable_range [NormedSpace ℝ E] [CompleteSpace E]
    {G : MeasurableSpace Ω} {G' : ι → MeasurableSpace Ω} (hG : G ≤ m) (hG' : ∀ t, G' t ≤ m)
    [SigmaFinite (P.trim hG)] [∀ t, SigmaFinite (P.trim (hG' t))] {τ : Ω → WithTop ι}
    (hc : (Set.range τ).Countable) (hτ : ∀ t : ι, MeasurableSet[G] {ω | τ ω = t})
    (hGG' : ∀ (t : ι) (A : Set Ω),
      MeasurableSet[G] (A ∩ {ω | τ ω = t}) ↔ MeasurableSet[G' t] (A ∩ {ω | τ ω = t}))
    {X Y : ι → Ω → E} (hX : Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hXt : ∀ t : ι, (t : WithTop ι) ∈ Set.range τ → Integrable (X t) P)
    (hY : ∀ t : ι, (t : WithTop ι) ∈ Set.range τ → Y t =ᵐ[P] P[X t | G' t]) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ) =ᵐ[P]
      P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | G] := by
  have htop : MeasurableSet[G] {ω | τ ω = ⊤} := measurableSet_eq_top_of_countable_range hc hτ
  -- on `{τ = ⊤}` both sides vanish
  have h_top : P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | G] =ᵐ[P.restrict {ω | τ ω = ⊤}] 0 :=
    condExp_ae_eq_restrict_zero htop <|
      (ae_restrict_iff' (hG _ htop)).2 <| ae_of_all _ fun ω hω ↦ by simp [Set.mem_ofPred_eq.mp hω]
  -- on `{τ = t}` both sides are the conditional expectation of `X t` given `G' t`
  have h_coe (t : ι) (ht : (t : WithTop ι) ∈ Set.range τ) :
      P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | G] =ᵐ[P.restrict {ω | τ ω = t}]
        P[X t | G' t] := by
    have hs : MeasurableSet[G' t] {ω | τ ω = t} := by
      simpa using (hGG' t Set.univ).1 (by simpa using hτ t)
    have hXτ : {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) =ᵐ[P.restrict {ω | τ ω = t}] X t :=
      (ae_restrict_iff' (hG' t _ hs)).2 <| ae_of_all _ fun ω hω ↦ by
        simp [stoppedValue, Set.mem_ofPred_eq.mp hω]
    exact (condExp_ae_eq_restrict_of_measurableSpace_eq_on hG (hG' t) (hτ t) fun A ↦ by
        simpa only [Set.inter_comm] using hGG' t A).trans <|
      (condExp_restrict_ae_eq_restrict (hG' t) hs hX).symm.trans <|
        (condExp_congr_ae hXτ).trans (condExp_restrict_ae_eq_restrict (hG' t) hs (hXt t ht))
  have hR : {t : ι | (t : WithTop ι) ∈ Set.range τ}.Countable := hc.preimage WithTop.coe_injective
  filter_upwards [(ae_restrict_iff' (hG _ htop)).1 h_top,
    (ae_ball_iff hR).2 fun t ht ↦ (ae_restrict_iff' (hG _ (hτ t))).1 (h_coe t ht),
    (ae_ball_iff hR).2 hY] with ω h0 h1 hYω
  by_cases hω : τ ω = ⊤
  · simp [hω, h0 hω]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    rw [h1 t ⟨ω, ht.symm⟩ ht.symm, ← hYω t ⟨ω, ht.symm⟩]
    simp [stoppedValue, ← ht]

/-- Let `τ` be a stopping time with countable range for a filtration `𝓕` on whose σ-algebras the
measure is σ-finite, and let `Y t` be a version of the conditional expectation of the integrable
variable `X t` given `𝓕 t` for every finite value `t` of `τ`. If the value of `X` at `τ`, set to `0`
where `τ` is infinite, is integrable, then the value of `Y` at `τ`, set to `0` where `τ` is
infinite, is a version of its conditional expectation given `𝓕_τ`. -/
theorem IsStoppingTime.indicator_stoppedValue_ae_eq_condExp_of_countable_range [PartialOrder ι]
    [NormedSpace ℝ E] [CompleteSpace E] {𝓕 : Filtration ι m} [SigmaFiniteFiltration P 𝓕]
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hc : (Set.range τ).Countable) {X Y : ι → Ω → E}
    (hX : Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hXt : ∀ t : ι, (t : WithTop ι) ∈ Set.range τ → Integrable (X t) P)
    (hY : ∀ t : ι, (t : WithTop ι) ∈ Set.range τ → Y t =ᵐ[P] P[X t | 𝓕 t]) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ) =ᵐ[P]
      P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | hτ.measurableSpace] := by
  have := hτ.sigmaFinite_stopping_time_of_countable_range (μ := P) hc
  exact MeasureTheory.indicator_stoppedValue_ae_eq_condExp_of_countable_range hτ.measurableSpace_le
    𝓕.le hc (fun t ↦ hτ.measurableSet_stopping_eq_of_countable_range hc t)
    (fun t A ↦ hτ.measurableSet_inter_eq_iff A t) hX hXt hY

end IndicatorNeTop

end MeasureTheory
