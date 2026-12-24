/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.OptionalStopping
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Probability.Process.HittingTime.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
public import TauCeti.Probability.Process.RunningMax

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Martingale.MaximalInequality.Weighted

/-!
# Doob's maximal inequality over finite and countable sets and in continuous time

Mathlib's `MeasureTheory.maximal_ineq` is Doob's maximal inequality for a nonnegative submartingale
indexed by `ℕ`. This file transfers it to a general linearly ordered time set. For a nonnegative
submartingale `f`, a time `T` and `ε : ℝ≥0`:

* over any finite or countable set `F` of times `≤ T`,
  `ε P(∃ t ∈ F, ε ≤ f_t) ≤ E[f_T 1_{∃ t ∈ F, ε ≤ f_t}] ≤ E[f_T]`;
* if every path is right-continuous before `T` (almost surely), and the time set is second
  countable (for instance `ℝ≥0`),
  `ε P(∃ t ≤ T, ε < f_t) ≤ E[f_T 1_{∃ t ≤ T, ε < f_t}] ≤ E[f_T]`.

The event `{∃ t ≤ T, ε < f_t}` need not be measurable; `P` is applied to it as an outer measure.
Under the same right-continuity hypothesis the running maximum `sup_{t ≤ T} f_t` is almost
everywhere measurable (`MeasureTheory.aemeasurable_iSup_le_ofReal`).

A weak-type bound of this kind controls the running maximum in every `Lᵖ` with `p < 1`. The file
records the case `p = 1 / 2`, `E[sup_{t ≤ T} √f_t] ≤ μ(Ω) + 2 E[f_T]`, as a bound on the extended
integral that is informative for a finite measure. Applied to `f = g²` over a probability space, it
bounds the expected running maximum of a nonnegative process `g` whose square is a submartingale;
this is how the running maximum of an exponential martingale is shown to be integrable.

## Main declarations

* `MeasureTheory.Submartingale.mul_measure_exists_mem_le_le_setIntegral`,
  `MeasureTheory.Submartingale.mul_measure_exists_mem_le_le_setIntegral_posPart`: the finite-set
  inequalities retaining the crossing event in the terminal expectation, for nonnegative and
  general real submartingales.
* `MeasureTheory.Submartingale.mul_measure_exists_mem_le_le`,
  `MeasureTheory.Submartingale.mul_measure_exists_mem_le_le_integral_posPart`: the maximal
  inequalities over a finite set of times.
* `MeasureTheory.Submartingale.mul_measure_exists_mem_le_le_setIntegral_of_countable`,
  `MeasureTheory.Submartingale.mul_measure_exists_mem_lt_le_setIntegral_posPart_of_countable`: the
  event-refined inequalities over a countable set of times.
* `MeasureTheory.Martingale.mul_measure_exists_mem_le_norm_sub_condExp_le_eLpNorm_sub` and
  `MeasureTheory.Martingale.mul_measure_exists_mem_le_norm_le_eLpNorm` bound the approximation
  error and the martingale norm over a countable set of times by terminal L¹ norms.
* `MeasureTheory.Submartingale.ae_biSup_ofReal_lt_top`,
  `MeasureTheory.Martingale.ae_biSup_eNorm_lt_top`: almost sure finiteness of the supremum over a
  countable set of times `≤ T`.
* `MeasureTheory.Submartingale.aemeasurable_iSup_ofReal`,
  `MeasureTheory.Martingale.aemeasurable_iSup_eNorm`: almost everywhere measurability of the running
  supremum for right-continuous submartingales and martingales.
* `MeasureTheory.Submartingale.aemeasurable_iSup_ofReal_of_isRightContinuous`,
  `MeasureTheory.Martingale.aemeasurable_iSup_eNorm_of_isRightContinuous`: the same for the
  supremum over all times.
* `MeasureTheory.Submartingale.mul_measure_exists_le_lt_le_setIntegral`,
  `MeasureTheory.Submartingale.mul_measure_exists_le_lt_le_setIntegral_posPart`: the event-refined
  inequalities over all times `t ≤ T`, for right-continuous paths.
* `MeasureTheory.Submartingale.mul_measure_exists_le_lt_le`,
  `MeasureTheory.Submartingale.mul_measure_exists_le_lt_le_integral_posPart`: the maximal
  inequalities over all times `t ≤ T`, for right-continuous paths.
* `MeasureTheory.Submartingale.mul_measure_exists_lt_le_iSup`,
  `MeasureTheory.Submartingale.mul_measure_exists_lt_le_iSup_integral_posPart`: the maximal
  inequalities over all times, for right-continuous paths.
* `MeasureTheory.Submartingale.sq_mul_measure_lt_iSup_sqrt_le`: the level sets of
  `sup_{t ≤ T} √f_t` satisfy `c² μ{c < sup √f} ≤ E[f_T]`.
* `MeasureTheory.Submartingale.lintegral_iSup_sqrt_le`,
  `MeasureTheory.Submartingale.lintegral_iSup_sqrt_le_integral_posPart`: the bound on
  `E[sup_{t ≤ T} √f_t]`, for nonnegative and general real submartingales.
* `MeasureTheory.Martingale.submartingale_norm`: the norm of a Banach-valued martingale is a
  submartingale, using Mathlib's conditional Jensen inequality `norm_condExp_le`.
* `MeasureTheory.Submartingale.tsum_setLIntegral_ofReal_le`: the submartingale inequality for
  positive parts summed over countably many disjoint events, each known at its own time before
  `n`; the finite and norm forms below are derived from it.
* `MeasureTheory.Submartingale.sum_setIntegral_le_integral`,
  `MeasureTheory.Submartingale.mul_measure_exists_le_le_le`: the submartingale inequality summed
  over disjoint adapted events and the weak maximal inequality for a submartingale indexed by `ℕ`
  with almost everywhere nonnegative terminal value, on a filtration with σ-finite levels, split
  along the first-crossing events `MeasureTheory.firstCrossingSet`.
* `MeasureTheory.Martingale.sum_setIntegral_firstCrossingSet_norm_le`: Jensen's inequality on the
  first-crossing events of the norm of a martingale indexed by `ℕ`.
* `MeasureTheory.Martingale.mul_measure_exists_le_norm_le_le`: the weak maximal inequality for
  the norm of a martingale indexed by `ℕ` on a filtration with σ-finite levels.
* `MeasureTheory.Martingale.tsum_setLIntegral_eNorm_le`: Jensen's inequality on countably many
  disjoint events, each known at its own time before `n`, for the norm of a martingale.
* `MeasureTheory.Martingale.mul_measure_le_runningMax_le`: the weak maximal inequality for the
  running maximum `TauCeti.runningMax` of the norm of a martingale indexed by `ℤ`, over the whole
  past, on a filtration with σ-finite levels, derived from the countable-time first-crossing
  inequality `TauCeti.mul_measure_lt_iSup_le_setLIntegral`.
* `MeasureTheory.Martingale.mul_measure_exists_le_norm_lt_le`: the weak maximal inequality for
  martingale norms.
* `MeasureTheory.Martingale.mul_measure_exists_norm_lt_le_iSup`: the weak maximal inequality for
  martingale norms over all times.
* `MeasureTheory.Martingale.measure_exists_le_norm_lt_le`: a terminal L¹ bound gives an outer
  probability bound for the path-error event.
* `MeasureTheory.Martingale.tendsto_measure_exists_le_norm_sub_lt`: terminal L¹ convergence
  implies uniform convergence in outer probability on the same horizon.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Theorem 1.3.8.
* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999,
  Theorem II.1.7.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal ENNReal

namespace MeasureTheory.Submartingale

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m0} {f : ι → Ω → ℝ}

/-- **Event-refined Doob inequality on a finite set.** The terminal expectation is restricted
to the same crossing event, even when the terminal time does not belong to the sampled set. -/
theorem mul_measure_exists_mem_le_le_setIntegral [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (hnonneg : 0 ≤ f) (ε : ℝ≥0) {F : Finset ι} {T : ι}
    (hF : ∀ t ∈ F, t ≤ T) :
    ε * μ {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω} ≤
      ENNReal.ofReal (∫ ω in {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω}, f T ω ∂μ) := by
  classical
  obtain hEmpty | hne := F.eq_empty_or_nonempty
  · simp [hEmpty]
  -- Sample exactly F, not F ∪ {T}: adding T would enlarge the event on the right.
  set n := F.card - 1
  have hcard : F.card = n + 1 := (Nat.sub_add_cancel hne.card_pos).symm
  let e := F.orderEmbOfFin hcard
  let τ : ℕ → ι := fun j ↦ e ⟨min j n, by omega⟩
  have hτ : Monotone τ := fun i j hij ↦ e.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hij))
  have hmem (j : ℕ) : τ j ∈ F := F.orderEmbOfFin_mem hcard _
  have hτn : τ n = F.max' hne := by
    simpa [τ, e] using Finset.orderEmbOfFin_last hcard (Nat.succ_pos n)
  let 𝒢 : Filtration ℕ m0 := ℱ.comp hτ
  have hg : Submartingale (fun j ↦ f (τ j)) 𝒢 μ := hf.comp hτ
  have hset : {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω} = {ω | (ε : ℝ) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ f (τ k) ω} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.le_sup'_iff]
    constructor
    · rintro ⟨t, ht, hεt⟩
      obtain ⟨i, rfl⟩ : t ∈ range e := by
        rw [Finset.range_orderEmbOfFin]
        exact ht
      exact ⟨i, Finset.mem_range.2 i.isLt, by simpa [τ, min_eq_left (by omega : (i : ℕ) ≤ n)]⟩
    · rintro ⟨j, _, hεj⟩
      exact ⟨τ j, hmem j, hεj⟩
  have hmeas : MeasurableSet[ℱ (τ n)] {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω} := by
    simp only [← exists_prop, ofPred_exists]
    apply F.measurableSet_biUnion
    intro t ht
    exact measurableSet_le measurable_const
      (((hf.stronglyAdapted t).mono (ℱ.mono (by rw [hτn]; exact F.le_max' t ht))).measurable)
  calc ε * μ {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω}
      ≤ ENNReal.ofReal (∫ ω in {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω}, f (τ n) ω ∂μ) := by
        rw [hset]
        exact maximal_ineq hg (fun _ ↦ hnonneg _) n
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hf.setIntegral_le (hF _ (hmem n)) hmeas)

/-- **Doob's maximal inequality over a finite set of times.** For a nonnegative submartingale `f`
and a finite set `F` of times `≤ T`, `ε P(∃ t ∈ F, ε ≤ f_t) ≤ E[f_T]`. -/
theorem mul_measure_exists_mem_le_le [IsFiniteMeasure μ] (hf : Submartingale f ℱ μ)
    (hnonneg : 0 ≤ f) (ε : ℝ≥0) {F : Finset ι} {T : ι} (hF : ∀ t ∈ F, t ≤ T) :
    ε * μ {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω} ≤ ENNReal.ofReal (∫ ω, f T ω ∂μ) :=
  (hf.mul_measure_exists_mem_le_le_setIntegral hnonneg ε hF).trans
    (ENNReal.ofReal_le_ofReal
      (setIntegral_le_integral (hf.integrable T) (Eventually.of_forall (hnonneg T))))

/-- **Event-refined Doob inequality on a countable set.** Sampling need not include the
terminal time; the expectation is restricted to exactly the sampled crossing event. -/
theorem mul_measure_exists_mem_le_le_setIntegral_of_countable [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (hnonneg : 0 ≤ f) (ε : ℝ≥0)
    {S : Set ι} (hS : S.Countable) {T : ι} (hST : ∀ t ∈ S, t ≤ T) :
    ε * μ {ω | ∃ t ∈ S, (ε : ℝ) ≤ f t ω} ≤
      ENNReal.ofReal (∫ ω in {ω | ∃ t ∈ S, (ε : ℝ) ≤ f t ω}, f T ω ∂μ) := by
  classical
  have := hS.to_subtype
  let A : Finset S → Set Ω := fun F ↦ {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω}
  have hdir : Directed (· ⊆ ·) A := fun F G ↦ ⟨F ∪ G,
    fun _ ⟨t, ht, h⟩ ↦ ⟨t, Finset.mem_union_left _ ht, h⟩,
    fun _ ⟨t, ht, h⟩ ↦ ⟨t, Finset.mem_union_right _ ht, h⟩⟩
  have hUnion : (⋃ F, A F) = {ω | ∃ t ∈ S, (ε : ℝ) ≤ f t ω} := by
    simpa only [A, ← exists_prop, Set.ofPred_exists, iUnion_subtype] using
      (Set.iUnion_eq_iUnion_finset (fun t : S ↦ {ω | (ε : ℝ) ≤ f t ω})).symm
  rw [← hUnion, hdir.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro F
  have hbound := hf.mul_measure_exists_mem_le_le_setIntegral hnonneg ε
    (F := F.map (Function.Embedding.subtype _)) (T := T) (by
      intro t ht
      obtain ⟨⟨t, htS⟩, _, rfl⟩ := Finset.mem_map.1 ht
      exact hST t htS)
  have hset : {ω | ∃ t ∈ F.map (Function.Embedding.subtype _), (ε : ℝ) ≤ f t ω} = A F := by
    ext ω
    simp [A]
  rw [hset] at hbound
  refine hbound.trans (ENNReal.ofReal_le_ofReal (setIntegral_mono_set
    (hf.integrable T).integrableOn (Eventually.of_forall (fun _ ↦ hnonneg T _)) ?_))
  exact Eventually.of_forall (subset_iUnion A F)

/-- The event-refined Doob inequality also holds for strict crossings on a countable set. -/
theorem mul_measure_exists_mem_lt_le_setIntegral_of_countable [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (hnonneg : 0 ≤ f) (ε : ℝ≥0)
    {S : Set ι} (hS : S.Countable) {T : ι} (hST : ∀ t ∈ S, t ≤ T) :
    ε * μ {ω | ∃ t ∈ S, (ε : ℝ) < f t ω} ≤
      ENNReal.ofReal (∫ ω in {ω | ∃ t ∈ S, (ε : ℝ) < f t ω}, f T ω ∂μ) := by
  obtain ⟨δ, hδanti, hδlt, hδlim⟩ := exists_seq_strictAnti_tendsto ε
  let A : ℕ → Set Ω := fun n ↦ {ω | ∃ t ∈ S, (δ n : ℝ) ≤ f t ω}
  have hmono : Monotone A := by
    intro i j hij ω ⟨t, ht, h⟩
    refine ⟨t, ht, le_trans ?_ h⟩
    exact_mod_cast hδanti.antitone hij
  have hsub (n : ℕ) : A n ⊆ {ω | ∃ t ∈ S, (ε : ℝ) < f t ω} := by
    rintro ω ⟨t, ht, h⟩
    have hn : (ε : ℝ) < δ n := hδlt n
    exact ⟨t, ht, hn.trans_le h⟩
  have hUnion : (⋃ n, A n) = {ω | ∃ t ∈ S, (ε : ℝ) < f t ω} := by
    apply Subset.antisymm (iUnion_subset hsub)
    rintro ω ⟨t, ht, h⟩
    obtain ⟨n, hn⟩ := ((NNReal.tendsto_coe.2 hδlim).eventually (Iio_mem_nhds h)).exists
    exact mem_iUnion.2 ⟨n, t, ht, hn.le⟩
  rw [← hUnion, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  calc ε * μ (A n) ≤ δ n * μ (A n) := by gcongr; exact (hδlt n).le
    _ ≤ ENNReal.ofReal (∫ ω in A n, f T ω ∂μ) :=
      hf.mul_measure_exists_mem_le_le_setIntegral_of_countable hnonneg (δ n) hS hST
    _ ≤ _ := ENNReal.ofReal_le_ofReal (setIntegral_mono_set
      (hf.integrable T).integrableOn (Eventually.of_forall (fun _ ↦ hnonneg T _))
      (Eventually.of_forall (by rw [hUnion]; exact hsub n)))

/-- **Event-refined positive-part Doob inequality on a finite set.** No sign assumption on `f` or
positivity side condition on `ε` is needed. -/
theorem mul_measure_exists_mem_le_le_setIntegral_posPart [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (ε : ℝ≥0) {F : Finset ι} {T : ι} (hF : ∀ t ∈ F, t ≤ T) :
    ε * μ {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω} ≤
      ENNReal.ofReal (∫ ω in {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω}, (f⁺) T ω ∂μ) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hset : {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω} = {ω | ∃ t ∈ F, (ε : ℝ) ≤ (f⁺) t ω} := by
    ext ω
    simp only [mem_ofPred_eq, Pi.posPart_apply, posPart_def, le_max_iff]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      ⟨Or.inl, fun h ↦ h.resolve_right hε_pos.not_ge⟩
  rw [hset]
  exact hf.pos.mul_measure_exists_mem_le_le_setIntegral (fun _ _ ↦ posPart_nonneg _) ε hF

/-- **Positive-part Doob maximal inequality on a finite set.** -/
theorem mul_measure_exists_mem_le_le_integral_posPart [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (ε : ℝ≥0) {F : Finset ι} {T : ι} (hF : ∀ t ∈ F, t ≤ T) :
    ε * μ {ω | ∃ t ∈ F, (ε : ℝ) ≤ f t ω} ≤ ENNReal.ofReal (∫ ω, (f⁺) T ω ∂μ) :=
  (hf.mul_measure_exists_mem_le_le_setIntegral_posPart ε hF).trans
    (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hf.pos.integrable T)
      (Eventually.of_forall fun _ ↦ posPart_nonneg _)))

/-- **Event-refined positive-part Doob inequality for strict crossings on a countable set.** -/
theorem mul_measure_exists_mem_lt_le_setIntegral_posPart_of_countable [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (ε : ℝ≥0) {S : Set ι} (hS : S.Countable) {T : ι}
    (hST : ∀ t ∈ S, t ≤ T) :
    ε * μ {ω | ∃ t ∈ S, (ε : ℝ) < f t ω} ≤
      ENNReal.ofReal (∫ ω in {ω | ∃ t ∈ S, (ε : ℝ) < f t ω}, (f⁺) T ω ∂μ) := by
  have hset : {ω | ∃ t ∈ S, (ε : ℝ) < f t ω} = {ω | ∃ t ∈ S, (ε : ℝ) < (f⁺) t ω} := by
    ext ω
    simp only [mem_ofPred_eq, Pi.posPart_apply, posPart_def, lt_max_iff]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      ⟨Or.inl, fun h ↦ h.resolve_right (not_lt_of_ge ε.coe_nonneg)⟩
  rw [hset]
  exact hf.pos.mul_measure_exists_mem_lt_le_setIntegral_of_countable
    (fun _ _ ↦ posPart_nonneg _) ε hS hST

/-- **Almost sure finiteness of the supremum of a submartingale on a countable set.** Any real
submartingale on a finite measure space has almost everywhere finite supremum
`⨆ t ∈ S, ENNReal.ofReal (f t ω) < ∞` over any countable set `S` of times `≤ T`. -/
theorem ae_biSup_ofReal_lt_top [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) {S : Set ι} (hS : S.Countable) {T : ι} (hST : ∀ t ∈ S, t ≤ T) :
    ∀ᵐ ω ∂μ, (⨆ t ∈ S, ENNReal.ofReal (f t ω)) < ∞ := by
  rw [ae_iff]
  set A : Set Ω := {ω | ¬ (⨆ t ∈ S, ENNReal.ofReal (f t ω)) < ∞}
  by_contra hA
  set C : ℝ≥0∞ := ENNReal.ofReal (∫ ω, (f⁺) T ω ∂μ)
  have hle (n : ℕ) : (n : ℝ≥0∞) ≤ C / μ A := by
    refine (ENNReal.le_div_iff_mul_le (.inl hA) (.inl (measure_ne_top μ A))).2 ?_
    have hsub : A ⊆ {ω | ∃ t ∈ S, ((n : ℝ≥0) : ℝ) < f t ω} := fun ω hω ↦ by
      rw [mem_ofPred_eq, not_lt, top_le_iff] at hω
      have hlt : ((n : ℝ≥0) : ℝ≥0∞) < ⨆ t ∈ S, ENNReal.ofReal (f t ω) := by
        rw [hω]
        exact ENNReal.coe_lt_top
      simpa only [mem_ofPred_eq, lt_iSup_iff, exists_prop, ENNReal.coe_lt_ofReal] using hlt
    exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      ((hf.mul_measure_exists_mem_lt_le_setIntegral_posPart_of_countable n hS hST).trans
        (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hf.pos.integrable T)
          (Eventually.of_forall fun _ ↦ posPart_nonneg _))))
  have htop : C / μ A = ∞ :=
    top_unique (le_of_tendsto' ENNReal.tendsto_nat_nhds_top hle)
  exact (ENNReal.div_lt_top ENNReal.ofReal_ne_top hA).ne htop

section ContinuousTime

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **Almost everywhere measurability of the running positive-part supremum of a right-continuous
submartingale.** -/
theorem aemeasurable_iSup_ofReal (hf : Submartingale f ℱ μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ f u ω) (Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (f t ω)) μ :=
  aemeasurable_iSup_le_ofReal
    (fun t ↦ ((hf.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl).aemeasurable) hcont

/-- When the times form a second-countable linear order with its order topology, the supremum over
all times of the positive part of a right-continuous submartingale is almost everywhere
measurable. -/
theorem aemeasurable_iSup_ofReal_of_isRightContinuous (hf : Submartingale f ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (f · ω)) :
    AEMeasurable (fun ω ↦ ⨆ t, ENNReal.ofReal (f t ω)) μ :=
  TauCeti.aemeasurable_iSup_of_forall_biSup_le fun _ ↦
    hf.aemeasurable_iSup_ofReal (hcont.mono fun _ h t _ ↦ h t)

/-- **Event-refined Doob inequality in continuous time.** Almost surely right-continuous paths
allow all times before the terminal time, retaining the same strict crossing event in the
terminal expectation. The measure need not be complete and the filtration need not be usual. -/
theorem mul_measure_exists_le_lt_le_setIntegral [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (hnonneg : 0 ≤ f) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ f u ω) (Ioi t) t)
    (ε : ℝ≥0) :
    ε * μ {ω | ∃ t ≤ T, (ε : ℝ) < f t ω} ≤
      ENNReal.ofReal (∫ ω in {ω | ∃ t ≤ T, (ε : ℝ) < f t ω}, f T ω ∂μ) := by
  obtain ⟨S, hSc, hST, hS⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_exists_mem_lt (α := ℝ) T
  have heq : {ω | ∃ t ≤ T, (ε : ℝ) < f t ω} =ᵐ[μ]
      {ω | ∃ t ∈ S, (ε : ℝ) < f t ω} := by
    filter_upwards [hcont] with ω hω
    exact ⟨fun ⟨t, ht, h⟩ ↦ by
      obtain ⟨s, hs, hεs⟩ := hS hω ht h
      exact ⟨s, hs, hεs⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨t, hST ht, h⟩⟩
  rw [measure_congr heq, setIntegral_congr_set heq]
  exact hf.mul_measure_exists_mem_lt_le_setIntegral_of_countable hnonneg ε hSc
    (fun _ ht ↦ hST ht)

/-- **Doob's maximal inequality in continuous time.** Let `f` be a nonnegative submartingale
indexed by a second countable time set, such as `ℝ≥0`, whose paths are almost surely
right-continuous at every time before `T`. Then `ε P(∃ t ≤ T, ε < f_t) ≤ E[f_T]`. -/
theorem mul_measure_exists_le_lt_le [IsFiniteMeasure μ] (hf : Submartingale f ℱ μ)
    (hnonneg : 0 ≤ f) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ f u ω) (Ioi t) t) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t ≤ T, (ε : ℝ) < f t ω} ≤ ENNReal.ofReal (∫ ω, f T ω ∂μ) :=
  (hf.mul_measure_exists_le_lt_le_setIntegral hnonneg hcont ε).trans
    (ENNReal.ofReal_le_ofReal
      (setIntegral_le_integral (hf.integrable T) (Eventually.of_forall (hnonneg T))))

/-- **Event-refined positive-part Doob inequality for strict crossings in continuous time.** -/
theorem mul_measure_exists_le_lt_le_setIntegral_posPart [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ f u ω) (Ioi t) t) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t ≤ T, (ε : ℝ) < f t ω} ≤
      ENNReal.ofReal (∫ ω in {ω | ∃ t ≤ T, (ε : ℝ) < f t ω}, (f⁺) T ω ∂μ) := by
  have hset : {ω | ∃ t ≤ T, (ε : ℝ) < f t ω} = {ω | ∃ t ≤ T, (ε : ℝ) < (f⁺) t ω} := by
    ext ω
    simp only [mem_ofPred_eq, Pi.posPart_apply, posPart_def, lt_max_iff]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      ⟨Or.inl, fun h ↦ h.resolve_right (not_lt_of_ge ε.coe_nonneg)⟩
  rw [hset]
  refine hf.pos.mul_measure_exists_le_lt_le_setIntegral (fun _ _ ↦ posPart_nonneg _)
    (hcont.mono fun _ hω t ht ↦ ?_) ε
  simpa only [Pi.posPart_apply, posPart_def] using (hω t ht).sup continuousWithinAt_const

/-- **Positive-part Doob maximal inequality for strict crossings in continuous time.** -/
theorem mul_measure_exists_le_lt_le_integral_posPart [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ f u ω) (Ioi t) t) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t ≤ T, (ε : ℝ) < f t ω} ≤ ENNReal.ofReal (∫ ω, (f⁺) T ω ∂μ) :=
  (hf.mul_measure_exists_le_lt_le_setIntegral_posPart hcont ε).trans
    (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hf.pos.integrable T)
      (Eventually.of_forall fun _ ↦ posPart_nonneg _)))

/-- **Positive-part Doob maximal inequality over all times.** For a real submartingale `f` with
almost surely right-continuous paths, `ε P(∃ t, ε < f_t) ≤ sup_t E[f_t⁺]`. The event need not be
measurable; the bound holds for its outer measure. -/
theorem mul_measure_exists_lt_le_iSup_integral_posPart [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (f · ω)) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t, (ε : ℝ) < f t ω} ≤ ⨆ t, ENNReal.ofReal (∫ ω, (f⁺) t ω ∂μ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  -- Exhaust the times by a cofinal sequence of horizons.
  obtain ⟨T, hT, hT_top⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hunion : {ω | ∃ t, (ε : ℝ) < f t ω} = ⋃ k, {ω | ∃ t ≤ T k, (ε : ℝ) < f t ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨_, t, _, ht⟩ ↦ ⟨t, ht⟩⟩
    obtain ⟨k, hk⟩ := (hT_top.eventually_ge_atTop t).exists
    exact ⟨k, t, hk, ht⟩
  have hmono : Monotone fun k ↦ {ω | ∃ t ≤ T k, (ε : ℝ) < f t ω} :=
    fun k l hkl ω ⟨t, ht, h⟩ ↦ ⟨t, ht.trans (hT hkl), h⟩
  rw [hunion, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun k ↦ (hf.mul_measure_exists_le_lt_le_integral_posPart
    (hcont.mono fun ω hω t _ ↦ hω t) ε).trans
      (le_iSup (fun t ↦ ENNReal.ofReal (∫ ω, (f⁺) t ω ∂μ)) (T k))

/-- **Doob's maximal inequality over all times.** For a nonnegative submartingale `f` with almost
surely right-continuous paths, `ε P(∃ t, ε < f_t) ≤ sup_t E[f_t]`. The event need not be measurable;
the bound holds for its outer measure. -/
theorem mul_measure_exists_lt_le_iSup [IsFiniteMeasure μ] (hf : Submartingale f ℱ μ)
    (hnonneg : 0 ≤ f) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (f · ω)) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t, (ε : ℝ) < f t ω} ≤ ⨆ t, ENNReal.ofReal (∫ ω, f t ω ∂μ) := by
  simpa only [posPart_of_nonneg hnonneg] using
    hf.mul_measure_exists_lt_le_iSup_integral_posPart hcont ε

/-- **Level sets of the running maximum of `√f`.** For a nonnegative submartingale `f` whose
paths are almost surely right-continuous before `T`, and any level `c ≥ 0`, the set where
`sup_{t ≤ T} √f_t` exceeds `c` is the set where some `f_t` with `t ≤ T` exceeds `c²`, so
`c² μ{c < sup √f} ≤ E[f_T]`. -/
theorem sq_mul_measure_lt_iSup_sqrt_le [IsFiniteMeasure μ] (hf : Submartingale f ℱ μ)
    (hnonneg : 0 ≤ f) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ f u ω) (Ioi t) t) (c : ℝ≥0) :
    (c : ℝ≥0∞) ^ 2 * μ {ω | (c : ℝ≥0∞) < ⨆ t ≤ T, ENNReal.ofReal √(f t ω)} ≤
      ENNReal.ofReal (∫ ω, f T ω ∂μ) := by
  -- `c = √(c²)`, read in `ℝ≥0∞`.
  have hsqrt : (c : ℝ≥0∞) = ENNReal.ofReal √((c ^ 2 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pow, Real.sqrt_sq c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hset : {ω | (c : ℝ≥0∞) < ⨆ t ≤ T, ENNReal.ofReal √(f t ω)} =
      {ω | ∃ t ≤ T, ((c ^ 2 : ℝ≥0) : ℝ) < f t ω} := by
    ext ω
    simp only [mem_ofPred_eq, lt_iSup_iff, exists_prop, hsqrt,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_lt_sqrt_iff (NNReal.coe_nonneg _)]
  have hmax := hf.mul_measure_exists_le_lt_le hnonneg hcont (c ^ 2)
  rwa [← hset, ENNReal.coe_pow] at hmax

/-- **The running maximum of the square root of a submartingale, in `L¹`.** For a nonnegative
submartingale `f` whose paths are almost surely right-continuous before `T`, the extended integral
satisfies `∫⁻ sup_{t ≤ T} √f_t ≤ μ(Ω) + 2 E[f_T]`. For a finite measure the right-hand side is
finite, so the running maximum is integrable; for an infinite measure it is `∞` and the bound is
vacuous. The integrand is almost everywhere measurable by
`MeasureTheory.aemeasurable_iSup_le_ofReal`. -/
theorem lintegral_iSup_sqrt_le (hf : Submartingale f ℱ μ)
    (hnonneg : 0 ≤ f) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ f u ω) (Ioi t) t) :
    ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal √(f t ω) ∂μ ≤
      μ univ + 2 * ENNReal.ofReal (∫ ω, f T ω ∂μ) := by
  -- for an infinite measure the right-hand side is `∞`
  by_cases hμ : μ univ = ∞
  · simp [hμ]
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
  set Y : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal √(f t ω)
  set E := ENNReal.ofReal (∫ ω, f T ω ∂μ)
  -- The level sets `{2^k < Y}` have measure at most `E / 4^k`, written as
  -- `2^k μ{2^k < Y} ≤ 2⁻ᵏ E`, the form in which they are summed over `k`.
  have hlevel (k : ℕ) : (2 : ℝ≥0∞) ^ k * μ {ω | 2 ^ k < Y ω} ≤ 2⁻¹ ^ k * E := by
    have h := hf.sq_mul_measure_lt_iSup_sqrt_le hnonneg hcont (2 ^ k)
    push_cast at h
    -- `2^k = 2⁻ᵏ (2^k)²`, since `2⁻ᵏ 2ᵏ = 1`.
    have hinv : (2 : ℝ≥0∞)⁻¹ ^ k * 2 ^ k = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    calc (2 : ℝ≥0∞) ^ k * μ {ω | 2 ^ k < Y ω}
        = 2⁻¹ ^ k * ((2 ^ k) ^ 2 * μ {ω | 2 ^ k < Y ω}) := by
          rw [sq, ← mul_assoc, ← mul_assoc, hinv, one_mul]
      _ ≤ 2⁻¹ ^ k * E := by gcongr
  -- Replace the level sets by measurable supersets of the same measure.
  set B : ℕ → Set Ω := fun k ↦ toMeasurable μ {ω | 2 ^ k < Y ω}
  calc ∫⁻ ω, Y ω ∂μ
      ≤ ∫⁻ ω, 1 + ∑' k : ℕ, (B k).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ k) ω ∂μ := by
        refine lintegral_mono fun ω ↦ (ENNReal.le_one_add_tsum_pow_indicator (Y ω)).trans ?_
        gcongr with k
        split_ifs with h
        · rw [indicator_of_mem (subset_toMeasurable μ _ h)]
        · exact bot_le
    _ = μ univ + ∑' k : ℕ, 2 ^ k * μ {ω | 2 ^ k < Y ω} := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
          lintegral_tsum fun k ↦ (measurable_const.indicator
            (measurableSet_toMeasurable _ _)).aemeasurable]
        simp_rw [lintegral_indicator_const (measurableSet_toMeasurable _ _),
          measure_toMeasurable]
    _ ≤ μ univ + ∑' k : ℕ, 2⁻¹ ^ k * E := add_le_add le_rfl (tsum_le_tsum hlevel)
    _ = μ univ + 2 * E := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- **The running maximum of the square root of a real submartingale, in `L¹`.** For a
submartingale `f` whose paths are almost surely right-continuous before `T`, the extended integral
satisfies `∫⁻ sup_{t ≤ T} √f_t ≤ μ(Ω) + 2 E[f_T⁺]`, where `√x = 0` for `x ≤ 0`. -/
theorem lintegral_iSup_sqrt_le_integral_posPart (hf : Submartingale f ℱ μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ f u ω) (Ioi t) t) :
    ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal √(f t ω) ∂μ ≤
      μ univ + 2 * ENNReal.ofReal (∫ ω, (f⁺) T ω ∂μ) := by
  -- `√` vanishes on nonpositive reals, so it does not see the negative part.
  have hsqrt (t : ι) (ω : Ω) : √((f⁺) t ω) = √(f t ω) := by
    simp only [Pi.posPart_apply]
    rcases le_total 0 (f t ω) with h | h
    · rw [posPart_eq_self.2 h]
    · rw [posPart_eq_zero.2 h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
  simpa only [hsqrt] using hf.pos.lintegral_iSup_sqrt_le (fun _ _ ↦ posPart_nonneg _)
    (hcont.mono fun _ hω t ht ↦ by
      simpa only [Pi.posPart_apply, posPart_def] using (hω t ht).sup continuousWithinAt_const)

end ContinuousTime

end MeasureTheory.Submartingale

namespace MeasureTheory

section FirstCrossing

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω}

/-- **Submartingale inequality on countably many disjoint adapted events**, for positive parts:
if the events `C k` are pairwise disjoint and each `C k` is known at a time `τ k ≤ n`, then
`∑ₖ E[(f_{τ k})⁺ 1_{C k}] ≤ E[f_n⁺]`. The measure need not be finite. -/
theorem Submartingale.tsum_setLIntegral_ofReal_le {ι κ : Type*} [Preorder ι] [Countable κ]
    {μ : Measure Ω} {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {f : ι → Ω → ℝ}
    (hf : Submartingale f ℱ μ) {n : ι} (τ : κ → ι) (hτ : ∀ k, τ k ≤ n) {C : κ → Set Ω}
    (hC : ∀ k, MeasurableSet[ℱ (τ k)] (C k)) (hdisj : Pairwise (Function.onFun Disjoint C)) :
    ∑' k, ∫⁻ ω in C k, ENNReal.ofReal (f (τ k) ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ :=
  calc ∑' k, ∫⁻ ω in C k, ENNReal.ofReal (f (τ k) ω) ∂μ
      ≤ ∑' k, ∫⁻ ω in C k, ENNReal.ofReal (f n ω) ∂μ :=
        tsum_le_tsum fun k ↦ hf.setLIntegral_ofReal_le (hτ k) (hC k)
    _ = ∫⁻ ω in ⋃ k, C k, ENNReal.ofReal (f n ω) ∂μ :=
        (lintegral_iUnion (fun k ↦ ℱ.le _ _ (hC k)) hdisj _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ := setLIntegral_le_lintegral _ _

/-- **Submartingale inequality on disjoint adapted events** for a submartingale indexed by `ℕ`: if
`C_j` is `ℱ j`-measurable for each `j`, the `C_j` are pairwise disjoint and `f_n ≥ 0` almost
everywhere, then `∑_{j ≤ n} E[f_j 1_{C_j}] ≤ E[f_n]`. The first-crossing events
`firstCrossingSet` are the main example. The measure need not be finite. -/
theorem Submartingale.sum_setIntegral_le_integral {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → ℝ} (hf : Submartingale f ℱ μ) {n : ℕ}
    (hnonneg : 0 ≤ᵐ[μ] f n) {C : ℕ → Set Ω} (hC : ∀ j, MeasurableSet[ℱ j] (C j))
    (hdisj : Pairwise (Function.onFun Disjoint C)) :
    ∑ j ∈ Finset.range (n + 1), ∫ ω in C j, f j ω ∂μ ≤ ∫ ω, f n ω ∂μ := by
  -- Bound each set integral by that of the positive part, and apply the countable bound to the
  -- events indexed by `range (n + 1)`.
  have hfin (j : ℕ) : ∫⁻ ω in C j, ENNReal.ofReal (f j ω) ∂μ ≠ ∞ :=
    (hf.integrable j).integrableOn.lintegral_lt_top.ne
  calc ∑ j ∈ Finset.range (n + 1), ∫ ω in C j, f j ω ∂μ
      ≤ ∑ j ∈ Finset.range (n + 1), (∫⁻ ω in C j, ENNReal.ofReal (f j ω) ∂μ).toReal :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hf.integrable j).integrableOn]
          exact sub_le_self _ ENNReal.toReal_nonneg
    _ = (∑' j : Finset.range (n + 1), ∫⁻ ω in C j, ENNReal.ofReal (f j ω) ∂μ).toReal := by
        rw [Finset.tsum_subtype (Finset.range (n + 1))
          fun j ↦ ∫⁻ ω in C j, ENNReal.ofReal (f j ω) ∂μ, ENNReal.toReal_sum fun j _ ↦ hfin j]
    _ ≤ (∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ).toReal :=
        ENNReal.toReal_mono (hf.integrable n).lintegral_lt_top.ne <|
          hf.tsum_setLIntegral_ofReal_le (C := fun j : Finset.range (n + 1) ↦ C j) (fun j ↦ j.val)
            (fun j ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 j.property)) (fun j ↦ hC j)
            fun i j hij ↦ hdisj (Subtype.coe_injective.ne hij)
    _ = ∫ ω, f n ω ∂μ :=
        (integral_eq_lintegral_of_nonneg_ae hnonneg (hf.integrable n).aestronglyMeasurable).symm

/-- **Doob's weak maximal inequality for a submartingale indexed by `ℕ`** on a filtration with
σ-finite levels: if `f_n ≥ 0` almost everywhere, then `ε μ(∃ j ≤ n, ε ≤ f_j) ≤ E[f_n]`. The
measure need not be finite. -/
theorem Submartingale.mul_measure_exists_le_le_le {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → ℝ} (hf : Submartingale f ℱ μ) (ε : ℝ≥0) (n : ℕ)
    (hnonneg : 0 ≤ᵐ[μ] f n) :
    ε * μ {ω | ∃ j ≤ n, (ε : ℝ) ≤ f j ω} ≤ ENNReal.ofReal (∫ ω, f n ω ∂μ) := by
  -- Split the event according to the first time at which `f` reaches `ε`.
  have hC := hf.stronglyAdapted.adapted.measurableSet_firstCrossingSet (ε : ℝ)
  -- On its own crossing event, `f j ≥ ε ≥ 0`.
  have hnonneg_on (j : ℕ) : 0 ≤ᵐ[μ.restrict (firstCrossingSet f ε j)] f j :=
    (ae_restrict_iff' (ℱ.le j _ (hC j))).2 <|
      ae_of_all _ fun _ hω ↦ ε.coe_nonneg.trans (mem_firstCrossingSet.1 hω).1
  calc (ε : ℝ≥0∞) * μ {ω | ∃ j ≤ n, (ε : ℝ) ≤ f j ω}
      ≤ ∑ j ∈ Finset.range (n + 1), (ε : ℝ≥0∞) * μ (firstCrossingSet f ε j) := by
        rw [← biUnion_firstCrossingSet, ← Finset.mul_sum]
        gcongr
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          ENNReal.ofReal (∫ ω in firstCrossingSet f ε j, f j ω ∂μ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable j).integrableOn
          (hnonneg_on j), ← setLIntegral_const]
        refine setLIntegral_mono' (ℱ.le j _ (hC j)) fun ω hω ↦ ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (mem_firstCrossingSet.1 hω).1
    _ = ENNReal.ofReal
          (∑ j ∈ Finset.range (n + 1), ∫ ω in firstCrossingSet f ε j, f j ω ∂μ) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ setIntegral_nonneg_ae (ℱ.le j _ (hC j))
          (ae_of_all _ fun _ hω ↦ ε.coe_nonneg.trans (mem_firstCrossingSet.1 hω).1)).symm
    _ ≤ ENNReal.ofReal (∫ ω, f n ω ∂μ) :=
        ENNReal.ofReal_le_ofReal <| hf.sum_setIntegral_le_integral hnonneg hC
          (pairwise_disjoint_firstCrossingSet f ε)

end FirstCrossing

end MeasureTheory

namespace MeasureTheory.Martingale

variable {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The norm of a Banach-valued martingale is a submartingale. -/
theorem submartingale_norm [Preorder ι] {ℱ : Filtration ι mΩ}
    {M : ι → Ω → E} (hM : Martingale M ℱ μ) :
    Submartingale (fun t ω ↦ ‖M t ω‖) ℱ μ := by
  refine ⟨fun t ↦ (hM.stronglyAdapted t).norm, fun {s t} hst ↦ ?_,
    fun t ↦ (hM.integrable t).norm⟩
  filter_upwards [norm_condExp_le (m := ℱ s) (M t), hM.condExp_ae_eq hst] with ω h₁ h₂
  simpa only [h₂] using h₁

/-- **Maximal inequality for approximation by conditional expectations.**
On a countable set of times up to `T`, the L¹ error of approximating `M T` by `g` controls
the measure of the event that the error reaches `ε`. The variable `g` need not be measurable
at time `T`. Taking `g = 0` gives the weak maximal inequality for the norm. -/
theorem mul_measure_exists_mem_le_norm_sub_condExp_le_eLpNorm_sub
    [LinearOrder ι] [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ} {M : ι → Ω → E}
    (hM : Martingale M ℱ μ) {S : Set ι} {T : ι}
    (hS : S.Countable) (hST : ∀ t ∈ S, t ≤ T) {g : Ω → E} (hg : Integrable g μ) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t ∈ S, (ε : ℝ) ≤ ‖M t ω - μ[g | ℱ t] ω‖} ≤ eLpNorm (M T - g) 1 μ := by
  have hN := hM.sub (martingale_condExp g ℱ μ)
  have hterm : M T - μ[g | ℱ T] =ᵐ[μ] μ[M T - g | ℱ T] :=
    ((hM.condExp_ae_eq (le_refl T)).symm.sub EventuallyEq.rfl).trans
      (condExp_sub (hM.integrable T) hg (ℱ T)).symm
  refine (hN.submartingale_norm.mul_measure_exists_mem_le_le_setIntegral_of_countable
    (fun _ _ ↦ norm_nonneg _) ε hS hST).trans ?_
  refine (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hN.integrable T).norm
    (.of_forall fun _ ↦ norm_nonneg _))).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm (hN.integrable T),
    ← eLpNorm_one_eq_lintegral_eNorm (hN.integrable T).aestronglyMeasurable]
  exact (eLpNorm_congr_ae hterm).le.trans (eLpNorm_condExp_le_eLpNorm _ le_rfl)

/-- **Doob's weak maximal inequality for the norm on a countable set of times.**
The terminal L¹ norm controls the measure of paths reaching `ε` at any sampled time up to `T`. -/
theorem mul_measure_exists_mem_le_norm_le_eLpNorm [LinearOrder ι] [IsFiniteMeasure μ]
    {ℱ : Filtration ι mΩ} {M : ι → Ω → E} (hM : Martingale M ℱ μ) {S : Set ι} {T : ι}
    (hS : S.Countable) (hST : ∀ t ∈ S, t ≤ T) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t ∈ S, (ε : ℝ) ≤ ‖M t ω‖} ≤ eLpNorm (M T) 1 μ := by
  simpa only [condExp_zero, Pi.zero_apply, sub_zero] using
    hM.mul_measure_exists_mem_le_norm_sub_condExp_le_eLpNorm_sub hS hST (integrable_zero _ _ _) ε

/-- **Almost sure finiteness of the supremum of a martingale's extended norm on a countable set.**
Requires no `MemLp` assumption beyond martingale integrability. -/
theorem ae_biSup_eNorm_lt_top [LinearOrder ι] [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ}
    {M : ι → Ω → E} (hM : Martingale M ℱ μ) {S : Set ι} (hS : S.Countable) {T : ι}
    (hST : ∀ t ∈ S, t ≤ T) :
    ∀ᵐ ω ∂μ, (⨆ t ∈ S, ‖M t ω‖ₑ) < ∞ := by
  simp_rw [← ofReal_norm]
  exact hM.submartingale_norm.ae_biSup_ofReal_lt_top hS hST

/-- **Jensen's inequality on the first-crossing events** of the norm of a martingale indexed by
`ℕ`: `∑_{j ≤ n} E[‖M_j‖ 1_{C_j}] ≤ E[‖M_n‖]`, where `C_j` is the event that `‖M‖` first reaches `ε`
at time `j`. The measure need not be finite. -/
theorem sum_setIntegral_firstCrossingSet_norm_le {ℱ : Filtration ℕ mΩ}
    [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (ε : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ∫ ω in firstCrossingSet (fun j ω ↦ ‖M j ω‖) ε j, ‖M j ω‖ ∂μ ≤
      ∫ ω, ‖M n ω‖ ∂μ :=
  hM.submartingale_norm.sum_setIntegral_le_integral (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hM.stronglyAdapted.norm.adapted.measurableSet_firstCrossingSet ε)
    (pairwise_disjoint_firstCrossingSet _ ε)

/-- **Doob's weak maximal inequality for the norm of a martingale indexed by `ℕ`** on a filtration
with σ-finite levels: `ε μ(∃ j ≤ n, ε ≤ ‖M_j‖) ≤ E[‖M_n‖]`. The measure need not be finite. -/
theorem mul_measure_exists_le_norm_le_le {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (ε : ℝ≥0) (n : ℕ) :
    ε * μ {ω | ∃ j ≤ n, (ε : ℝ) ≤ ‖M j ω‖} ≤ ENNReal.ofReal (∫ ω, ‖M n ω‖ ∂μ) :=
  hM.submartingale_norm.mul_measure_exists_le_le_le ε n (ae_of_all _ fun _ ↦ norm_nonneg _)

/-- **Jensen's inequality on disjoint adapted events** for the norm of a martingale: if the
events `C k` are pairwise disjoint and each `C k` is known at a time `τ k ≤ n`, then
`∑ₖ E[‖M_{τ k}‖ 1_{C k}] ≤ E[‖M_n‖]`. The measure need not be finite. -/
theorem tsum_setLIntegral_eNorm_le {κ : Type*} [Preorder ι] [Countable κ]
    {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {M : ι → Ω → E} (hM : Martingale M ℱ μ)
    {n : ι} (τ : κ → ι) (hτ : ∀ k, τ k ≤ n) {C : κ → Set Ω}
    (hC : ∀ k, MeasurableSet[ℱ (τ k)] (C k)) (hdisj : Pairwise (Function.onFun Disjoint C)) :
    ∑' k, ∫⁻ ω in C k, ‖M (τ k) ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖M n ω‖ₑ ∂μ := by
  simpa only [ofReal_norm] using hM.submartingale_norm.tsum_setLIntegral_ofReal_le τ hτ hC hdisj

/-- **Doob's weak maximal inequality for the running maximum** of the norm of a martingale indexed
by `ℤ`, on a filtration with σ-finite levels: `ε μ(ε ≤ sup_{j ≤ n} ‖M_j‖) ≤ E[‖M_n‖]`. The supremum
over the unbounded past need not be attained. The measure need not be finite. -/
theorem mul_measure_le_runningMax_le {ℱ : Filtration ℤ mΩ} [SigmaFiniteFiltration μ ℱ]
    {M : ℤ → Ω → E} (hM : Martingale M ℱ μ) (ε : ℝ≥0) (n : ℤ) :
    ε * μ {ω | (ε : ℝ≥0∞) ≤ TauCeti.runningMax M n ω} ≤ ENNReal.ofReal (∫ ω, ‖M n ω‖ ∂μ) := by
  -- Compare with the levels `t ε < ε` at which the supremum is exceeded at some time.
  refine ENNReal.le_of_forall_lt_one_mul_le fun t ht ↦ ?_
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  lift t to ℝ≥0 using ht.ne_top
  have hc : t * ε < ε := mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hε) (by exact_mod_cast ht)
  rw [← mul_assoc, ← ENNReal.coe_mul]
  refine (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _).trans
    ((TauCeti.mul_measure_lt_iSup_le_setLIntegral (u := fun j ω ↦ ‖M j ω‖ₑ)
      (fun j _ ↦ (hM.stronglyAdapted j).eNorm)
      (fun j hj s hs ↦ hM.martingaleOnCover.setLIntegral_eNorm_le hj hs) _).trans
    ((setLIntegral_le_lintegral _ _).trans_eq
      (ofReal_integral_norm_eq_lintegral_eNorm (hM.integrable n)).symm))
  rw [mem_ofPred_eq, iSup_subtype', ← TauCeti.runningMax_def]
  exact (ENNReal.coe_lt_coe.2 hc).trans_le hω

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ} {M : ι → Ω → E}

omit [CompleteSpace E] [IsFiniteMeasure μ] in
/-- **Almost everywhere measurability of the running extended norm of a right-continuous
martingale.** -/
theorem aemeasurable_iSup_eNorm (hM : Martingale M ℱ μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t ≤ T, ‖M t ω‖ₑ) μ :=
  aemeasurable_iSup_le_eNorm
    (fun t _ ↦ ((hM.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable.eNorm) hcont

omit [CompleteSpace E] [IsFiniteMeasure μ] in
/-- When the times form a second-countable linear order with its order topology, the supremum over
all times of the norm of a right-continuous martingale is almost everywhere measurable. -/
theorem aemeasurable_iSup_eNorm_of_isRightContinuous (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) :
    AEMeasurable (fun ω ↦ ⨆ t, ‖M t ω‖ₑ) μ :=
  TauCeti.aemeasurable_iSup_of_forall_biSup_le fun _ ↦
    hM.aemeasurable_iSup_eNorm (hcont.mono fun _ h t _ ↦ h t)

/-- **Doob's weak maximal inequality for the norm of a martingale.** A terminal L¹
bound controls the outer probability of a uniform path error. -/
theorem mul_measure_exists_le_norm_lt_le (hM : Martingale M ℱ μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Ioi t) t)
    (ε : ℝ≥0) :
    ε * μ {ω | ∃ t ≤ T, (ε : ℝ) < ‖M t ω‖} ≤
      ENNReal.ofReal (∫ ω, ‖M T ω‖ ∂μ) := by
  exact hM.submartingale_norm.mul_measure_exists_le_lt_le (fun _ _ ↦ norm_nonneg _)
    (hcont.mono fun ω hω t ht ↦ (hω t ht).norm) ε

/-- **Doob's weak maximal inequality over all times.** For a martingale with almost surely
right-continuous paths, `ε P(∃ t, ε < ‖M_t‖) ≤ sup_t E‖M_t‖`. The event need not be measurable; the
bound holds for its outer measure. -/
theorem mul_measure_exists_norm_lt_le_iSup (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (ε : ℝ≥0) :
    ε * μ {ω | ∃ t, (ε : ℝ) < ‖M t ω‖} ≤ ⨆ t, eLpNorm (M t) 1 μ := by
  refine (hM.submartingale_norm.mul_measure_exists_lt_le_iSup (fun _ _ ↦ norm_nonneg _)
    (hcont.mono fun ω hω t ↦ (hω t).norm) ε).trans_eq (iSup_congr fun t ↦ ?_)
  rw [ofReal_integral_norm_eq_lintegral_eNorm (hM.integrable t),
    eLpNorm_one_eq_lintegral_eNorm (hM.integrable t).aestronglyMeasurable]

/-- A terminal L¹ bound of `ε * δ` bounds by `δ` the outer probability that a martingale's
norm exceeds the threshold `ε` before `T`. Apply this to a difference of martingales
to control their uniform path error. -/
theorem measure_exists_le_norm_lt_le (hM : Martingale M ℱ μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Ioi t) t)
    {ε δ : ℝ≥0} (hterminal : ∫ ω, ‖M T ω‖ ∂μ ≤ (ε : ℝ) * δ) :
    μ {ω | ∃ t ≤ T, (ε : ℝ) < ‖M t ω‖} ≤ (δ : ℝ≥0∞) := by
  rcases eq_or_ne ε 0 with rfl | hε0
  · -- for `ε = 0` the terminal bound forces `M T = 0` a.e., hence `M t = 0` a.e. for `t ≤ T`
    have hMT : M T =ᵐ[μ] 0 := by
      have h0 : ∫ ω, ‖M T ω‖ ∂μ = 0 :=
        le_antisymm (by simpa using hterminal) (integral_nonneg fun _ ↦ norm_nonneg _)
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
        (hM.integrable T).norm).mp h0] with ω h
      simpa using h
    have hzero (t : ι) (ht : t ≤ T) : M t =ᵐ[μ] 0 :=
      (hM.condExp_ae_eq ht).symm.trans ((condExp_congr_ae hMT).trans (by rw [condExp_zero]))
    obtain ⟨S, hSc, hST, hS⟩ :=
      TopologicalSpace.exists_countable_subset_Iic_exists_mem_lt (α := ℝ) T
    have heq : {ω | ∃ t ≤ T, ((0 : ℝ≥0) : ℝ) < ‖M t ω‖} =ᵐ[μ]
        {ω | ∃ t ∈ S, ((0 : ℝ≥0) : ℝ) < ‖M t ω‖} := by
      filter_upwards [hcont] with ω hω
      exact ⟨fun ⟨t, ht, h⟩ ↦ by
        obtain ⟨s, hs, hεs⟩ := hS (fun t ht ↦ (hω t ht).norm) ht h
        exact ⟨s, hs, hεs⟩,
        fun ⟨t, ht, h⟩ ↦ ⟨t, hST ht, h⟩⟩
    rw [measure_congr heq]
    have hnull : μ {ω | ∃ t ∈ S, ((0 : ℝ≥0) : ℝ) < ‖M t ω‖} = 0 := by
      have hU : {ω | ∃ t ∈ S, ((0 : ℝ≥0) : ℝ) < ‖M t ω‖} =
          ⋃ t ∈ S, {ω | M t ω ≠ 0} := by
        ext ω
        simp
      rw [hU, measure_biUnion_null_iff hSc]
      exact fun t ht ↦ ae_iff.mp (hzero t (hST ht))
    rw [hnull]
    exact zero_le
  have hε : 0 < ε := pos_iff_ne_zero.2 hε0
  have hmax := hM.mul_measure_exists_le_norm_lt_le hcont ε
  have hbound : ENNReal.ofReal (∫ ω, ‖M T ω‖ ∂μ) ≤
      (ε : ℝ≥0∞) * (δ : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal hterminal
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hε.ne') (by finiteness)).1
    (hmax.trans hbound)

/-- Terminal L¹ convergence of right-continuous martingales implies uniform convergence
in outer probability on that horizon. The exceptional sets need not be measurable.
Right continuity is required only almost surely and before the terminal date. -/
theorem tendsto_measure_exists_le_norm_sub_lt {α : Type*} {Y : ι → Ω → E}
    (hY : Martingale Y ℱ μ) {M : α → ι → Ω → E} (hM : ∀ n, Martingale (M n) ℱ μ)
    {T : ι} {l : Filter α}
    (hYcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ Y u ω) (Ioi t) t)
    (hMcont : ∀ n, ∀ᵐ ω ∂μ, ∀ t < T,
      ContinuousWithinAt (fun u ↦ M n u ω) (Ioi t) t)
    (hlim : Tendsto (fun n ↦ eLpNorm (M n T - Y T) 1 μ) l (𝓝 0))
    {ε : ℝ≥0} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ∃ t ≤ T, (ε : ℝ) < ‖M n t ω - Y t ω‖}) l (𝓝 0) := by
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hbound (n : α) : μ {ω | ∃ t ≤ T, (ε : ℝ) < ‖M n t ω - Y t ω‖} ≤
      eLpNorm (M n T - Y T) 1 μ / ε := by
    apply (ENNReal.le_div_iff_mul_le (.inl hε0) (.inl ENNReal.coe_ne_top)).2
    have h := ((hM n).sub hY).mul_measure_exists_le_norm_lt_le (T := T) (by
      filter_upwards [hMcont n, hYcont] with ω h₁ h₂ t ht
      exact (h₁ t ht).sub (h₂ t ht)) ε
    rw [ofReal_integral_norm_eq_lintegral_eNorm (((hM n).sub hY).integrable T)] at h
    simpa only [mul_comm, Pi.sub_apply, eLpNorm_one_eq_lintegral_eNorm
      (((hM n).integrable T).sub (hY.integrable T)).aestronglyMeasurable] using h
  have hdiv := ENNReal.Tendsto.div_const hlim (.inr hε0)
  simp only [ENNReal.zero_div] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ ↦ zero_le) hbound

end MeasureTheory.Martingale
