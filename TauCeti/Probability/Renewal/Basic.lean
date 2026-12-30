/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Arrival times and counts of an ordinary renewal process

Let `T 0, T 1, …` be nonnegative increments, with `T i` the waiting time between the `i`-th and
the `(i + 1)`-st renewal. This file defines the arrival times and the counting process

```text
arrival T n = T 0 + ⋯ + T (n - 1),     renewalCount T t = #{n ≥ 1 | arrival T n ≤ t},
```

so that `arrival T 0 = 0` is the artificial arrival at time zero, which is not counted, while
genuine arrivals at time zero (zero increments) are counted with multiplicity. Time and increments
live in `ℝ≥0`. The count is extended-valued, `renewalCount T t ω : ℝ≥0∞`, so that it is defined and
measurable before one knows that it is finite.

The deterministic part of the file relates the two objects: `n ≤ renewalCount T t ω` exactly when
`arrival T n ω ≤ t`; the count equals `n` exactly when `arrival T n ω ≤ t < arrival T (n + 1) ω`;
it is infinite exactly when every arrival is at most `t`; it is nondecreasing and right-continuous
in `t`; and it is finite for every `t` exactly when the arrival times tend to infinity.

The probabilistic part shows that the process does not explode: if the increments are independent
and identically distributed and not almost surely zero, then almost surely the arrival times tend
to infinity, and hence almost surely `renewalCount T t` is finite simultaneously for all `t`. The
proof applies the second Borel–Cantelli lemma to the events `{a ≤ T n}` for a threshold `a > 0` of
positive probability. For i.i.d. increments with common law `F`, the `n`-th arrival time has law
the convolution power `F^{∗n}`. Finally, the law of each count depends only on `F`: it is the law
of the count of the coordinate process under the product measure `Measure.infinitePi (fun _ ↦ F)`,
on which Mathlib's `iIndepFun_infinitePi` constructs the increments.

## Main definitions

* `TauCeti.Probability.arrival` — the `n`-th arrival time `∑ i ∈ Finset.range n, T i`.
* `TauCeti.Probability.renewalCount` — the extended number of arrivals with index `n ≥ 1` in
  `[0, t]`.

## Main results

* `TauCeti.Probability.natCast_le_renewalCount_iff` — `n ≤ N t ↔ arrival n ≤ t`.
* `TauCeti.Probability.renewalCount_eq_natCast_iff` — `N t = n ↔ arrival n ≤ t < arrival (n + 1)`.
* `TauCeti.Probability.continuousWithinAt_renewalCount_Ici` — right continuity of the count.
* `TauCeti.Probability.tendsto_arrival_atTop_iff` — nonexplosion is finiteness of every count.
* `TauCeti.Probability.ae_tendsto_arrival_atTop`, `TauCeti.Probability.ae_renewalCount_lt_top` —
  i.i.d. increments that are not almost surely zero do not explode.
* `TauCeti.Probability.indepFun_arrival` — for independent increments, the `n`-th arrival time is
  independent of the increment `T n` which follows it.
* `TauCeti.Probability.hasLaw_arrival` — for i.i.d. increments with law `F`, the `n`-th arrival
  time has law the convolution power `F^{∗n}`, and `TauCeti.Probability.hasLaw_arrival_shift`, the
  same for the process restarted at the `m`-th arrival.
* `TauCeti.Probability.map_renewalCount_eq_infinitePi_map` — the law of a count is computed on the
  canonical product space.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd
  edition, Wiley, 1971, Chapter XI, §1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} (T : ℕ → Ω → ℝ≥0)

/-! ### Arrival times -/

/-- The `n`-th arrival time `T 0 + ⋯ + T (n - 1)` of the renewal process with increments `T`.
The artificial arrival at time zero is `arrival T 0 = 0`. -/
def arrival (n : ℕ) (ω : Ω) : ℝ≥0 :=
  ∑ i ∈ Finset.range n, T i ω

lemma arrival_def (n : ℕ) (ω : Ω) : arrival T n ω = ∑ i ∈ Finset.range n, T i ω := (rfl)

@[simp]
lemma arrival_zero (ω : Ω) : arrival T 0 ω = 0 := by
  simp [arrival_def]

lemma arrival_succ (n : ℕ) (ω : Ω) : arrival T (n + 1) ω = arrival T n ω + T n ω := by
  simp [arrival_def, Finset.sum_range_succ]

/-- The `(m + k)`-th arrival time is the `m`-th one plus the `k`-th arrival time of the renewal
process restarted at the `m`-th arrival, whose increments are `T m, T (m + 1), …`. -/
lemma arrival_add (m k : ℕ) (ω : Ω) :
    arrival T (m + k) ω = arrival T m ω + arrival (fun i ↦ T (m + i)) k ω := by
  simp [arrival_def, Finset.sum_range_add]

/-- The arrival times are nondecreasing. -/
lemma monotone_arrival (ω : Ω) : Monotone fun n ↦ arrival T n ω :=
  monotone_nat_of_le_succ fun n ↦ by simp [arrival_succ]

/-- Ordering the increments `T 0, …, T (n - 1)` orders the `n`-th arrival time on the same
path. -/
lemma arrival_mono {U : ℕ → Ω → ℝ≥0} {ω : Ω} {n : ℕ}
    (hTU : ∀ i < n, T i ω ≤ U i ω) : arrival T n ω ≤ arrival U n ω :=
  Finset.sum_le_sum fun i hi ↦ hTU i (Finset.mem_range.1 hi)

/-- Positive increments after the first give strictly increasing positive-index arrivals.
The first increment may vanish. -/
lemma strictMono_arrival_succ {ω : Ω} (hT : ∀ n, 0 < T (n + 1) ω) :
    StrictMono fun n ↦ arrival T (n + 1) ω :=
  strictMono_nat_of_lt_succ fun n ↦ by simpa [arrival_succ] using hT n

/-- The `n`-th arrival time is measurable as soon as the increments `T 0, …, T (n - 1)` are. -/
lemma measurable_arrival_of_lt {_ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0} {n : ℕ}
    (hT : ∀ i < n, Measurable (T i)) : Measurable (arrival T n) := by
  simp only [funext (arrival_def T n)]
  exact Finset.measurable_fun_sum _ fun i hi ↦ hT i (Finset.mem_range.1 hi)

@[fun_prop]
lemma measurable_arrival [MeasurableSpace Ω] {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n))
    (n : ℕ) : Measurable (arrival T n) :=
  measurable_arrival_of_lt fun i _ ↦ hT i

/-- If every increment is almost-everywhere measurable, so is every arrival time. -/
@[fun_prop]
theorem aemeasurable_arrival [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, AEMeasurable (T n) P) (n : ℕ) : AEMeasurable (arrival T n) P := by
  simp only [funext (arrival_def T n)]
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦ hT i

/-- If two increment sequences agree almost everywhere at each index, then almost everywhere all
of their arrival times agree. -/
theorem arrival_congr_ae [MeasurableSpace Ω] {P : Measure Ω} {T T' : ℕ → Ω → ℝ≥0}
    (h : ∀ n, T n =ᵐ[P] T' n) :
    ∀ᵐ ω ∂P, ∀ n, arrival T n ω = arrival T' n ω := by
  filter_upwards [ae_all_iff.2 h] with ω hω n
  rw [arrival_def, arrival_def]
  exact Finset.sum_congr rfl fun i _ ↦ hω i

/-! ### The counting process -/

/-- The number `#{n ≥ 1 | arrival T n ω ≤ t}` of arrivals in `[0, t]`, counted with multiplicity,
as an extended nonnegative number. The artificial arrival `arrival T 0 = 0` is not counted. -/
def renewalCount (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, if arrival T (n + 1) ω ≤ t then 1 else 0

lemma renewalCount_def (t : ℝ≥0) (ω : Ω) :
    renewalCount T t ω = ∑' n : ℕ, if arrival T (n + 1) ω ≤ t then 1 else 0 := (rfl)

/-- The count is jointly measurable in the time and the sample point. -/
@[fun_prop]
lemma measurable_uncurry_renewalCount [MeasurableSpace Ω] {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) : Measurable (Function.uncurry (renewalCount T)) := by
  have h : Function.uncurry (renewalCount T) =
      fun p : ℝ≥0 × Ω ↦ ∑' n : ℕ, if arrival T (n + 1) p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0 :=
    funext fun p ↦ renewalCount_def T p.1 p.2
  rw [h]
  refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le ((measurable_arrival hT _).comp measurable_snd) measurable_fst

@[fun_prop]
lemma measurable_renewalCount [MeasurableSpace Ω] {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (t : ℝ≥0) : Measurable (renewalCount T t) :=
  (measurable_uncurry_renewalCount hT).comp measurable_prodMk_left

variable {T}

/-- If `t < arrival T (n + 1) ω`, only the first `n` terms of the series defining the count can
be nonzero. -/
private lemma renewalCount_eq_sum_range {t : ℝ≥0} {ω : Ω} {n : ℕ}
    (h : t < arrival T (n + 1) ω) :
    renewalCount T t ω = ∑ k ∈ Finset.range n, if arrival T (k + 1) ω ≤ t then 1 else 0 := by
  rw [renewalCount_def]
  refine tsum_eq_sum fun k hk ↦ ite_eq_right (not_le.2 (h.trans_le (monotone_arrival T ω ?_)))
  simpa using hk

/-- At least `n` arrivals occur in `[0, t]` exactly when the `n`-th arrival time is at most `t`.
For `n = 0` both sides hold trivially. -/
@[simp]
lemma natCast_le_renewalCount_iff {t : ℝ≥0} {ω : Ω} {n : ℕ} :
    (n : ℝ≥0∞) ≤ renewalCount T t ω ↔ arrival T n ω ≤ t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases n with _ | n
    · simp
    by_contra! ht
    have : renewalCount T t ω ≤ n := by
      rw [renewalCount_eq_sum_range ht]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ ?_).trans (by simp)
      split_ifs <;> simp
    exact absurd (h.trans this) (by rw [Nat.cast_le]; omega)
  · calc (n : ℝ≥0∞) = ∑ _ ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
      _ = ∑ k ∈ Finset.range n, if arrival T (k + 1) ω ≤ t then 1 else 0 :=
        Finset.sum_congr rfl fun k hk ↦
          (ite_eq_left <| (monotone_arrival T ω (Finset.mem_range.1 hk)).trans h).symm
      _ ≤ renewalCount T t ω := sum_le_tsum _

/-- The count at time `t` equals `n` exactly when `arrival T n ω ≤ t < arrival T (n + 1) ω`. -/
lemma renewalCount_eq_natCast_iff {t : ℝ≥0} {ω : Ω} {n : ℕ} :
    renewalCount T t ω = n ↔ arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω := by
  refine ⟨fun h ↦ ⟨natCast_le_renewalCount_iff.1 h.ge, not_le.1 fun h' ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have := natCast_le_renewalCount_iff.2 h'
    rw [h, Nat.cast_le] at this
    omega
  · rw [renewalCount_eq_sum_range h₂]
    calc ∑ k ∈ Finset.range n, (if arrival T (k + 1) ω ≤ t then 1 else 0 : ℝ≥0∞)
        = ∑ _ ∈ Finset.range n, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun k hk ↦
            ite_eq_left <| (monotone_arrival T ω (Finset.mem_range.1 hk)).trans h₁
      _ = n := by simp

/-- The count at time `t` is infinite exactly when every arrival time is at most `t`. -/
@[simp]
lemma renewalCount_eq_top_iff {t : ℝ≥0} {ω : Ω} :
    renewalCount T t ω = ⊤ ↔ ∀ n, arrival T n ω ≤ t := by
  refine ⟨fun h n ↦ natCast_le_renewalCount_iff.1 (h ▸ le_top), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
  exact (natCast_le_renewalCount_iff.2 (h n)).not_gt hn

/-- The count at time `t` is finite exactly when some arrival time exceeds `t`. -/
@[simp]
lemma renewalCount_lt_top_iff {t : ℝ≥0} {ω : Ω} :
    renewalCount T t ω < ⊤ ↔ ∃ n, t < arrival T n ω := by
  simp [lt_top_iff_ne_top, renewalCount_eq_top_iff]

/-- A finite count is a natural number. -/
lemma exists_renewalCount_eq_natCast {t : ℝ≥0} {ω : Ω} (h : renewalCount T t ω ≠ ⊤) :
    ∃ n : ℕ, renewalCount T t ω = n := by
  classical
  have hex := renewalCount_lt_top_iff.1 (lt_top_iff_ne_top.2 h)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_add_one.2 <| Nat.pos_of_ne_zero fun h0 ↦ by
      simpa [h0] using Nat.find_spec hex
  refine ⟨m, renewalCount_eq_natCast_iff.2 ⟨not_lt.1 (Nat.find_min hex (by omega)), ?_⟩⟩
  simpa [hm] using Nat.find_spec hex

/-- The count is nondecreasing in time. -/
lemma monotone_renewalCount (ω : Ω) : Monotone fun t ↦ renewalCount T t ω := by
  intro s t hst
  simp only [renewalCount_def]
  refine tsum_le_tsum fun n ↦ ?_
  by_cases h : arrival T (n + 1) ω ≤ s
  · simp [h, h.trans hst]
  · simp [h]

/-- The count is locally constant to the right of every time. -/
lemma eventually_renewalCount_eq_nhdsGE (t : ℝ≥0) (ω : Ω) :
    ∀ᶠ s in 𝓝[≥] t, renewalCount T s ω = renewalCount T t ω := by
  by_cases htop : renewalCount T t ω = ⊤
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [htop, ← top_le_iff, ← htop]
    exact monotone_renewalCount ω hs
  · obtain ⟨n, hn⟩ := exists_renewalCount_eq_natCast htop
    obtain ⟨h₁, h₂⟩ := renewalCount_eq_natCast_iff.1 hn
    filter_upwards [Ico_mem_nhdsGE h₂] with s hs
    rw [hn, renewalCount_eq_natCast_iff]
    exact ⟨h₁.trans hs.1, hs.2⟩

/-- The count is right-continuous in time. -/
lemma continuousWithinAt_renewalCount_Ici (t : ℝ≥0) (ω : Ω) :
    ContinuousWithinAt (fun s ↦ renewalCount T s ω) (Ici t) t :=
  tendsto_const_nhds.congr' <|
    (eventually_renewalCount_eq_nhdsGE t ω).mono fun _ hs ↦ hs.symm

/-- The process does not explode at `ω`, i.e. its arrival times tend to infinity, exactly when
every count is finite. -/
lemma tendsto_arrival_atTop_iff {ω : Ω} :
    Tendsto (fun n ↦ arrival T n ω) atTop atTop ↔ ∀ t, renewalCount T t ω < ⊤ := by
  simp only [tendsto_atTop_atTop_iff_of_monotone (monotone_arrival T ω), renewalCount_lt_top_iff]
  exact ⟨fun h t ↦ (h (t + 1)).imp fun n hn ↦ (lt_add_one t).trans_le hn,
    fun h t ↦ (h t).imp fun n hn ↦ hn.le⟩

/-- If infinitely many increments are at least `a > 0`, the arrival times tend to infinity. -/
lemma tendsto_arrival_atTop_of_frequently_le {ω : Ω} {a : ℝ≥0} (ha : 0 < a)
    (h : ∃ᶠ n in atTop, a ≤ T n ω) : Tendsto (fun n ↦ arrival T n ω) atTop atTop := by
  simp only [arrival_def]
  refine NNReal.not_summable_iff_tendsto_nat_atTop.1 fun hs ↦ ?_
  have hsmall := (NNReal.tendsto_atTop_zero_of_summable hs).eventually (gt_mem_nhds ha)
  obtain ⟨n, hlt, hle⟩ := (hsmall.and_frequently h).exists
  exact hle.not_gt hlt

/-- A path is nonexplosive exactly when the path of its shifted increments `T 1, T 2, …` is. -/
lemma tendsto_arrival_succ_atTop_iff {ω : Ω} :
    Tendsto (fun n ↦ arrival (fun k ↦ T (k + 1)) n ω) atTop atTop ↔
      Tendsto (fun n ↦ arrival T n ω) atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat (f := fun n ↦ arrival T n ω) 1]
  simp only [Nat.add_comm _ 1, arrival_add T 1, arrival_succ, arrival_zero, zero_add]
  refine ⟨tendsto_atTop_mono fun _ ↦ le_add_self, fun h ↦ tendsto_atTop_atTop.2 fun b ↦ ?_⟩
  exact (tendsto_atTop_atTop.1 h (T 0 ω + b)).imp fun i hi n hn ↦ le_of_add_le_add_left (hi n hn)

/-- If the arrival times tend to infinity, infinitely many increments are positive. The converse
fails: the increments `2⁻ⁿ` are all positive while their arrival times stay below `2`. -/
lemma frequently_pos_of_tendsto_arrival_atTop {ω : Ω}
    (h : Tendsto (fun n ↦ arrival T n ω) atTop atTop) : ∃ᶠ n in atTop, 0 < T n ω := by
  refine frequently_atTop.2 fun N ↦ ?_
  by_contra! hN
  obtain ⟨n, hlt, hNn⟩ :=
    ((h.eventually_gt_atTop (arrival T N ω)).and (eventually_ge_atTop N)).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNn
  have hk : arrival (fun i ↦ T (N + i)) k ω = 0 := by
    rw [arrival_def]
    exact Finset.sum_eq_zero fun i _ ↦ nonpos_iff_eq_zero.1 (hN _ (Nat.le_add_right N i))
  simp [arrival_add, hk] at hlt

/-! ### Nonexplosion for i.i.d. increments -/

section Probability

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **Nonexplosion of a renewal process.** If the increments are independent, identically
distributed and not almost surely zero, then almost surely the arrival times tend to infinity. -/
theorem ae_tendsto_arrival_atTop (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop := by
  have := hindep.isProbabilityMeasure
  obtain ⟨T', hT', hT'_ae, hindep', hid', hT'_id⟩ :=
    hindep.exists_measurable_ae_eq_of_identDistrib hid
  have hzero' : P {ω | T' 0 ω = 0} < 1 :=
    ((hT'_id 0).measure_mem_eq (measurableSet_singleton 0)).trans_lt hzero
  obtain ⟨a, ha, hpos⟩ :=
    P.exists_pos_measure_le_of_measure_zero_lt_one (T' 0) hzero'
  -- The events `{a ≤ T' n}` are independent with a common positive probability, so by the second
  -- Borel–Cantelli lemma almost surely infinitely many of them occur.
  have hsm : ∀ n, MeasurableSet (T' n ⁻¹' Ici a) := fun n ↦ hT' n measurableSet_Ici
  have hindep_s : iIndepSet (fun n ↦ T' n ⁻¹' Ici a) P :=
    (iIndepSet_iff_meas_biInter hsm).2 fun S ↦
      hindep'.meas_biInter fun i _ ↦ ⟨Ici a, measurableSet_Ici, rfl⟩
  have hsum : ∑' n, P (T' n ⁻¹' Ici a) = ∞ := by
    rw [tsum_congr fun n ↦ (hid' n).measure_mem_eq measurableSet_Ici]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have hlimsup : ∀ᵐ ω ∂P, ω ∈ limsup (fun n ↦ T' n ⁻¹' Ici a) atTop :=
    mem_ae_iff.2 <| (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hsm)).2 <|
      measure_limsup_eq_one hsm hindep_s hsum
  filter_upwards [hlimsup, arrival_congr_ae hT'_ae] with ω hω hEq
  exact (tendsto_arrival_atTop_of_frequently_le ha (mem_limsup_iff_frequently_mem.1 hω)).congr
    fun n ↦ (hEq n).symm

/-- **Finiteness of the renewal counts.** For independent, identically distributed increments
that are not almost surely zero, almost surely every count `renewalCount T t` is finite. The
almost-sure quantifier is outside the quantifier over all times. -/
theorem ae_renewalCount_lt_top (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ t, renewalCount T t ω < ⊤ := by
  filter_upwards [ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
  exact tendsto_arrival_atTop_iff.1 hω

/-- For independent increments, the `n`-th arrival time `arrival T n = T 0 + ⋯ + T (n - 1)` is
independent of the increment `T n` which follows it. -/
theorem indepFun_arrival (hindep : iIndepFun T P) (hT : ∀ n, AEMeasurable (T n) P) (n : ℕ) :
    IndepFun (arrival T n) (T n) P := by
  simpa only [funext (arrival_def T n), Finset.sum_fn] using hindep.indepFun_sum_range_succ₀ hT n

/-- For independent increments with common law `F = P.map (T 0)`, the `n`-th arrival time
`arrival T n` has law the convolution power `F^{∗n}`. -/
theorem hasLaw_arrival (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (n : ℕ) : HasLaw (arrival T n) ((P.map (T 0)).convolutionPower n) P := by
  have := hindep.isProbabilityMeasure
  have hsum : arrival T n = ∑ i ∈ Finset.range n, T i := by
    ext ω
    simp [arrival_def]
  simpa [hsum] using
    hindep.hasLaw_finset_sum_convolutionPower (fun i ↦ ⟨(hid i).aemeasurable_fst, (hid i).map_eq⟩)
      (Finset.range n)

/-- For independent increments with common law `F = P.map (T 0)`, the renewal process restarted at
the `m`-th arrival, with increments `T m, T (m + 1), …`, has the same arrival-time laws: its `k`-th
arrival time `arrival T (m + k) - arrival T m` has law `F^{∗k}`. -/
theorem hasLaw_arrival_shift (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (m k : ℕ) : HasLaw (arrival (fun i ↦ T (m + i)) k) ((P.map (T 0)).convolutionPower k) P := by
  have h := hasLaw_arrival (hindep.precomp (g := (m + ·)) (add_right_injective m))
    (fun i ↦ (hid (m + i)).trans (hid (m + 0)).symm) k
  rwa [(hid (m + 0)).map_eq] at h

/-- **Transfer to the canonical product space.** For independent, identically distributed
increments, the law of `renewalCount T t` is the law of the count of the coordinate process under
the product measure whose factors are the common law of the increments. -/
theorem map_renewalCount_eq_infinitePi_map (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (t : ℝ≥0) :
    P.map (renewalCount T t) =
      (Measure.infinitePi fun _ : ℕ ↦ P.map (T 0)).map
        (renewalCount (fun n (w : ℕ → ℝ≥0) ↦ w n) t) := by
  have hcomp : renewalCount T t =
      renewalCount (fun n (w : ℕ → ℝ≥0) ↦ w n) t ∘ fun ω i ↦ T i ω := by
    ext ω
    simp only [Function.comp_apply, renewalCount_def, arrival_def]
  have hae : ∀ n, AEMeasurable (T n) P := fun n ↦ (hid n).aemeasurable_fst
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
    (measurable_renewalCount (fun n ↦ measurable_pi_apply n) t).aemeasurable
    (aemeasurable_pi_iff.2 hae), hindep.map_fun_eq_infinitePi_map₀' hae]
  simp_rw [fun n ↦ (hid n).map_eq]

end Probability

end TauCeti.Probability
