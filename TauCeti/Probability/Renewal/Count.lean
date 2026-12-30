/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Basic
public import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Natural-valued renewal counts

`renewalCountNat T t` is the number of positive-index arrivals by time `t` on paths whose
arrival times tend to infinity. On every other path it is zero at all times. Using one
exceptional event for the whole path preserves monotonicity and right continuity everywhere.
Zero increments are allowed, so genuine arrivals at zero are retained.

On a nonexplosive path the natural count agrees with the extended count `renewalCount` and
satisfies the inverse relations with `arrival`. In particular it can be used as an arrival
index when defining the excess waiting time. From the first arrival `T 0` on, it is one more than
the count of the shifted increments `T 1, T 2, …` at the time elapsed since `T 0`. Increments
that agree almost everywhere have natural counts that agree almost everywhere, simultaneously at
all times, so the natural count is almost everywhere measurable when the increments are, and so is
the last renewal at or before a fixed time, which is the arrival indexed by the count. For
nondegenerate i.i.d. increments the two counts agree almost surely, simultaneously at all times.
Whenever nonexplosion holds almost surely, any other natural-valued version agreeing on the
nonexplosion event has the same process law. The process law also transfers to the canonical
product realization of the increments.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  2nd edition, Wiley, 1971, Chapter XI, §1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} (T : ℕ → Ω → ℝ≥0)

open scoped Classical in
/-- The natural-valued renewal count, equal to the extended count on nonexplosive paths
and zero at every time on explosive paths. The artificial arrival at index zero is omitted. -/
def renewalCountNat (t : ℝ≥0) (ω : Ω) : ℕ :=
  if Tendsto (fun n ↦ arrival T n ω) atTop atTop then ⌊(renewalCount T t ω).toReal⌋₊ else 0

open scoped Classical in
lemma renewalCountNat_def (t : ℝ≥0) (ω : Ω) :
    renewalCountNat T t ω =
      if Tendsto (fun n ↦ arrival T n ω) atTop atTop then
        ⌊(renewalCount T t ω).toReal⌋₊ else 0 := (rfl)

/-- The exceptional value is zero for the entire explosive path. -/
@[simp]
lemma renewalCountNat_eq_zero_of_not_tendsto {ω : Ω}
    (hω : ¬ Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) :
    renewalCountNat T t ω = 0 := by
  simp [renewalCountNat_def, hω]

variable {T}

/-- On a nonexplosive path the natural count is exactly the extended count. -/
@[simp]
lemma natCast_renewalCountNat {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) :
    (renewalCountNat T t ω : ℝ≥0∞) = renewalCount T t ω := by
  obtain ⟨n, hn⟩ := exists_renewalCount_eq_natCast
    ((tendsto_arrival_atTop_iff.1 hω t).ne)
  simp [renewalCountNat_def, hω, hn]

variable (T) in
/-- The natural-valued count never exceeds the extended count: they agree on nonexplosive paths,
and the natural-valued count is zero on the others. -/
lemma natCast_renewalCountNat_le (t : ℝ≥0) (ω : Ω) :
    (renewalCountNat T t ω : ℝ≥0∞) ≤ renewalCount T t ω := by
  by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  · exact (natCast_renewalCountNat hω t).le
  · simp [hω]

/-- The natural count reaches `n` exactly when the `n`-th arrival has occurred. -/
lemma le_renewalCountNat_iff {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) {t : ℝ≥0} {n : ℕ} :
    n ≤ renewalCountNat T t ω ↔ arrival T n ω ≤ t := by
  rw [← Nat.cast_le (α := ℝ≥0∞), natCast_renewalCountNat hω]
  exact natCast_le_renewalCount_iff

/-- On a nonexplosive path the number of arrivals tends to infinity with time. -/
lemma tendsto_renewalCountNat_atTop {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) :
    Tendsto (fun t ↦ renewalCountNat T t ω) atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (arrival T n ω)] with t ht
  exact (le_renewalCountNat_iff hω).2 ht

/-- The count equals `n` exactly between the `n`-th and `(n + 1)`-st arrivals,
including the left endpoint and excluding the right endpoint. -/
lemma renewalCountNat_eq_iff {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) {t : ℝ≥0} {n : ℕ} :
    renewalCountNat T t ω = n ↔ arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω := by
  rw [← Nat.cast_inj (R := ℝ≥0∞), natCast_renewalCountNat hω]
  exact renewalCount_eq_natCast_iff

/-- Deterministic positive increments give the usual floor count, including an arrival
exactly at time `t` and excluding the artificial arrival at zero. -/
@[simp]
theorem renewalCountNat_const {a : ℝ≥0} (ha : 0 < a) (t : ℝ≥0) (ω : Ω) :
    renewalCountNat (fun (_ : ℕ) (_ : Ω) ↦ a) t ω = ⌊t / a⌋₊ := by
  have harr (n : ℕ) : arrival (fun (_ : ℕ) (_ : Ω) ↦ a) n ω = (n : ℝ≥0) * a := by
    simp [arrival_def]
  have hlim : Tendsto (fun n ↦ arrival (fun (_ : ℕ) (_ : Ω) ↦ a) n ω) atTop atTop := by
    simpa only [harr] using Tendsto.atTop_mul_const ha
      (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  apply (renewalCountNat_eq_iff hlim).2
  simp only [harr]
  exact ⟨(le_div_iff₀ ha).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ ha).mp (by exact_mod_cast Nat.lt_floor_add_one (t / a))⟩

/-- The arrival indexed by the count has already occurred. -/
lemma arrival_renewalCountNat_le {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) :
    arrival T (renewalCountNat T t ω) ω ≤ t :=
  (renewalCountNat_eq_iff hω |>.1 rfl).1

/-- Larger increments give smaller counts when the process with smaller increments does not
explode. This assumption is needed because the natural count is zero on explosive paths. -/
lemma renewalCountNat_anti_of_tendsto {U : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hTU : ∀ n, T n ω ≤ U n ω)
    (hT : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) :
    renewalCountNat U t ω ≤ renewalCountNat T t ω := by
  have hU := tendsto_atTop_mono (fun _ ↦ arrival_mono T fun i _ ↦ hTU i) hT
  exact (le_renewalCountNat_iff hT).2
    ((arrival_mono T fun i _ ↦ hTU i).trans (arrival_renewalCountNat_le hU t))

/-- The arrival immediately after the count is strictly in the future. -/
lemma lt_arrival_renewalCountNat_succ {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) :
    t < arrival T (renewalCountNat T t ω + 1) ω :=
  (renewalCountNat_eq_iff hω |>.1 rfl).2

/-- Before the first arrival the count is zero, also on explosive paths. -/
lemma renewalCountNat_eq_zero_of_lt {ω : Ω} {t : ℝ≥0} (ht : t < T 0 ω) :
    renewalCountNat T t ω = 0 := by
  by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  · exact (renewalCountNat_eq_iff hω).2 ⟨by simp, by simpa [arrival_succ] using ht⟩
  · simp [hω]

/-- **First-arrival decomposition of the count.** On a nonexplosive path, from the first arrival
`T 0` on, the count is one more than the count of the shifted increments `T 1, T 2, …` at the
time elapsed since `T 0`. -/
lemma renewalCountNat_eq_renewalCountNat_sub_add_one {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) {t : ℝ≥0} (ht : T 0 ω ≤ t) :
    renewalCountNat T t ω = renewalCountNat (fun n ↦ T (n + 1)) (t - T 0 ω) ω + 1 := by
  obtain ⟨h₁, h₂⟩ := (renewalCountNat_eq_iff (tendsto_arrival_succ_atTop_iff.2 hω)).1
    (rfl : renewalCountNat (fun n ↦ T (n + 1)) (t - T 0 ω) ω = _)
  refine (renewalCountNat_eq_iff hω).2 ⟨?_, ?_⟩
  · rw [Nat.add_comm, arrival_add T 1]
    simpa [arrival_succ, Nat.add_comm _ 1] using (le_tsub_iff_left ht).1 h₁
  · rw [Nat.add_comm, arrival_add T 1]
    simpa [arrival_succ, Nat.add_comm _ 1] using (tsub_lt_iff_left ht).1 h₂

variable (T)

/-- The natural count is nondecreasing, including on explosive paths. -/
lemma monotone_renewalCountNat (ω : Ω) : Monotone fun t ↦ renewalCountNat T t ω := by
  by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  · intro s t hst
    rw [le_renewalCountNat_iff hω]
    exact (arrival_renewalCountNat_le hω s).trans hst
  · simp only [renewalCountNat_eq_zero_of_not_tendsto T hω]
    exact monotone_const

variable {T} in
/-- Before the observation time, the natural count is the finite sum over the
completed arrivals at that time. The artificial arrival at index zero is omitted.
On explosive paths both sides are zero by the count's exceptional-path convention. -/
theorem renewalCountNat_eq_sum_range_of_le {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t) :
    renewalCountNat T s ω = ∑ k ∈ Finset.range (renewalCountNat T t ω),
      if arrival T (k + 1) ω ≤ s then 1 else 0 := by
  classical
  by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  · have hsum (n : ℕ) :
        (∑ k ∈ Finset.range n, if k + 1 ≤ renewalCountNat T s ω then 1 else 0) =
          min n (renewalCountNat T s ω) := by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [Finset.sum_range_succ, hn]
        split_ifs with h <;> omega
    simp_rw [← le_renewalCountNat_iff hω]
    rw [hsum, min_eq_right (monotone_renewalCountNat T ω hst)]
  · simp [hω]

/-- The natural count is locally constant to the right, even on the exceptional event. -/
lemma eventually_renewalCountNat_eq_nhdsGE (t : ℝ≥0) (ω : Ω) :
    ∀ᶠ s in 𝓝[≥] t, renewalCountNat T s ω = renewalCountNat T t ω := by
  filter_upwards [eventually_renewalCount_eq_nhdsGE (T := T) t ω] with s hs
  simp [renewalCountNat_def, hs]

/-- Every natural-count path is right-continuous. -/
lemma continuousWithinAt_renewalCountNat_Ici (t : ℝ≥0) (ω : Ω) :
    ContinuousWithinAt (fun s ↦ renewalCountNat T s ω) (Ici t) t :=
  tendsto_const_nhds.congr' <|
    (eventually_renewalCountNat_eq_nhdsGE T t ω).mono fun _ hs ↦ hs.symm

/-- Forming the count commutes with a change of sample space. -/
@[simp]
lemma renewalCountNat_comp {Ω' : Type*} (f : Ω' → Ω) (t : ℝ≥0) (ω : Ω') :
    renewalCountNat (fun n ω ↦ T n (f ω)) t ω = renewalCountNat T t (f ω) := by
  classical
  simp only [renewalCountNat_def, renewalCount_def, arrival_def]

variable {T} [MeasurableSpace Ω]

open scoped Classical in
/-- The natural-valued count is jointly measurable in the time and the sample point. -/
@[fun_prop]
lemma measurable_uncurry_renewalCountNat (hT : ∀ n, Measurable (T n)) :
    Measurable (Function.uncurry (renewalCountNat T)) := by
  have h : Function.uncurry (renewalCountNat T) = fun p : ℝ≥0 × Ω ↦
      if Tendsto (fun n ↦ arrival T n p.2) atTop atTop then
        ⌊(Function.uncurry (renewalCount T) p).toReal⌋₊ else 0 :=
    funext fun p ↦ renewalCountNat_def T p.1 p.2
  rw [h]
  exact Measurable.ite ((measurableSet_tendsto atTop (measurable_arrival hT)).preimage
    measurable_snd) (measurable_uncurry_renewalCount hT).ennreal_toReal.nat_floor
    measurable_const

/-- The natural-valued count is measurable. -/
@[fun_prop]
lemma measurable_renewalCountNat (hT : ∀ n, Measurable (T n)) (t : ℝ≥0) :
    Measurable (renewalCountNat T t) :=
  (measurable_uncurry_renewalCountNat hT).comp measurable_prodMk_left

/-- The last renewal at or before a fixed time, the arrival indexed by the natural-valued count, is
measurable. -/
@[fun_prop]
theorem measurable_arrival_renewalCountNat (hT : ∀ n, Measurable (T n)) (t : ℝ≥0) :
    Measurable fun ω ↦ arrival T (renewalCountNat T t ω) ω :=
  (measurable_pi_iff.2 (measurable_arrival hT)).eval_index (measurable_renewalCountNat hT t)

variable {P : Measure Ω}

/-- If two increment sequences agree almost everywhere at each index, then almost everywhere their
natural-valued counts agree at all times. -/
theorem renewalCountNat_congr_ae {T' : ℕ → Ω → ℝ≥0} (h : ∀ n, T n =ᵐ[P] T' n) :
    ∀ᵐ ω ∂P, ∀ t, renewalCountNat T t ω = renewalCountNat T' t ω := by
  filter_upwards [arrival_congr_ae h] with ω harr t
  classical
  simp only [renewalCountNat_def, renewalCount_def, harr]

/-- If every increment is almost-everywhere measurable, so is the natural-valued renewal count at
every time `t`. -/
@[fun_prop]
theorem aemeasurable_renewalCountNat (hT : ∀ n, AEMeasurable (T n) P) (t : ℝ≥0) :
    AEMeasurable (renewalCountNat T t) P :=
  (measurable_renewalCountNat (fun n ↦ (hT n).measurable_mk) t).aemeasurable.congr <|
    all_ae_of (renewalCountNat_congr_ae fun n ↦ (hT n).ae_eq_mk.symm) t

/-- If every increment is almost-everywhere measurable, so is the last renewal at or before every
time `t`, the arrival indexed by the natural-valued count. -/
@[fun_prop]
theorem aemeasurable_arrival_renewalCountNat (hT : ∀ n, AEMeasurable (T n) P) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ arrival T (renewalCountNat T t ω) ω) P :=
  (aemeasurable_renewalCountNat hT t).eval_selector_of_countable (Y := arrival T)
    fun n _ ↦ aemeasurable_arrival hT n

/-- For nondegenerate i.i.d. increments, the natural and extended counts agree almost surely
on one event for all times. -/
theorem ae_natCast_renewalCountNat (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ t, (renewalCountNat T t ω : ℝ≥0∞) = renewalCount T t ω := by
  filter_upwards [ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
  exact natCast_renewalCountNat hω

/-- Changing the natural-valued count on explosive paths does not change its process law
when nonexplosion holds almost surely. This equality of pushforwards needs no measurability
assumption on the chosen version. -/
theorem map_renewalCountNat_eq_of_nonexplosion
    (hP : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop)
    {N : ℝ≥0 → Ω → ℕ}
    (hN : ∀ ω, Tendsto (fun n ↦ arrival T n ω) atTop atTop →
      ∀ t, (N t ω : ℝ≥0∞) = renewalCount T t ω) :
    P.map (fun ω t ↦ renewalCountNat T t ω) = P.map (fun ω t ↦ N t ω) := by
  apply Measure.map_congr
  filter_upwards [hP] with ω hω
  funext t
  exact_mod_cast (natCast_renewalCountNat hω t).trans (hN ω hω t).symm

/-- The entire natural-count process has the same law in any i.i.d. realization as on the
canonical product space. This includes its exceptional-path convention and all finite-time
joint distributions. -/
theorem map_renewalCountNat_eq_infinitePi_map
    (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P) :
    P.map (fun ω t ↦ renewalCountNat T t ω) =
      (Measure.infinitePi fun _ : ℕ ↦ P.map (T 0)).map
        (fun (w : ℕ → ℝ≥0) t ↦ renewalCountNat (fun n w ↦ w n) t w) := by
  have hcomp : (fun ω t ↦ renewalCountNat T t ω) =
      (fun (w : ℕ → ℝ≥0) t ↦ renewalCountNat (fun n w ↦ w n) t w) ∘
        (fun ω n ↦ T n ω) := by
    funext ω t
    exact renewalCountNat_comp (fun n w ↦ w n) (fun ω n ↦ T n ω) t ω
  have hT : ∀ n, AEMeasurable (T n) P := fun n ↦ (hid n).aemeasurable_fst
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
    (measurable_pi_iff.2 fun t ↦
      measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) t).aemeasurable
    (aemeasurable_pi_iff.2 hT), hindep.map_fun_eq_infinitePi_map₀' hT]
  simp_rw [fun n ↦ (hid n).map_eq]

end TauCeti.Probability
