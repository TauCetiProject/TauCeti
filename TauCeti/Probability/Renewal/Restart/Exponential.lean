/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Restart.Basic
public import TauCeti.Probability.Renewal.Excess.Memoryless
public import TauCeti.Probability.Renewal.UnusedTail
public import Mathlib.Probability.IdentDistribIndep
import TauCeti.Probability.Independence.Basic

/-!
# Restarting exponential renewals

At a deterministic observation time, the residual exponential waiting time and the unused
increment sequence together have the original i.i.d. increment law. Thus restarting an
exponential renewal process preserves the law of the entire increment sequence, not just
each coordinate's marginal distribution. The corresponding future count process
`s ↦ N (t + s) - N t` has the original count-process law, and each increment over a time
interval of length `s` is Poisson with mean `r * s`.

The i.i.d. results apply to arbitrary measurable realizations. They include observation at zero
and intervals of length zero. They assert stationarity of future laws, not independence
from the observed history; that requires a separate history factorization.

Without identical distribution the restarted sequence is no longer stationary, but it still
restarts cleanly on each count slice. If the increments are independent, the `m`-th one is
exponential and the arrivals almost surely tend to infinity, then on the event that `m` arrivals
have occurred by `t` the restarted sequence has the law of the shifted sequence
`T m, T (m + 1), …`, independently of the event
(`TauCeti.Probability.map_renewalRestart_restrict_renewalCountNat_of_expMeasure`). Exponential
increments with bounded rates, independent or not, do not explode
(`TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure_of_le`). For exponential holding times
whose rates depend on the current state, such as those of the two-state chain, the count-slice
restart shows that the restarted holding times are independent of the current count, and hence of
the current state; this is what the Chapman–Kolmogorov equation needs. It does not assert
independence from the rest of the observed history.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter I, §4 and Chapter XI, §1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}

/-- The entire restarted waiting-time sequence has the original i.i.d. exponential law.
In particular the residual first gap is independent of all the unused gaps. -/
theorem identDistrib_renewalRestart_of_expMeasure
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) :
    IdentDistrib (fun ω n ↦ renewalRestart T t n ω) (fun ω n ↦ T n ω) P P := by
  have := hindep.isProbabilityMeasure
  have hid (n : ℕ) : IdentDistrib (T n) (T 0) P P := by
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      ((hlaw n).identDistrib (hlaw 0)).comp measurable_real_toNNReal
  have hzero : P {ω | T 0 ω = 0} < 1 := by
    have hz := ae_iff.1 (ae_pos_of_hasLaw_expMeasure (hlaw 0))
    exact (measure_mono_null (fun ω hω ↦ by simp [hω]) hz).trans_lt zero_lt_one
  have hE : IdentDistrib (renewalExcess T t) (T 0) P P := by
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      ((hasLaw_renewalExcess_expMeasure hT hindep hlaw t).identDistrib (hlaw 0)).comp
        measurable_real_toNNReal
  have htail : HasLaw (fun ω n ↦ T (n + 1) ω)
      (Measure.infinitePi (fun _ : ℕ ↦ P.map (T 0))) P :=
    iIndepFun.hasLaw_infinitePi
      (fun n ↦ (hid (n + 1)).symm.hasLaw (hasLaw_map (hT 0).aemeasurable))
      (hindep.precomp (add_left_injective 1))
      (Measurable.of_eval fun n ↦ hT (n + 1)).aemeasurable
  have hU := (hasLaw_renewalUnusedTail hT hindep hid hzero t).identDistrib htail
  have hEU : IndepFun (renewalExcess T t) (renewalUnusedTail T t) P :=
    ((indepFun_renewalUnusedTail_renewalCountNat_renewalExcess hT hindep hid hzero t).comp
      measurable_id measurable_snd).symm
  let join (p : ℝ≥0 × (ℕ → ℝ≥0)) : ℕ → ℝ≥0
    | 0 => p.1
    | n + 1 => p.2 n
  have hjoin : Measurable join := by
    apply Measurable.of_eval
    intro n
    cases n <;> fun_prop
  convert (hE.prodMk hU hEU (hindep.indepFun_zero_succ hT)).comp hjoin using 1 <;>
    (funext ω n; cases n <;>
      simp [join, renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm])

/-- The whole future count process of an exponential renewal has its original law.
This is a process-law assertion over all nonnegative times, not just a marginal identity. -/
theorem identDistrib_renewalCountNat_sub_of_expMeasure
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) :
    IdentDistrib (fun ω s ↦ renewalCountNat T (t + s) ω - renewalCountNat T t ω)
      (fun ω s ↦ renewalCountNat T s ω) P P := by
  have hrestart := identDistrib_renewalRestart_of_expMeasure hT hindep hlaw t
  have hcounts : HasLaw (fun ω s ↦ renewalCountNat T (t + s) ω - renewalCountNat T t ω)
      ((P.map (fun ω n ↦ T n ω)).map
        (fun w s ↦ renewalCountNat (fun n w ↦ w n) s w)) P :=
    hasLaw_renewalCountNat_sub_of_hasLaw_renewalRestart
      (ae_tendsto_arrival_atTop_of_expMeasure_of_le hlaw fun _ ↦ le_rfl) t
      ⟨hrestart.aemeasurable_fst, hrestart.map_eq⟩
  have hc : Measurable (fun (w : ℕ → ℝ≥0) s ↦
      renewalCountNat (fun n w ↦ w n) s w) :=
    Measurable.of_eval fun s ↦ measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) s
  have hmap : ((P.map (fun ω n ↦ T n ω)).map
      (fun w s ↦ renewalCountNat (fun n w ↦ w n) s w)) =
      P.map (fun ω s ↦ renewalCountNat T s ω) := by
    rw [Measure.map_map hc (Measurable.of_eval hT)]
    congr 1
    funext ω s
    exact (renewalCountNat_comp (fun n (w : ℕ → ℝ≥0) ↦ w n) (fun ω n ↦ T n ω) s ω).symm
  exact ⟨hcounts.aemeasurable,
    (Measurable.of_eval fun s ↦ measurable_renewalCountNat hT s).aemeasurable,
    hcounts.map_eq.trans hmap⟩

/-- Every count increment over an interval of length `s` has Poisson law with mean `r * s`,
independently of the deterministic starting time. -/
theorem hasLaw_renewalCountNat_sub_poissonMeasure
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t s : ℝ≥0) :
    HasLaw (fun ω ↦ renewalCountNat T (t + s) ω - renewalCountNat T t ω)
      (poissonMeasure (r * s)) P := by
  have h := (identDistrib_renewalCountNat_sub_of_expMeasure hT hindep hlaw t).comp
    (measurable_pi_apply s)
  exact h.symm.hasLaw (hasLaw_renewalCountNat_poissonMeasure hindep hlaw s)

/-- The count increment `N t - N s` has Poisson law with mean `r * (t - s)`. For `t ≤ s` both
sides are degenerate: the truncated difference of counts and the mean both vanish. -/
theorem hasLaw_renewalCountNat_sub_renewalCountNat_poissonMeasure
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ renewalCountNat T t ω - renewalCountNat T s ω)
      (poissonMeasure (r * (t - s))) P := by
  rcases le_total s t with hst | hts
  · have h := hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw s (t - s)
    rwa [add_tsub_cancel_of_le hst] at h
  · have := hindep.isProbabilityMeasure
    rw [tsub_eq_zero_of_le hts, mul_zero, poissonMeasure_zero]
    exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun ω ↦
      Nat.sub_eq_zero_of_le (monotone_renewalCountNat T ω hts))

section Slice

/-! ### Restart on a count slice

On the event that `m` arrivals have occurred by `t`, the restarted sequence begins with the
residual waiting time of the exponential increment `T m`, which has the law of `T m` by
memorylessness, followed by the untouched increments `T (m + 1), T (m + 2), …`. So on that event
it has the law of the shifted sequence `T m, T (m + 1), …`, independently of the event; the other
increments need not be exponential or identically distributed. -/

/-- The probability that the `(m + 1)`-st arrival is the first one after `t` and exceeds `t` by an
amount in `C`, as an integral over the law of the `m`-th arrival. -/
private lemma measure_arrival_le_lt_arrival_succ_tsub_mem (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (t : ℝ≥0) (m : ℕ)
    (hlaw : HasLaw (fun ω ↦ (T m ω : ℝ)) (expMeasure r) P) {C : Set ℝ≥0}
    (hC : MeasurableSet C) :
    P {ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω ∧ arrival T (m + 1) ω - t ∈ C} =
      (∫⁻ s in Iic t, P.map (T m) (Ioi (t - s)) ∂P.map (arrival T m)) * P.map (T m) C := by
  have := hindep.isProbabilityMeasure
  have hS : Measurable (arrival T m) := measurable_arrival hT m
  have hi : IndepFun (arrival T m) (T m) P := by
    have h := (hindep.indepFun_prefix hT m).comp (φ := fun p : Fin m → ℝ≥0 ↦ ∑ i, p i)
      (ψ := id) (by fun_prop) measurable_id
    convert h using 1
    · funext ω
      exact (arrival_def T m ω).trans (Fin.sum_univ_eq_sum_range (fun i ↦ T i ω) m).symm
    · rfl
  have hTm : P.map (T m) = nnrealExpMeasure r := (hasLaw_nnrealExpMeasure_iff.2 hlaw).map_eq
  let B : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ t ∧ t < p.1 + p.2 ∧ p.1 + p.2 - t ∈ C}
  have hB : MeasurableSet B := by
    have h1 : Measurable fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2 := by fun_prop
    exact (measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const h1).inter ((h1.sub_const t) hC))
  have hset : {ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω ∧ arrival T (m + 1) ω - t ∈ C} =
      (fun ω ↦ (arrival T m ω, T m ω)) ⁻¹' B := by
    ext ω
    simp [B, arrival_succ]
  rw [hset, ← Measure.map_apply (hS.prodMk (hT m)) hB,
    (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable (hT m).aemeasurable).1 hi,
    Measure.prod_apply hB, ← lintegral_mul_const' _ _ (measure_ne_top _ _),
    ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ≤ t
  · have hfib : Prod.mk s ⁻¹' B = Ioi (t - s) ∩ (fun x ↦ x - (t - s)) ⁻¹' C := by
      ext x
      simp only [B, mem_preimage, mem_ofPred_eq, hs, true_and, mem_inter_iff, mem_Ioi,
        tsub_lt_iff_left hs, tsub_tsub_eq_add_tsub_of_le hs, add_comm x s]
    rw [indicator_of_mem (show s ∈ Iic t from hs), hfib, hTm,
      nnrealExpMeasure_Ioi_inter_preimage_tsub _ _ hC]
  · have hfib : Prod.mk s ⁻¹' B = ∅ := by
      ext x
      simp [B, hs]
    rw [indicator_of_notMem (show s ∉ Iic t from hs), hfib, measure_empty]

/-- On a nonexplosive path, the count at `t` is `m` and the excess lies in `C` exactly when the
`m`-th arrival is at most `t` and the next one is after `t`, by an amount in `C`. -/
private lemma preimage_renewalExcess_inter_ae_eq
    (hP : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) (m : ℕ)
    (C : Set ℝ≥0) (F : Set Ω) :
    renewalExcess T t ⁻¹' C ∩ {ω | renewalCountNat T t ω = m} ∩ F =ᵐ[P]
      {ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω ∧ arrival T (m + 1) ω - t ∈ C} ∩ F := by
  filter_upwards [hP] with ω hω
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  refine and_congr_left fun _ ↦ ⟨fun ⟨hC, hN⟩ ↦ ?_, fun ⟨h1, h2, hC⟩ ↦ ?_⟩
  · rw [renewalExcess_def, hN] at hC
    exact ⟨((renewalCountNat_eq_iff hω).1 hN).1, ((renewalCountNat_eq_iff hω).1 hN).2, hC⟩
  · have hN := (renewalCountNat_eq_iff hω).2 ⟨h1, h2⟩
    rw [renewalExcess_def, hN]
    exact ⟨hC, rfl⟩

/-- On the event that the count at `t` is `m`, the excess lies in `C` and the increments after
index `m` lie in `D` exactly when, up to a null set, the `(m + 1)`-st arrival is the first one after
`t` and exceeds `t` by an amount in `C`, and those increments lie in `D`. -/
private lemma map_renewalExcess_prodMk_restrict_renewalCountNat_apply_prod
    (hT : ∀ n, Measurable (T n)) (hP : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop)
    (t : ℝ≥0) (m : ℕ) {C : Set ℝ≥0} {D : Set (ℕ → ℝ≥0)} (hC : MeasurableSet C)
    (hD : MeasurableSet D) :
    (P.restrict {ω | renewalCountNat T t ω = m}).map
        (fun ω ↦ (renewalExcess T t ω, fun k ↦ T (m + 1 + k) ω)) (C ×ˢ D) =
      P ({ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω ∧ arrival T (m + 1) ω - t ∈ C} ∩
        (fun ω k ↦ T (m + 1 + k) ω) ⁻¹' D) := by
  have hm : Measurable fun ω ↦ (renewalExcess T t ω, fun k ↦ T (m + 1 + k) ω) :=
    (measurable_renewalExcess hT t).prodMk (Measurable.of_eval fun k ↦ hT _)
  rw [Measure.map_apply hm (hC.prod hD), Measure.restrict_apply (hm (hC.prod hD)),
    mk_preimage_prod, inter_right_comm]
  exact measure_congr (preimage_renewalExcess_inter_ae_eq hP t m C _)

/-- On the event that the count at `t` is `m`, the excess and the increments after index `m`
together have the law of `T m` and those increments, scaled by the probability of the event. -/
private lemma map_renewalExcess_prodMk_restrict_renewalCountNat
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hP : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) (m : ℕ)
    (hlaw : HasLaw (fun ω ↦ (T m ω : ℝ)) (expMeasure r) P) :
    (P.restrict {ω | renewalCountNat T t ω = m}).map
        (fun ω ↦ (renewalExcess T t ω, fun k ↦ T (m + 1 + k) ω)) =
      P {ω | renewalCountNat T t ω = m} • P.map (fun ω ↦ (T m ω, fun k ↦ T (m + 1 + k) ω)) := by
  have := hindep.isProbabilityMeasure
  have htail : Measurable fun ω k ↦ T (m + 1 + k) ω := Measurable.of_eval fun k ↦ hT _
  -- The increments up to index `m` are independent of the later ones.
  have harr {j : ℕ} (hj : j ≤ m + 1) :
      Measurable[blockSigma T (Iio (m + 1))] (arrival T j) :=
    measurable_arrival_of_lt fun i hi ↦ measurable_blockSigma_of_mem (hi.trans_le hj)
  have hTm : Measurable[blockSigma T (Iio (m + 1))] (T m) :=
    measurable_blockSigma_of_mem (by simp)
  have htail' : Measurable[blockSigma T (Ici (m + 1))] fun ω k ↦ T (m + 1 + k) ω := by
    let : MeasurableSpace Ω := blockSigma T (Ici (m + 1))
    exact Measurable.of_eval fun k ↦
      measurable_blockSigma_of_mem (Z := T) (S := Ici (m + 1)) (i := m + 1 + k)
        (Nat.le_add_right _ _)
  have hI := indep_blockSigma_of_disjoint hindep hT (Iio_disjoint_Ici (a := m + 1) le_rfl)
  have hA {C : Set ℝ≥0} (hC : MeasurableSet C) : MeasurableSet[blockSigma T (Iio (m + 1))]
      {ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω ∧ arrival T (m + 1) ω - t ∈ C} :=
    (measurableSet_le (harr (by omega)) measurable_const).inter
      ((measurableSet_lt measurable_const (harr le_rfl)).inter
        (((harr le_rfl).sub_const t) hC))
  have hE : P {ω | renewalCountNat T t ω = m} =
      P {ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω ∧ arrival T (m + 1) ω - t ∈ univ} := by
    simpa using measure_congr (preimage_renewalExcess_inter_ae_eq hP t m univ univ)
  -- Compare the two measures on rectangles.
  refine Measure.ext_prod fun {C D} hC hD ↦ ?_
  have hright : (P {ω | renewalCountNat T t ω = m} •
        P.map (fun ω ↦ (T m ω, fun k ↦ T (m + 1 + k) ω))) (C ×ˢ D) =
      P {ω | renewalCountNat T t ω = m} *
        P (T m ⁻¹' C ∩ (fun ω k ↦ T (m + 1 + k) ω) ⁻¹' D) := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply ((hT m).prodMk htail) (hC.prod hD),
      mk_preimage_prod]
  -- Both sides factor by independence of the increments before and after index `m`.
  have hfactor : P ({ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω ∧
        arrival T (m + 1) ω - t ∈ C} ∩ (fun ω k ↦ T (m + 1 + k) ω) ⁻¹' D) =
      P {ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω ∧ arrival T (m + 1) ω - t ∈ C} *
        P ((fun ω k ↦ T (m + 1 + k) ω) ⁻¹' D) :=
    (Indep_iff _ _ P).1 hI _ _ (hA hC) (htail' hD)
  have hfactor' : P (T m ⁻¹' C ∩ (fun ω k ↦ T (m + 1 + k) ω) ⁻¹' D) =
      P (T m ⁻¹' C) * P ((fun ω k ↦ T (m + 1 + k) ω) ⁻¹' D) :=
    (Indep_iff _ _ P).1 hI _ _ (hTm hC) (htail' hD)
  -- By memorylessness of `T m`, the remaining probabilities agree.
  rw [map_renewalExcess_prodMk_restrict_renewalCountNat_apply_prod hT hP t m hC hD, hright,
    hfactor, hfactor', hE,
    measure_arrival_le_lt_arrival_succ_tsub_mem hT hindep t m hlaw hC,
    measure_arrival_le_lt_arrival_succ_tsub_mem hT hindep t m hlaw MeasurableSet.univ,
    Measure.map_apply (hT m) hC]
  simp [mul_assoc]

/-- **Restart on a count slice.** Let the increments be independent, the arrivals almost surely
tend to infinity, and the `m`-th increment be exponential. On the event that the count at `t` is
`m`, the restarted waiting-time sequence (the residual waiting time, then
`T (m + 1), T (m + 2), …`) has the law of `T m, T (m + 1), …`, scaled by the probability of the
event. In particular the restarted sequence is independent of the event, and the identity also
holds for null events. The other increments need not be exponential. -/
theorem map_renewalRestart_restrict_renewalCountNat_of_expMeasure
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hP : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) (m : ℕ)
    (hlaw : HasLaw (fun ω ↦ (T m ω : ℝ)) (expMeasure r) P) :
    (P.restrict {ω | renewalCountNat T t ω = m}).map (fun ω n ↦ renewalRestart T t n ω) =
      P {ω | renewalCountNat T t ω = m} • P.map (fun ω n ↦ T (m + n) ω) := by
  set E := {ω | renewalCountNat T t ω = m}
  let join (p : ℝ≥0 × (ℕ → ℝ≥0)) : ℕ → ℝ≥0
    | 0 => p.1
    | n + 1 => p.2 n
  have hjoin : Measurable join := by
    apply Measurable.of_eval
    intro n
    cases n <;> fun_prop
  let tail (ω : Ω) (k : ℕ) : ℝ≥0 := T (m + 1 + k) ω
  have htail : Measurable tail := Measurable.of_eval fun k ↦ hT _
  have hE : MeasurableSet E := measurable_renewalCountNat hT t (measurableSet_singleton m)
  -- On the slice the restarted sequence is the excess followed by the tail, and the shifted
  -- sequence is `T m` followed by the same tail.
  have hrestart : (fun ω n ↦ renewalRestart T t n ω) =ᵐ[P.restrict E]
      join ∘ fun ω ↦ (renewalExcess T t ω, tail ω) := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    funext n
    cases n with
    | zero => simp [join]
    | succ k =>
      simp only [renewalRestart_succ, Function.comp_apply, join, tail,
        show renewalCountNat T t ω = m from hω]
      congr 1
      omega
  have hshift : (fun ω n ↦ T (m + n) ω) = join ∘ fun ω ↦ (T m ω, tail ω) := by
    funext ω n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [Function.comp_apply, join, tail]
      congr 1
      omega
  rw [Measure.map_congr hrestart, hshift,
    ← Measure.map_map hjoin ((measurable_renewalExcess hT t).prodMk htail),
    ← Measure.map_map hjoin ((hT m).prodMk htail), ← Measure.map_smul _ hjoin.aemeasurable,
    map_renewalExcess_prodMk_restrict_renewalCountNat hT hindep hP t m hlaw]

end Slice

end TauCeti.Probability
