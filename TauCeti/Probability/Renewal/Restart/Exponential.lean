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
import TauCeti.Probability.Renewal.Exponential.Independence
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
exponential and the arrivals almost surely tend to infinity, then conditionally on the event that
`m` arrivals have occurred by `t`, and on any event of the completed increments
`T 0, …, T (m - 1)`, the restarted sequence has the law of the shifted sequence
`T m, T (m + 1), …` (`TauCeti.Probability.map_renewalRestart_restrict_prefix_count_of_expMeasure`).
This law may depend on `m`. Exponential increments with bounded rates, independent or not, do not
explode (`TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure_of_le`). For exponential
holding times whose rates depend on the current state, such as those of the two-state chain, the
conditional law of the restarted holding times given the current count `m` thus depends on `m` only
through the current state. This is the Markov property used for the Chapman–Kolmogorov
equation.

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

/-- Prepend a value to a sequence: the sequence `p.1, p.2 0, p.2 1, …`. -/
private def consSeq (p : ℝ≥0 × (ℕ → ℝ≥0)) : ℕ → ℝ≥0
  | 0 => p.1
  | n + 1 => p.2 n

private lemma measurable_consSeq : Measurable consSeq := by
  refine Measurable.of_eval fun n ↦ ?_
  cases n <;> simp only [consSeq] <;> fun_prop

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
  convert (hE.prodMk hU hEU (hindep.indepFun_zero_succ hT)).comp measurable_consSeq using 1 <;>
    (funext ω n; cases n <;>
      simp [consSeq, renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm])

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
memorylessness, followed by the untouched increments `T (m + 1), T (m + 2), …`. So conditionally on
that event, and on any event of the completed increments, it has the law of the shifted sequence
`T m, T (m + 1), …`; the other increments need not be exponential or identically distributed. -/

/-- **Restart on a count slice.** Let the increments be independent, the arrivals almost surely
tend to infinity, and the `m`-th increment be exponential. On the event that the completed
increments `T 0, …, T (m - 1)` lie in `A` and the count at `t` is `m`, the restarted waiting-time
sequence (the residual waiting time, then `T (m + 1), T (m + 2), …`) has the law of
`T m, T (m + 1), …`, scaled by the probability of the event. In other words, conditionally on the
event (when it has positive probability) the restarted sequence has the law of
`T m, T (m + 1), …`; this law may depend on `m`. The identity also holds for null events, and the
other increments need not be exponential. -/
theorem map_renewalRestart_restrict_prefix_count_of_expMeasure
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hP : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop) (m : ℕ)
    (hlaw : HasLaw (fun ω ↦ (T m ω : ℝ)) (expMeasure r) P)
    {A : Set (Fin m → ℝ≥0)} (hA : MeasurableSet A) (t : ℝ≥0) :
    (P.restrict {ω | (fun i : Fin m ↦ T i ω) ∈ A ∧ renewalCountNat T t ω = m}).map
        (fun ω n ↦ renewalRestart T t n ω) =
      P {ω | (fun i : Fin m ↦ T i ω) ∈ A ∧ renewalCountNat T t ω = m} •
        P.map (fun ω n ↦ T (m + n) ω) := by
  have := hindep.isProbabilityMeasure
  set H := {ω | (fun i : Fin m ↦ T i ω) ∈ A ∧ renewalCountNat T t ω = m}
  let g : ℝ × (ℕ → ℝ≥0) → ℕ → ℝ≥0 := consSeq ∘ Prod.map Real.toNNReal id
  have hg : Measurable g := measurable_consSeq.comp (measurable_real_toNNReal.prodMap measurable_id)
  have htail : Measurable fun ω k ↦ T (m + 1 + k) ω := Measurable.of_eval fun k ↦ hT _
  have hY : Measurable fun ω ↦ ((renewalExcess T t ω : ℝ), renewalUnusedTail T t ω) :=
    (measurable_renewalExcess hT t).coe_nnreal_real.prodMk (measurable_renewalUnusedTail hT t)
  have hH : MeasurableSet H := by
    simp only [H, ofPred_and]
    exact ((Measurable.of_eval fun i : Fin m ↦ hT i) hA).inter
      (measurable_renewalCountNat hT t (measurableSet_singleton m))
  -- On the event the restarted sequence is the excess followed by the unused tail, and the
  -- shifted sequence is `T m` followed by the same tail.
  have hrestart : (fun ω n ↦ renewalRestart T t n ω) =ᵐ[P.restrict H]
      g ∘ fun ω ↦ ((renewalExcess T t ω : ℝ), renewalUnusedTail T t ω) := by
    filter_upwards [ae_restrict_mem hH] with ω hω
    funext n
    cases n with
    | zero => simp [g, consSeq]
    | succ k =>
      simp only [renewalRestart_succ, Function.comp_apply, g, Prod.map, consSeq, id,
        renewalUnusedTail_apply, hω.2]
      congr 1
      omega
  have hshift : (fun ω n ↦ T (m + n) ω) =
      g ∘ fun ω ↦ ((T m ω : ℝ), fun k ↦ T (m + 1 + k) ω) := by
    funext ω n
    cases n with
    | zero => simp [g, consSeq]
    | succ k =>
      simp only [Function.comp_apply, g, Prod.map, consSeq, id]
      congr 1
      omega
  -- `T m` is independent of the later increments, so the shifted sequence splits the same way.
  have hindep' : IndepFun (fun ω ↦ (T m ω : ℝ)) (fun ω k ↦ T (m + 1 + k) ω) P := by
    have h := (hindep.precomp (add_right_injective m)).indepFun_zero_succ fun k ↦ hT (m + k)
    have hsucc : (fun ω k ↦ T (m + (k + 1)) ω) = fun ω k ↦ T (m + 1 + k) ω := by
      funext ω k
      rw [add_comm k 1, add_assoc]
    simp only [add_zero, hsucc] at h
    exact h.comp measurable_coe_nnreal_real measurable_id
  have hlaw' : P.map (fun ω ↦ ((T m ω : ℝ), fun k ↦ T (m + 1 + k) ω)) =
      (expMeasure r).prod (P.map fun ω k ↦ T (m + 1 + k) ω) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hT m).coe_nnreal_real.aemeasurable
      htail.aemeasurable).1 hindep', hlaw.map_eq]
  rw [Measure.map_congr hrestart, hshift, ← Measure.map_map hg hY,
    ← Measure.map_map hg ((hT m).coe_nnreal_real.prodMk htail),
    map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure hT hindep hP m hlaw
      hA t, hlaw', Measure.map_smul _ hg.aemeasurable]

end Slice

end TauCeti.Probability
