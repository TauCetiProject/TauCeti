/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomWalk.Simple
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.Distributions.Bernoulli.Support
import TauCeti.Probability.Distributions.Bernoulli.Transforms
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Process.Filtration.Draw
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.HittingTime.IntegerPath
import TauCeti.Probability.RandomWalk.Unbounded
import TauCeti.Probability.Ruin.ExponentialMartingale

/-!
# Gambler's ruin for nearest-neighbour walks

Let `ξ i` be independent steps which are `1` with probability `p` and `-1` with probability
`q = 1 - p`, and let `S n = ∑ i ∈ Finset.range n, ξ i` be the walk started at `0`. For positive
integers `r` and `s` let `τ` be the first time at which the walk is outside the open interval
`(-s, r)`. The time `τ` is almost surely finite, and `S τ` is `r` or `-s`. The walk leaves at the
upper barrier with probability

  `P (S τ = r) = ((q / p) ^ s - 1) / ((q / p) ^ (r + s) - 1)` for `p ≠ 1 / 2`,
  `P (S τ = r) = s / (r + s)` for `p = 1 / 2`.

Both formulas come from optional stopping at `τ` of a martingale which is a function of the walk:
`(q / p) ^ S n` in the biased case and the position `S n` itself in the fair case. Up to time `τ`
the walk stays in `[-s, r]`, so the stopped martingale is bounded. The biased formula also holds for
`p = 1`, where the walk moves to the right at every step. It fails for `p = 0`.

## Main results

* `ProbabilityTheory.iIndepFun.ae_hittingAfter_compl_Ioo_ne_top`: an integer random walk whose
  steps are not almost surely zero leaves every bounded interval.
* `TauCeti.Probability.ae_stoppedValue_hittingAfter_compl_Ioo_eq_or_eq`: if a walk with
  steps of absolute value at most one almost surely leaves `(-s, r)`, then it leaves at `r` or at
  `-s`.
* `TauCeti.Probability.measureReal_stoppedValue_hittingAfter_compl_Ioo_eq_right_of_ne_half`: the
  probability of leaving at `r` for a biased walk.
* `TauCeti.Probability.IsSimpleRandomWalk.measureReal_stoppedValue_hittingAfter_compl_Ioo_eq_right`:
  the probability of leaving at `r` for the simple random walk.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third edition,
  Wiley, 1968, Chapter XIV, §2.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  §4.8.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.MeasureTheory
open scoped unitInterval

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℤ} {r s : ℕ}

/-! ### The exit from an interval -/

/-- An integer random walk whose independent, identically distributed steps are not almost surely
zero almost surely leaves every bounded interval. -/
theorem _root_.ProbabilityTheory.iIndepFun.ae_hittingAfter_compl_Ioo_ne_top (hind : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h0 : ¬ξ 0 =ᵐ[P] 0) (a b : ℤ) :
    ∀ᵐ ω ∂P, Function.hittingAfter (partialSum ξ · ω) (Ioo a b)ᶜ 0 ≠ ⊤ := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := .of_discrete
  have h := (hind.comp (fun _ ↦ Int.cast) fun _ ↦ hcast).ae_not_isBounded_range_partialSum
    (fun i ↦ (hid i).comp hcast) fun h ↦ h0 (h.mono fun ω hω ↦ by simpa using hω)
  filter_upwards [h] with ω hω htop
  refine hω ((Metric.isBounded_Icc (a : ℝ) b).subset (range_subset_iff.2 fun n ↦ ?_))
  have hn : partialSum ξ n ω ∈ Ioo a b := by
    simpa using Function.hittingAfter_eq_top_iff.1 htop n n.zero_le
  have : partialSum (fun i ↦ (Int.cast : ℤ → ℝ) ∘ ξ i) n ω = partialSum ξ n ω := by
    simp [partialSum_apply]
  rw [this]
  exact ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩

/-- If all steps have absolute value at most one on a path, then the partial sums move by at most
one. -/
private theorem abs_partialSum_succ_sub_le {ω : Ω} (h : ∀ i, |ξ i ω| ≤ 1) (n : ℕ) :
    |partialSum ξ (n + 1) ω - partialSum ξ n ω| ≤ 1 := by
  simpa [partialSum_succ] using h n

/-- A walk with integer steps of absolute value at most one, started at `0`, which almost surely
leaves the open interval `(-s, r)` leaves it almost surely at `r` or at `-s`. -/
theorem ae_stoppedValue_hittingAfter_compl_Ioo_eq_or_eq
    (hstep : ∀ i, ∀ᵐ ω ∂P, |ξ i ω| ≤ 1)
    (hfin : ∀ᵐ ω ∂P, Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0 ≠ ⊤) :
    ∀ᵐ ω ∂P, stoppedValue (partialSum ξ)
        (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r ∨
      stoppedValue (partialSum ξ)
        (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = -s := by
  filter_upwards [ae_all_iff.2 hstep, hfin] with ω hω hne
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast hne
  rw [stoppedValue_of_eq_natCast
    (τ := fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) hn]
  exact (Function.eq_or_eq_of_hittingAfter_compl_Ioo_eq_natCast (by simp)
    (fun i _ ↦ abs_partialSum_succ_sub_le hω i) hn).symm

/-- Two walks whose steps agree almost surely leave `(-s, r)` at `r` with the same probability. -/
private theorem measureReal_exit_congr {η : ℕ → Ω → ℤ} (h : ∀ i, ξ i =ᵐ[P] η i) :
    P.real {ω | stoppedValue (partialSum ξ)
        (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r} =
      P.real {ω | stoppedValue (partialSum η)
        (fun ω ↦ Function.hittingAfter (partialSum η · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r} := by
  refine measureReal_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [ae_all_iff.2 h] with ω hω
  have hS (n : ℕ) : partialSum ξ n ω = partialSum η n ω := by simp [partialSum_apply, hω]
  simp only [stoppedValue, hS]

/-- **Optional stopping at the exit from an interval.** Let the walk have steps of absolute
value at most one and almost surely leave `(-s, r)`. If `g (S n)` is a martingale, then the mean of
`g` over the two exit points, weighted with the exit probabilities, is `g 0`. -/
private theorem measureReal_exit_mul_add [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (hS : Adapted ℱ (partialSum ξ)) {g : ℤ → ℝ}
    (hM : Martingale (fun n ω ↦ g (partialSum ξ n ω)) ℱ P)
    (hstep : ∀ i, ∀ᵐ ω ∂P, |ξ i ω| ≤ 1)
    (hfin : ∀ᵐ ω ∂P, Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0 ≠ ⊤) :
    P.real {ω | stoppedValue (partialSum ξ)
        (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r} * g r +
      (1 - P.real {ω | stoppedValue (partialSum ξ)
        (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r}) * g (-s) =
      g 0 := by
  set τ : Ω → WithTop ℕ := fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0
  have hτ : IsStoppingTime ℱ τ := hS.isStoppingTime_hittingAfter .of_discrete
  set A : Set Ω := {ω | stoppedValue (partialSum ξ) τ ω = r}
  have hA : MeasurableSet A :=
    ((hS.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl) (measurableSet_singleton _)
  obtain ⟨C, hC⟩ := ((finite_Icc (-s : ℤ) r).image fun x ↦ ‖g x‖).bddAbove
  -- Up to the exit time the walk stays in `[-s, r]`, where `g` is bounded.
  have hmean := hM.integral_stoppedValue_eq_of_norm_stoppedProcess_le
    (.of_forall fun ω ↦ continuous_of_discreteTopology.isRightContinuous) hτ hfin
    (integrable_const C)
    fun n ↦ (ae_all_iff.2 hstep).mono fun ω hω ↦ by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, min (WithTop.some n) (τ ω) = k := WithTop.exists_eq_natCast
        (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
      rw [stoppedProcess_eq_stoppedValue_apply,
        stoppedValue_of_eq_natCast (τ := fun ω ↦ min (WithTop.some n) (τ ω)) hk]
      exact hC (mem_image_of_mem _ (Function.mem_Icc_of_natCast_le_hittingAfter_compl_Ioo k.zero_le
        (by simp) (fun i _ ↦ abs_partialSum_succ_sub_le hω i) (hk ▸ min_le_right _ _)))
  have hval : stoppedValue (fun n ω ↦ g (partialSum ξ n ω)) τ =ᵐ[P]
      fun ω ↦ A.indicator (fun _ ↦ g r) ω + Aᶜ.indicator (fun _ ↦ g (-s)) ω := by
    filter_upwards [ae_stoppedValue_hittingAfter_compl_Ioo_eq_or_eq hstep hfin] with ω hω
    rw [stoppedValue_comp g]
    by_cases h : ω ∈ A
    · have h' : stoppedValue (partialSum ξ) τ ω = r := by simpa only [A, mem_ofPred_eq] using h
      simp [h, h']
    · have h' : stoppedValue (partialSum ξ) τ ω = -s :=
        hω.resolve_left (by simpa only [A, mem_ofPred_eq] using h)
      simp [h, h']
  rw [integral_congr_ae hval, integral_add ((integrable_const _).indicator hA)
    ((integrable_const _).indicator hA.compl), integral_indicator_const _ hA,
    integral_indicator_const _ hA.compl, probReal_compl_eq_one_sub hA] at hmean
  simpa using hmean

/-- If the partial sums of the steps, read as real numbers, are adapted, then so are the integer
partial sums. -/
private theorem adapted_partialSum {ℱ : Filtration ℕ mΩ}
    (h : StronglyAdapted ℱ fun n ω ↦ ∑ i ∈ Finset.range n, (ξ i ω : ℝ)) :
    Adapted ℱ (partialSum ξ) := fun n ↦ by
  refine Int.isClosedEmbedding_coe_real.measurableEmbedding.measurable_comp_iff.1 ?_
  convert (h n).measurable using 1
  ext ω
  simp [partialSum_apply]

/-- A variable with values `1` and `-1` is not almost surely zero. -/
private theorem not_ae_eq_zero [NeZero P] {X : Ω → ℤ} (h : ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = -1) :
    ¬X =ᵐ[P] 0 := fun h0 ↦ by
  obtain ⟨ω, h1, h2⟩ := (h.and h0).exists
  simp_all

/-! ### The biased walk -/

/-- For steps `1` and `-1` with probabilities `p` and `q = 1 - p`, the mean of `(q / p) ^ X` is one.
The statement is also true for `p = 0` and `p = 1`, where the logarithm is `0` by convention. -/
private theorem mgf_log_div_eq_one {X : Ω → ℤ} {p : I} (h : HasLaw X Ber((1 : ℤ), -1, p) P) :
    mgf (fun ω ↦ (X ω : ℝ)) P (Real.log ((1 - p) / p)) = 1 := by
  have := h.isProbabilityMeasure
  rcases (div_nonneg (unitInterval.one_sub_nonneg p) (unitInterval.nonneg p)).eq_or_lt
    with h0 | h0
  · simp [← h0]
  have hX : HasLaw (fun ω ↦ (X ω : ℝ)) Ber((1 : ℝ), -1, p) P :=
    HasLaw.fun_comp ⟨Measurable.of_discrete.aemeasurable, by
      simp [map_bernoulliMeasure' _ _ Measurable.of_discrete]⟩ h
  rw [hX.mgf_eq_of_bernoulliMeasure, mul_neg, mul_one, Real.exp_neg, Real.exp_log h0]
  obtain ⟨h1, h2⟩ := div_ne_zero_iff.1 h0.ne'
  field_simp
  ring

/-- A walk whose steps are all `1` leaves `(-s, r)` at `r`, unless it starts at the lower end. -/
private theorem measureReal_exit_of_ae_eq_one [IsProbabilityMeasure P]
    (hone : ∀ i, ∀ᵐ ω ∂P, ξ i ω = 1) (hrs : 0 < r + s) :
    P.real {ω | stoppedValue (partialSum ξ)
        (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r} =
      if 0 < s then 1 else 0 := by
  -- The walk is at `n` at time `n`, so it leaves at time `r`, or at time `0` if `s = 0`.
  have hexit : ∀ᵐ ω ∂P, stoppedValue (partialSum ξ)
      (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r ↔ 0 < s := by
    filter_upwards [ae_all_iff.2 hone] with ω hω
    have hS (n : ℕ) : partialSum ξ n ω = n := by simp [partialSum_apply, hω]
    have hn : Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0 =
        (if 0 < s then r else 0 : ℕ) := by
      simp only [Function.hittingAfter_eq_natCast_iff, hS, mem_compl_iff, not_not, mem_Ioo, mem_Ico]
      split_ifs <;> exact ⟨by lia, by lia, fun j hj ↦ by lia⟩
    rw [stoppedValue_of_eq_natCast
      (τ := fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) hn, hS]
    split_ifs <;> lia
  rw [measureReal_congr (t := {_ω | 0 < s}) (Filter.Eventually.set_eq hexit)]
  split_ifs with hs <;> simp [hs]

/-- **Gambler's ruin for a biased walk.** Let the independent steps be `1` with probability `p` and
`-1` with probability `q = 1 - p`, where `p ≠ 0` and `p ≠ 1 / 2`. The walk started at `0` leaves
the open interval `(-s, r)` at `r` with probability `((q / p) ^ s - 1) / ((q / p) ^ (r + s) - 1)`.
One of the integers `r` and `s` may be zero. For `p = 1` and `0 < s` the probability is one. -/
theorem measureReal_stoppedValue_hittingAfter_compl_Ioo_eq_right_of_ne_half {p : I} (hp0 : p ≠ 0)
    (hp : (p : ℝ) ≠ 1 / 2) (hlaw : ∀ i, HasLaw (ξ i) Ber((1 : ℤ), -1, p) P)
    (hind : iIndepFun ξ P) (hrs : 0 < r + s) :
    P.real {ω | stoppedValue (partialSum ξ)
        (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r} =
      (((1 - p) / p : ℝ) ^ s - 1) / (((1 - p) / p : ℝ) ^ (r + s) - 1) := by
  have := hind.isProbabilityMeasure
  rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp1
  · obtain rfl : p = 1 := Subtype.ext hp1
    rw [measureReal_exit_of_ae_eq_one (fun i ↦ ((hlaw i).ae_iff (p := (· = 1)) .of_discrete).2
      (by simp)) hrs]
    rcases s.eq_zero_or_pos with rfl | hs
    · simp [show r ≠ 0 by lia]
    · simp [hs, hs.ne']
  have hp0' : 0 < (p : ℝ) := unitInterval.pos_iff_ne_zero.2 hp0
  have ht0 : 0 < (1 - p) / (p : ℝ) := div_pos (sub_pos.2 hp1) hp0'
  have ht1 : (1 - p) / (p : ℝ) ≠ 1 := fun h ↦ hp (by
    rw [div_eq_one_iff_eq hp0'.ne'] at h; linarith)
  -- Replace the steps by measurable ones.
  choose η hη hξη using fun i ↦ (hlaw i).aemeasurable
  rw [measureReal_exit_congr hξη]
  have hlaw' (i : ℕ) : HasLaw (η i) Ber((1 : ℤ), -1, p) P := (hlaw i).congr (hξη i).symm
  have hstep (i : ℕ) := (hlaw' i).ae_eq_or_eq_of_bernoulliMeasure
  have hid (i : ℕ) := (hlaw' i).identDistrib (hlaw' 0)
  have hind' := hind.congr hξη
  -- The martingale is `(q / p) ^ S n`.
  have hcast (i : ℕ) : Measurable fun ω ↦ (η i ω : ℝ) := Measurable.of_discrete.comp (hη i)
  have hM := martingale_exp_mul_sum hcast
    (hind'.comp (fun _ ↦ (Int.cast : ℤ → ℝ)) fun _ ↦ .of_discrete)
    (fun i ↦ (hid i).comp (u := (Int.cast : ℤ → ℝ)) .of_discrete) (mgf_log_div_eq_one (hlaw' 0))
  have hkey := measureReal_exit_mul_add (g := fun x ↦ ((1 - p) / p : ℝ) ^ x) (r := r) (s := s)
    (adapted_partialSum (Filtration.stronglyAdapted_natural _))
    (by
      convert hM using 3 with n ω
      rw [Real.exp_mul, Real.exp_log ht0, partialSum_apply, ← Int.cast_sum, Real.rpow_intCast])
    (fun i ↦ (hstep i).mono fun ω hω ↦ ((abs_eq zero_le_one).2 hω).le)
    (hind'.ae_hittingAfter_compl_Ioo_ne_top hid (not_ae_eq_zero (hstep 0)) (-s) r)
  rw [eq_div_iff (sub_ne_zero.2 fun h ↦ ht1 ((pow_eq_one_iff_of_nonneg ht0.le hrs.ne').1 h)),
    pow_add]
  simp only [zpow_natCast, zpow_neg, zpow_zero] at hkey
  generalize ((1 - p) / p : ℝ) = t at *
  have := (pow_pos ht0 s).ne'
  field_simp at hkey
  linarith

/-! ### The fair walk -/

/-- **Gambler's ruin for the simple random walk.** Started at `0`, the walk leaves the open interval
`(-s, r)` at `r` with probability `s / (r + s)`. One of the integers `r` and `s` may be zero. -/
theorem IsSimpleRandomWalk.measureReal_stoppedValue_hittingAfter_compl_Ioo_eq_right
    (h : IsSimpleRandomWalk P ξ) (hrs : 0 < r + s) :
    P.real {ω | stoppedValue (partialSum ξ)
        (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) (Ioo (-s : ℤ) r)ᶜ 0) ω = r} =
      s / (r + s) := by
  have := h.indep.isProbabilityMeasure
  -- Replace the steps by measurable ones.
  choose η hη hξη using fun i ↦ (h.hasLaw i).aemeasurable
  rw [measureReal_exit_congr hξη]
  have hlaw (i : ℕ) : HasLaw (η i) signLaw P := (h.hasLaw i).congr (hξη i).symm
  have hind := h.indep.congr hξη
  have hstep (i : ℕ) := (hlaw i).ae_eq_one_or_eq_neg_one_of_signLaw
  have hcast (i : ℕ) : Measurable fun ω ↦ (η i ω : ℝ) := Measurable.of_discrete.comp (hη i)
  -- The position is a martingale for the filtration of the steps taken so far.
  have hM := martingale_sum_range
    (fun i ↦ (measurable_drawFiltration hcast i.lt_succ_self).stronglyMeasurable)
    (fun i ↦ .of_bound (hcast i).aestronglyMeasurable 1 ((hstep i).mono fun ω hω ↦ by
      rcases hω with hω | hω <;> simp [hω]))
    fun i ↦ ((hind.comp (fun _ ↦ (Int.cast : ℤ → ℝ)) fun _ ↦ .of_discrete)
      |>.condExp_drawFiltration_ae_eq hcast le_rfl).trans (.of_forall fun _ ↦ by
        simpa using (hlaw i).intCast_of_signLaw.integral_eq)
  have hkey := measureReal_exit_mul_add (g := fun x ↦ (x : ℝ)) (r := r) (s := s)
    (adapted_partialSum hM.stronglyAdapted) (by simpa [partialSum_apply] using hM)
    (fun i ↦ (hstep i).mono fun ω hω ↦ ((abs_eq zero_le_one).2 hω).le)
    (hind.ae_hittingAfter_compl_Ioo_ne_top (fun i ↦ (hlaw i).identDistrib (hlaw 0))
      (not_ae_eq_zero (hstep 0)) (-s) r)
  have : (0 : ℝ) < r + s := by exact_mod_cast hrs
  rw [eq_div_iff this.ne']
  push_cast at hkey
  linarith

end TauCeti.Probability
