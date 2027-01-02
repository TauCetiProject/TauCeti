/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PartialSups
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
import Mathlib.Algebra.Order.Group.PartialSups
import Mathlib.Algebra.Order.SuccPred.PartialSups
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.MeasurableSpace.LeastENatBound
import TauCeti.MeasureTheory.Order.Lattice
import TauCeti.Order.PartialSups
import TauCeti.Order.SuccPred.IntermediateValue
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Monotone
import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Probability.ProductMeasure

/-!
# Coalescence time of the walk on a path

Consider the random walk on `{0, 1, …, n}` driven by coin flips `u : ℕ → Bool`: a `true` flip moves
every state up by `1` (staying put at `n`) and a `false` flip moves every state down by `1`
(staying put at `0`). This update `TauCeti.Probability.pathUpdate n` is monotone on `Fin (n + 1)`.

Let `S_s = TauCeti.Probability.stepSum u s` be the partial sum of the `±1` steps up to time `s`,
and let `R_t = TauCeti.Probability.stepRange u t = max_{s ≤ t} S_s - min_{s ≤ t} S_s` be the range
of the partial sums up to time `t`. While `R_t ≤ n`, the extreme forward trajectories reflect only
at their own endpoints: `G_t 0 = S_t - min_{s ≤ t} S_s` and `G_t n = n + S_t - max_{s ≤ t} S_s`.
Their separation is therefore `n - R_t`, so by monotonicity the forward composition `G_t` is
constant if and only if `n ≤ R_t`. Consequently the forward coalescence time is the first time
`R_t` reaches `n`. Reversing the first `t` coin flips leaves the range unchanged, so the backward
and forward coalescence times of the path walk coincide for every coin sequence.

For independent fair coin flips, at the first time `τ_r` that the range reaches `r`, the walk `S`
sits at an endpoint of an interval of width `r`, so reaching range `r + 1` takes the exit time of a
fresh simple random walk from an interval of width `r + 2` starting at distance `1` from one
boundary. That expected exit time is `r + 1`, so summing from `r = 0` to `n - 1` gives
`E T = n (n + 1) / 2`.

## Main definitions

* `TauCeti.Probability.pathUpdate`: the monotone update of the reflecting walk on `Fin (n + 1)`.
* `TauCeti.Probability.stepSum`: the partial sums `S_s = ∑_{k < s} (±1)` of the coin flips.
* `TauCeti.Probability.stepRange`: the range `max_{s ≤ t} S_s - min_{s ≤ t} S_s` up to time `t`.

## Main statements

* `TauCeti.Probability.monotone_pathUpdate`: `pathUpdate n` is monotone for every coin value.
* `TauCeti.Probability.monotone_stepRange`: `stepRange u` is nondecreasing in time.
* `TauCeti.Probability.forall_forwardMap_pathUpdate_eq_iff`: `G_t` is constant iff `n ≤ R_t`.
* `TauCeti.Probability.forwardCoalescenceTime_pathUpdate`: the forward coalescence time of
  `pathUpdate n` is the least `t` with `n ≤ stepRange u t`.
* `TauCeti.Probability.lintegral_forwardCoalescenceTime_pathUpdate`: with independent fair coin
  flips, the mean forward coalescence time of `pathUpdate n` is `n (n + 1) / 2`.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_pathUpdate`: with independent fair coin
  flips, the mean backward coalescence time of `pathUpdate n` is `n (n + 1) / 2`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Example 22.8.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Path update, partial sums, and range -/

/-- The update of the reflecting walk on `{0, 1, …, n}`: `true` moves every state up by one
(staying put at `n`), and `false` moves every state down by one (staying put at `0`). -/
def pathUpdate (n : ℕ) (x : Fin (n + 1)) (b : Bool) : Fin (n + 1) :=
  if b then ⟨min (x.val + 1) n, by omega⟩ else ⟨x.val - 1, by omega⟩

/-- The partial sums `S_s = ∑_{k < s} (±1)` of the steps given by `u`. -/
def stepSum (u : ℕ → Bool) (s : ℕ) : ℤ :=
  ∑ k ∈ range s, if u k then 1 else -1

/-- The range `max_{s ≤ t} S_s - min_{s ≤ t} S_s` of the partial sums up to time `t`. -/
def stepRange (u : ℕ → Bool) (t : ℕ) : ℤ :=
  partialSups (stepSum u) t - (range (t + 1)).inf' nonempty_range_add_one (stepSum u)

private def flipCoins (u : ℕ → Bool) : ℕ → Bool := fun i => !(u i)

/-- The path update is monotone in the state for every coin value. -/
theorem monotone_pathUpdate (n : ℕ) (b : Bool) : Monotone fun x => pathUpdate n x b := by
  intro x y hxy
  cases b <;> simp only [pathUpdate, Bool.false_eq_true, ↓reduceIte, Fin.le_def] <;> omega

/-- The partial sum at time `0` is `0`. -/
@[simp]
theorem stepSum_zero (u : ℕ → Bool) : stepSum u 0 = 0 := by simp [stepSum]

/-- The partial sum at time `s + 1` adds `+1` for `true` and `-1` for `false`. -/
theorem stepSum_succ (u : ℕ → Bool) (s : ℕ) :
    stepSum u (s + 1) = stepSum u s + if u s then 1 else -1 := by
  simp [stepSum, sum_range_succ]

private theorem stepSum_add (u : ℕ → Bool) (k j : ℕ) :
    stepSum u (k + j) = stepSum u k + stepSum (fun i => u (k + i)) j := by
  simp [stepSum, sum_range_add]
private theorem stepSum_congr {u v : ℕ → Bool} {s : ℕ} (h : ∀ i < s, u i = v i) :
    stepSum u s = stepSum v s :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
private theorem stepSum_flip (u : ℕ → Bool) (s : ℕ) : stepSum (flipCoins u) s = -stepSum u s := by
  simp only [stepSum, flipCoins, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by by_cases h : u k <;> simp [h]
private theorem stepRange_eq_partialSups_add_flip (u : ℕ → Bool) (t : ℕ) :
    stepRange u t = partialSups (stepSum u) t + partialSups (stepSum (flipCoins u)) t := by
  rw [stepRange, sub_eq_add_neg]; congr 1
  rw [partialSups_eq_sup'_range]
  refine le_antisymm ?_
    (sup'_le _ _ fun s hs => by rw [stepSum_flip, neg_le_neg_iff]; exact inf'_le _ hs)
  rw [neg_le]
  exact le_inf' _ _ fun s hs => by
    rw [← neg_le_neg_iff, neg_neg, ← stepSum_flip]; exact le_sup' (stepSum (flipCoins u)) hs
private theorem partialSups_stepSum_congr {u v : ℕ → Bool} {t : ℕ} (h : ∀ i < t, u i = v i) :
    partialSups (stepSum u) t = partialSups (stepSum v) t :=
  sup'_congr nonempty_Iic rfl fun _ hs =>
    stepSum_congr fun i hi => h i (lt_of_lt_of_le hi (mem_Iic.1 hs))

/-- The range at time `0` is `0`. -/
@[simp]
theorem stepRange_zero (u : ℕ → Bool) : stepRange u 0 = 0 := by
  simp [stepRange_eq_partialSups_add_flip]

/-- The range is nondecreasing in time. -/
theorem monotone_stepRange (u : ℕ → Bool) : Monotone (stepRange u) := fun _ _ hst => by
  simp only [stepRange_eq_partialSups_add_flip]
  exact add_le_add (partialSups_monotone _ hst) (partialSups_monotone _ hst)

private theorem stepRange_flip (u : ℕ → Bool) (t : ℕ) :
    stepRange (flipCoins u) t = stepRange u t := by
  rw [stepRange_eq_partialSups_add_flip, stepRange_eq_partialSups_add_flip,
    show flipCoins (flipCoins u) = u from funext fun i => Bool.not_not (u i), add_comm]
private theorem stepRange_congr {u v : ℕ → Bool} {t : ℕ} (h : ∀ i < t, u i = v i) :
    stepRange u t = stepRange v t := by
  simp only [stepRange_eq_partialSups_add_flip]
  rw [partialSups_stepSum_congr h,
    partialSups_stepSum_congr (u := flipCoins u) (v := flipCoins v) fun i hi =>
      congrArg Bool.not (h i hi)]
private theorem stepRange_succ_le (u : ℕ → Bool) (t : ℕ) :
    stepRange u (t + 1) ≤ stepRange u t + 1 := by
  simp only [stepRange_eq_partialSups_add_flip, partialSups_add_one]
  have h1 : stepSum u t ≤ partialSups (stepSum u) t := le_partialSups _ t
  have h2 : stepSum (flipCoins u) t ≤ partialSups (stepSum (flipCoins u)) t := le_partialSups _ t
  have hS := stepSum_succ u t; have hF := stepSum_flip u t; have hF1 := stepSum_flip u (t + 1)
  cases hu : u t <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hS <;> omega
private theorem partialSups_stepSum_add (u : ℕ → Bool) (k j : ℕ) :
    partialSups (stepSum u) (k + j) =
      max (partialSups (stepSum u) k)
        (stepSum u k + partialSups (stepSum fun i => u (k + i)) j) := by
  rw [TauCeti.partialSups_add, ← partialSups_const_add]
  simp_rw [stepSum_add]

/-! ### Deterministic coalescence times -/

/-- While the range up to time `t` is at most `n`, the bottom and top forward trajectories satisfy
`G_t ⊥ = S_t - min_{s ≤ t} S_s` and `G_t ⊤ = n + S_t - max_{s ≤ t} S_s`. -/
private theorem forwardMap_pathUpdate_bot_and_top (n : ℕ) (u : ℕ → Bool) (t : ℕ)
    (ht : stepRange u t ≤ n) :
    ((forwardMap (pathUpdate n) u t ⊥).val : ℤ) =
        stepSum u t + partialSups (stepSum (flipCoins u)) t ∧
      ((forwardMap (pathUpdate n) u t ⊤).val : ℤ) =
        (n : ℤ) + stepSum u t - partialSups (stepSum u) t := by
  induction t with
  | zero => exact ⟨by simp; rfl, by simp [Fin.top_eq_last]⟩
  | succ t ih =>
    obtain ⟨hbot, htop⟩ := ih ((monotone_stepRange u (Nat.le_succ t)).trans ht)
    have hR := stepRange_eq_partialSups_add_flip u (t + 1)
    have hS := stepSum_succ u t; have hF := stepSum_flip u (t + 1)
    have hM := partialSups_add_one (stepSum u) t
    have hm := partialSups_add_one (stepSum (flipCoins u)) t
    rw [forwardMap_succ, forwardMap_succ]
    cases hu : u t <;>
      simp only [hu, pathUpdate, Bool.false_eq_true, ↓reduceIte] at hS hM hm ⊢ <;> omega

/-- The forward composition of `t` path updates is constant if and only if the range of the first
`t` partial sums is at least `n`. -/
theorem forall_forwardMap_pathUpdate_eq_iff (n : ℕ) (u : ℕ → Bool) (t : ℕ) :
    (∀ x y, forwardMap (pathUpdate n) u t x = forwardMap (pathUpdate n) u t y) ↔
      (n : ℤ) ≤ stepRange u t := by
  constructor
  · intro hconst; by_contra hlt; push Not at hlt
    obtain ⟨hbot, htop⟩ := forwardMap_pathUpdate_bot_and_top n u t hlt.le
    have heq : ((forwardMap (pathUpdate n) u t ⊥).val : ℤ) =
        ((forwardMap (pathUpdate n) u t ⊤).val : ℤ) := by rw [hconst ⊥ ⊤]
    have hR := stepRange_eq_partialSups_add_flip u t; omega
  · intro hge
    obtain ⟨s, ⟨-, hst⟩, hs⟩ := Nat.exists_mem_Icc_eq_of_le_succ (Nat.zero_le t)
      (fun m _ _ => stepRange_succ_le u m) (by simp) hge
    obtain ⟨hbot, htop⟩ := forwardMap_pathUpdate_bot_and_top n u s hs.le
    have hR := stepRange_eq_partialSups_add_flip u s
    exact forwardMap_apply_eq_of_le ((forall_forwardMap_eq_iff_bot_eq_top
      (monotone_pathUpdate n) u s).2 (Fin.ext (by omega))) hst

/-- **Forward coalescence time of the walk on a path.** For every coin sequence `u`, the forward
coalescence time of `pathUpdate n` is the least `t` at which `stepRange u t ≥ n`. -/
theorem forwardCoalescenceTime_pathUpdate (n : ℕ) (u : ℕ → Bool) :
    forwardCoalescenceTime (pathUpdate n) u =
      ⨅ (t : ℕ) (_ : (n : ℤ) ≤ stepRange u t), (t : ℕ∞) := by
  rw [forwardCoalescenceTime_eq_iInf]
  simp_rw [forall_forwardMap_pathUpdate_eq_iff]

private theorem stepSum_rev (u : ℕ → Bool) {t j : ℕ} (hj : j ≤ t) :
    stepSum (fun k => u (t - 1 - k)) j = stepSum u t - stepSum u (t - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : j < t := Nat.lt_of_succ_le hj
    rw [stepSum_succ, ih hlt.le, show t - j = t - (j + 1) + 1 by omega, stepSum_succ,
      show t - (j + 1) = t - 1 - j by omega]; omega
private theorem partialSups_stepSum_rev (u : ℕ → Bool) (t : ℕ) :
    partialSups (stepSum fun k => u (t - 1 - k)) t =
      stepSum u t + partialSups (stepSum (flipCoins u)) t := by
  refine le_antisymm (partialSups_le _ _ _ fun j hj => ?_) ?_
  · rw [stepSum_rev u hj, sub_eq_add_neg, ← stepSum_flip]
    exact add_le_add_right (le_partialSups_of_le _ (Nat.sub_le t j)) _
  · rw [← partialSups_const_add]
    refine partialSups_le _ _ _ fun s hs => ?_
    have h := stepSum_rev u (Nat.sub_le t s)
    rw [Nat.sub_sub_self hs, sub_eq_add_neg, ← stepSum_flip] at h
    exact h ▸ le_partialSups_of_le _ (Nat.sub_le t s)
private theorem backwardCoalescenceTime_pathUpdate_eq_forward (n : ℕ) (u : ℕ → Bool) :
    backwardCoalescenceTime (pathUpdate n) u = forwardCoalescenceTime (pathUpdate n) u := by
  have hrev (t : ℕ) : stepRange (fun k => u (t - 1 - k)) t = stepRange u t := by
    rw [stepRange_eq_partialSups_add_flip, stepRange_eq_partialSups_add_flip,
      show flipCoins (fun k => u (t - 1 - k)) = fun k => flipCoins u (t - 1 - k) from rfl,
      partialSups_stepSum_rev u t, partialSups_stepSum_rev (flipCoins u) t, stepSum_flip,
      show flipCoins (flipCoins u) = u from funext fun i => Bool.not_not (u i)]; omega
  rw [backwardCoalescenceTime_eq_iInf, forwardCoalescenceTime_eq_iInf]
  simp_rw [backwardMap_eq_forwardMap, forall_forwardMap_pathUpdate_eq_iff, hrev]

/-! ### Stopping times on coin sequences and prefix-shift integration -/

private noncomputable def exitTime (a b : ℕ) (u : ℕ → Bool) : ℕ∞ :=
  TauCeti.leastENatBound fun t => (a : ℤ) ≤ stepSum u t ∨ stepSum u t ≤ -(b : ℤ)
private noncomputable def rangeHitTime (r : ℕ) (u : ℕ → Bool) : ℕ∞ :=
  TauCeti.leastENatBound fun t => (r : ℤ) ≤ stepRange u t
private theorem exitTime_flip (a b : ℕ) (u : ℕ → Bool) :
    exitTime a b (flipCoins u) = exitTime b a u :=
  congrArg TauCeti.leastENatBound (funext fun t => propext (by rw [stepSum_flip]; omega))
private theorem rangeHitTime_flip (r : ℕ) (u : ℕ → Bool) :
    rangeHitTime r (flipCoins u) = rangeHitTime r u := by
  simp only [rangeHitTime, stepRange_flip]
private theorem measurable_stepSum (t : ℕ) : Measurable fun u : ℕ → Bool => stepSum u t :=
  Finset.measurable_sum _ fun k _ =>
    (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℤ) else -1)).comp
      (measurable_pi_apply k)
private theorem measurable_rangeHitTime (r : ℕ) : Measurable (rangeHitTime r) :=
  TauCeti.measurable_leastENatBound fun t =>
    measurableSet_le measurable_const <|
      ((by simp_rw [partialSups_eq_sup'_range]; exact Finset.measurable_range_sup'' fun k _ =>
          measurable_stepSum k) : Measurable fun u => partialSups (stepSum u) t).sub <|
        Finset.measurable_inf'' nonempty_range_add_one fun k _ => measurable_stepSum k
private theorem measurableSet_of_prefix {k : ℕ} {A : Set (ℕ → Bool)}
    (hA : ∀ u v, (∀ i < k, u i = v i) → (u ∈ A ↔ v ∈ A)) : MeasurableSet A := by
  rw [show A = (fun (u : ℕ → Bool) (i : Fin k) => u i.val) ⁻¹'
      {w | (fun i => if h : i < k then w ⟨i, h⟩ else false) ∈ A} from
    Set.ext fun u => hA u _ fun i hi => by simp [hi]]
  exact (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val) MeasurableSet.of_discrete

private theorem lintegral_infinitePi_bool (ρ : Measure Bool) (f : (ℕ → Bool) → ℝ≥0∞) :
    ∫⁻ u, f u ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      ρ {true} * ∫⁻ v, f ((prefixSplitEquiv 1).symm (fun _ => true, v)) ∂
          Measure.infinitePi (fun _ : ℕ => ρ) +
        ρ {false} * ∫⁻ v, f ((prefixSplitEquiv 1).symm (fun _ => false, v)) ∂
          Measure.infinitePi (fun _ : ℕ => ρ) := by
  by_cases hρ : IsProbabilityMeasure ρ
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ => ρ) fun h => hρ (h 0)]
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
  let e : (ℕ → Bool) ≃ᵐ Bool × (ℕ → Bool) :=
    (prefixSplitEquiv 1).trans ((MeasurableEquiv.funUnique (Fin 1) Bool).prodCongr (.refl _))
  have hmap : μ.map e = ρ.prod μ := by
    rw [show (e : (ℕ → Bool) → Bool × (ℕ → Bool)) = fun x => (x 0, fun n => x (n + 1)) from
      funext fun x => by simp [e, prefixSplitEquiv_apply, Nat.add_comm]; rfl]
    exact TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ _
  have hρeq : ρ = ρ {true} • Measure.dirac true + ρ {false} • Measure.dirac false :=
    Measure.ext_of_singleton fun b => by cases b <;> simp
  have (b : Bool) : IsFiniteMeasure (ρ {b} • Measure.dirac b) := ⟨by simp [measure_lt_top ρ {b}]⟩
  conv_lhs => rw [show μ = (ρ.prod μ).map e.symm by
    rw [← hmap, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]]
  rw [e.symm.measurableEmbedding.lintegral_map]
  conv_lhs => rw [hρeq]
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod,
    Measure.dirac_prod, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    (measurableEmbedding_prodMk_left true).lintegral_map,
    (measurableEmbedding_prodMk_left false).lintegral_map]; rfl

/-- Integrating a function of the `k`-shifted coin sequence over an event depending only on the
first `k` coordinates factorizes under the product measure `ρ^ℕ`. -/
private theorem setLIntegral_shift_eq_mul (ρ : Measure Bool)
    {k : ℕ} {A : Set (ℕ → Bool)} (hA : ∀ u v, (∀ i < k, u i = v i) → (u ∈ A ↔ v ∈ A))
    (f : (ℕ → Bool) → ℝ≥0∞) :
    ∫⁻ u in A, f (fun i => u (k + i)) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      Measure.infinitePi (fun _ : ℕ => ρ) A *
        ∫⁻ v, f v ∂Measure.infinitePi (fun _ : ℕ => ρ) := by
  by_cases hρ : IsProbabilityMeasure ρ
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ => ρ) fun h => hρ (h 0)]
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
  induction k generalizing A with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp
    · simp [Set.eq_univ_iff_forall.2 fun u => (hA u u₀ (by simp)).2 hu₀, μ]
  | succ k ih =>
    let cons (b : Bool) (v : ℕ → Bool) : ℕ → Bool := (prefixSplitEquiv 1).symm (fun _ => b, v)
    have hcons (b : Bool) : ∀ u v, (∀ i < k, u i = v i) →
        (u ∈ cons b ⁻¹' A ↔ v ∈ cons b ⁻¹' A) := fun u v huv =>
      hA (cons b u) (cons b v) fun i hi => by
        cases i with
        | zero => simp [cons]
        | succ j => simpa [cons] using huv j (Nat.lt_of_succ_lt_succ hi)
    have hstep (b : Bool) (g : (ℕ → Bool) → ℝ≥0∞) :
        ∫⁻ v, A.indicator g (cons b v) ∂μ = ∫⁻ v in cons b ⁻¹' A, g (cons b v) ∂μ := by
      rw [← lintegral_indicator (measurableSet_of_prefix (hcons b))]
      exact lintegral_congr fun v => by by_cases hv : cons b v ∈ A <;> simp [Set.indicator, hv]
    have htail (b : Bool) (v : ℕ → Bool) :
        (fun i => cons b v (k + 1 + i)) = fun i => v (k + i) := funext fun i => by
      simp [cons, show k + 1 + i = (k + i) + 1 by omega]
    have hAm : MeasurableSet A := measurableSet_of_prefix hA
    rw [← lintegral_indicator hAm, lintegral_infinitePi_bool ρ]
    conv_rhs => rw [← setLIntegral_one, ← lintegral_indicator hAm, lintegral_infinitePi_bool ρ]
    have h1 (b : Bool) : ∫⁻ v, A.indicator (fun u => f (fun i => u (k + 1 + i))) (cons b v) ∂μ =
        μ (cons b ⁻¹' A) * ∫⁻ v, f v ∂μ := by
      rw [hstep]; simp_rw [htail]; exact ih (hcons b)
    rw [h1 true, h1 false, hstep true, hstep false, setLIntegral_one, setLIntegral_one]; ring
private theorem setLIntegral_natCast_add_shift (ρ : Measure Bool)
    {k : ℕ} {A : Set (ℕ → Bool)} (hA : ∀ u v, (∀ i < k, u i = v i) → (u ∈ A ↔ v ∈ A))
    {g f : (ℕ → Bool) → ℕ∞} (hg : ∀ u ∈ A, g u = k + f (fun i => u (k + i))) :
    ∫⁻ u in A, (g u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      ((k : ℝ≥0∞) + ∫⁻ v, (f v : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ)) *
        Measure.infinitePi (fun _ : ℕ => ρ) A := by
  have hc : ∀ u ∈ A, (g u : ℝ≥0∞) = (k : ℝ≥0∞) + (f (fun i => u (k + i)) : ℝ≥0∞) := fun u hu => by
    simpa only [ENat.toENNReal_add, ENat.toENNReal_coe] using congrArg ENat.toENNReal (hg u hu)
  rw [setLIntegral_congr_fun (measurableSet_of_prefix hA) hc, lintegral_add_left measurable_const,
    setLIntegral_const, setLIntegral_shift_eq_mul ρ hA fun v => (f v : ℝ≥0∞)]
  ring

/-! ### Expected exit time from a finite interval -/

private theorem leastENatBound_eq_one_add_of_not_zero {P : ℕ → Prop} (h0 : ¬ P 0) :
    TauCeti.leastENatBound P = 1 + TauCeti.leastENatBound (fun t => P (t + 1)) := by
  classical
  by_cases hex : ∃ t, P (t + 1)
  · have hex' : ∃ s, P s := ⟨hex.choose + 1, hex.choose_spec⟩
    rw [TauCeti.leastENatBound_eq_find hex', TauCeti.leastENatBound_eq_find hex,
      Nat.find_comp_succ hex' hex h0, Nat.cast_add, Nat.cast_one, add_comm]
  · have hall : ∀ s, ¬ P s := fun s => by
      cases s with | zero => exact h0 | succ m => exact (not_exists.1 hex) m
    rw [TauCeti.leastENatBound_eq_top_iff.2 hall,
      TauCeti.leastENatBound_eq_top_iff.2 (not_exists.1 hex), add_top]

private theorem exitTime_zero_left (b : ℕ) (u : ℕ → Bool) : exitTime 0 b u = 0 :=
  TauCeti.leastENatBound_eq_zero_iff.2 (Or.inl (by simp))
private theorem exitTime_zero_right (a : ℕ) (u : ℕ → Bool) : exitTime a 0 u = 0 :=
  TauCeti.leastENatBound_eq_zero_iff.2 (Or.inr (by simp))
private theorem exitTime_succ_succ_of_true (a b : ℕ) {u : ℕ → Bool} (h0 : u 0 = true) :
    exitTime (a + 1) (b + 1) u = 1 + exitTime a (b + 2) (fun i => u (i + 1)) := by
  have hnot0 : ¬ (((a + 1 : ℕ) : ℤ) ≤ stepSum u 0 ∨ stepSum u 0 ≤ -((b + 1 : ℕ) : ℤ)) := by
    simp; omega
  rw [exitTime, leastENatBound_eq_one_add_of_not_zero hnot0, exitTime]
  congr 1; refine congrArg TauCeti.leastENatBound (funext fun t => propext ?_)
  have hs : stepSum u (t + 1) = 1 + stepSum (fun i => u (i + 1)) t := by
    rw [add_comm t 1, stepSum_add, stepSum_succ, stepSum_zero, h0]; simp [add_comm]
  rw [hs]; omega
private theorem exitTime_succ_succ_of_false (a b : ℕ) {u : ℕ → Bool} (h0 : u 0 = false) :
    exitTime (a + 1) (b + 1) u = 1 + exitTime (a + 2) b (fun i => u (i + 1)) := by
  rw [← exitTime_flip, exitTime_succ_succ_of_true b a (by simp [flipCoins, h0]),
    show (fun i => flipCoins u (i + 1)) = flipCoins fun i => u (i + 1) from rfl, exitTime_flip]
private theorem measure_true_add_false (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    ρ {true} + ρ {false} = 1 := by
  rw [← measure_union (by simp) (measurableSet_singleton false),
    show ({true} : Set Bool) ∪ {false} = Set.univ by ext b; cases b <;> simp, measure_univ]

private theorem lintegral_enat_split_first (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    {g f₁ f₀ : (ℕ → Bool) → ℕ∞}
    (ht : ∀ u, u 0 = true → g u = 1 + f₁ (fun i => u (i + 1)))
    (hf : ∀ u, u 0 = false → g u = 1 + f₀ (fun i => u (i + 1))) :
    ∫⁻ u, (g u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      1 + ρ {true} * ∫⁻ u, (f₁ u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) +
        ρ {false} * ∫⁻ u, (f₀ u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) := by
  have htail (b : Bool) (v : ℕ → Bool) :
      (fun i => (prefixSplitEquiv 1).symm (fun _ => b, v) (i + 1)) = v :=
    funext fun i => by simp [prefixSplitEquiv_symm_apply]
  have h1 (v : ℕ → Bool) :
      (g ((prefixSplitEquiv 1).symm (fun _ => true, v)) : ℝ≥0∞) = 1 + (f₁ v : ℝ≥0∞) := by
    simpa [htail] using congrArg ENat.toENNReal
      (ht ((prefixSplitEquiv 1).symm (fun _ => true, v)) (by simp))
  have h0 (v : ℕ → Bool) :
      (g ((prefixSplitEquiv 1).symm (fun _ => false, v)) : ℝ≥0∞) = 1 + (f₀ v : ℝ≥0∞) := by
    simpa [htail] using congrArg ENat.toENNReal
      (hf ((prefixSplitEquiv 1).symm (fun _ => false, v)) (by simp))
  rw [lintegral_infinitePi_bool ρ]
  simp_rw [h1, h0, lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
  calc _ = (ρ {true} + ρ {false}) +
        ρ {true} * ∫⁻ v, (f₁ v : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) +
        ρ {false} * ∫⁻ v, (f₀ v : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) := by ring
    _ = _ := by rw [measure_true_add_false ρ]

private theorem lintegral_exitTime_succ_succ (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (a b : ℕ) :
    ∫⁻ u, (exitTime (a + 1) (b + 1) u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      1 + ρ {true} * ∫⁻ u, (exitTime a (b + 2) u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) +
        ρ {false} * ∫⁻ u, (exitTime (a + 2) b u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) :=
  lintegral_enat_split_first ρ
    (fun _ h => exitTime_succ_succ_of_true a b h) (fun _ h => exitTime_succ_succ_of_false a b h)
private def noAllTrue (N : ℕ) : ℕ → Set (ℕ → Bool)
  | 0 => Set.univ
  | m + 1 => {u | ¬ ∀ k < N, u k = true} ∩ (fun u i => u (N + i)) ⁻¹' noAllTrue N m
private theorem mem_noAllTrue_iff (N m : ℕ) (u : ℕ → Bool) :
    u ∈ noAllTrue N m ↔ ∀ j < m, ¬ ∀ k < N, u (j * N + k) = true := by
  induction m generalizing u with
  | zero => simp [noAllTrue]
  | succ m ih =>
    simp only [noAllTrue, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, ih]
    refine ⟨fun ⟨h0, htail⟩ j hj => ?_, fun h => ⟨by simpa using h 0 (Nat.zero_lt_succ m), ?_⟩⟩
    · cases j with
      | zero => simpa using h0
      | succ j =>
        exact fun hall => htail j (Nat.lt_of_succ_lt_succ hj) fun k hk => by
          simpa only [show N + (j * N + k) = (j + 1) * N + k by ring] using hall k hk
    · exact fun j hj hall => h (j + 1) (Nat.succ_lt_succ hj) fun k hk => by
        simpa only [show (j + 1) * N + k = N + (j * N + k) by ring] using hall k hk
private theorem measure_noAllTrue (ρ : Measure Bool) [IsProbabilityMeasure ρ] (N m : ℕ) :
    Measure.infinitePi (fun _ : ℕ => ρ) (noAllTrue N m) = (1 - (ρ {true}) ^ N) ^ m := by
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
  set S : Set (ℕ → Bool) := {u | ∀ k < N, u k = true}
  have hall : μ S = (ρ {true}) ^ N := by
    rw [show S = ((range N : Finset ℕ) : Set ℕ).pi fun _ => {true} by ext u; simp [S, Set.mem_pi],
      TauCeti.infinitePi_pi', prod_const, card_range]
  have hcompl : μ {u | ¬ ∀ k < N, u k = true} = 1 - (ρ {true}) ^ N := by
    rw [← hall, ← prob_compl_eq_one_sub (measurableSet_of_prefix (k := N) fun _ _ huv =>
      forall₂_congr fun k hk => by rw [huv k hk])]; rfl
  have hdep : ∀ u v : ℕ → Bool, (∀ k < N, u k = v k) →
      (u ∈ {u | ¬ ∀ k < N, u k = true} ↔ v ∈ {u | ¬ ∀ k < N, u k = true}) :=
    fun _ _ huv => not_congr (forall₂_congr fun k hk => by rw [huv k hk])
  induction m with
  | zero => simp [noAllTrue, μ]
  | succ m ih =>
    rw [noAllTrue, TauCeti.infinitePi_inter_preimage_shift_eq_mul hdep, hcompl, ih, pow_succ']
private theorem lt_exitTime_subset_noAllTrue (a b m : ℕ) :
    {u | ((m * (a + b) : ℕ) : ℕ∞) < exitTime a b u} ⊆ noAllTrue (a + b) m := by
  intro u hu; rw [mem_noAllTrue_iff]; intro j hj hall
  have hnot {s : ℕ} (hs : s ≤ m * (a + b)) :
      ¬ ((a : ℤ) ≤ stepSum u s ∨ stepSum u s ≤ -(b : ℤ)) :=
    fun h => not_le_of_gt hu ((TauCeti.leastENatBound_le h).trans (ENat.natCast_le_natCast.2 hs))
  have h1 := hnot (Nat.mul_le_mul_right _ hj.le)
  have h2 : ¬ ((a : ℤ) ≤ stepSum u ((j + 1) * (a + b)) ∨
      stepSum u ((j + 1) * (a + b)) ≤ -(b : ℤ)) := hnot (Nat.mul_le_mul_right _ hj)
  have hstep : stepSum u ((j + 1) * (a + b)) = stepSum u (j * (a + b)) + (a + b : ℕ) := by
    rw [show (j + 1) * (a + b) = j * (a + b) + (a + b) by ring, stepSum_add]
    have hsum : stepSum (fun i => u (j * (a + b) + i)) (a + b) = (a + b : ℕ) :=
      (sum_congr rfl (g := fun _ => (1 : ℤ)) fun k hk => by
        simp [hall k (mem_range.1 hk)]).trans (by simp)
    rw [hsum]
  omega

private theorem lintegral_exitTime_le (ρ : Measure Bool) (a b : ℕ) :
    ∫⁻ u, (exitTime a b u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) ≤
      ((a + b : ℕ) : ℝ≥0∞) * ((ρ {true}) ^ (a + b))⁻¹ := by
  by_cases hρ : IsProbabilityMeasure ρ
  · set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
    by_cases hN : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; simp [exitTime_zero_left]
    set N := a + b; have : NeZero N := ⟨hN⟩; set q : ℝ≥0∞ := 1 - (ρ {true}) ^ N
    have h1q : 1 - q = (ρ {true}) ^ N :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (pow_le_one₀ zero_le prob_le_one)
    rw [← h1q]; refine (lintegral_enat_le_tsum μ (exitTime a b)).trans ?_
    rw [← (Nat.divModEquiv N).symm.tsum_eq]; simp only [Nat.divModEquiv_symm_apply]
    rw [tsum_prod (f := fun (m : ℕ) (r : Fin N) =>
        μ {u | ((m * N + r.val : ℕ) : ℕ∞) < exitTime a b u}),
      ← ENNReal.tsum_geometric q, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m => (tsum_le_tsum fun r => measure_mono fun u hu =>
      lt_exitTime_subset_noAllTrue a b m
        ((ENat.natCast_le_natCast.2 (Nat.le_add_right _ _)).trans_lt hu)).trans_eq ?_
    rw [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, measure_noAllTrue ρ N m]
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ => ρ) fun h => hρ (h 0)]
private theorem lintegral_exitTime_ne_top (ρ : Measure Bool) (a b : ℕ) :
    ∫⁻ u, (exitTime a b u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) ≠ ⊤ := by
  by_cases hρ : IsProbabilityMeasure ρ
  · by_cases hp : ρ {true} ≠ 0
    · exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (pow_ne_zero _ hp)))
        (lintegral_exitTime_le ρ a b)
    push Not at hp
    have hf : ρ {false} ≠ 0 := fun hf0 => by
      have := measure_true_add_false ρ; simp [hp, hf0] at this
    have hp' : (ρ.map Bool.not) {true} ≠ 0 := by
      rwa [Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
        show Bool.not ⁻¹' {true} = {false} by ext b; cases b <;> simp]
    rw [show ∫⁻ u, (exitTime a b u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
        ∫⁻ u, (exitTime b a u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ.map Bool.not) by
      let e := MeasurableEquiv.piCongrRight fun _ : ℕ =>
        MeasurableEquiv.ofInvolutive Bool.not Bool.not_not Measurable.of_discrete
      rw [← Measure.infinitePi_map_pi (fun _ : ℕ => ρ) (fun _ => Measurable.of_discrete),
        show (fun (x : ℕ → Bool) i => !x i) = e from rfl, e.measurableEmbedding.lintegral_map]
      simp_rw [show ∀ u, e u = flipCoins u from fun _ => rfl, exitTime_flip]]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (pow_ne_zero _ hp')))
      (lintegral_exitTime_le (ρ.map Bool.not) b a)
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ => ρ) fun h => hρ (h 0)]
private theorem discrete_poisson_eq {N : ℕ} {f : ℕ → ℝ} (h0 : f 0 = 0) (hN : f N = 0)
    (hrec : ∀ k, 1 ≤ k → k < N → 2 * f k = 2 + f (k - 1) + f (k + 1)) :
    ∀ k ≤ N, f k = (k : ℝ) * ((N - k : ℕ) : ℝ) := by
  let g (k : ℕ) : ℝ := f k - (k : ℝ) * ((N - k : ℕ) : ℝ)
  have hg : ∀ k ≤ N, g k = (k : ℝ) * g 1 := fun k => by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => simp [g, h0]
      | 1 => simp [g]
      | m + 2 =>
        have hstep := hrec (m + 1) (by omega) (by omega); simp only [Nat.add_sub_cancel] at hstep
        have hm1 : g (m + 1) = ((m + 1 : ℕ) : ℝ) * g 1 := ih (m + 1) (by omega) (by omega)
        have hm0 : g m = (m : ℝ) * g 1 := ih m (by omega) (by omega)
        dsimp only [g] at hm1 hm0 ⊢
        rw [Nat.cast_sub (by omega : m ≤ N)] at hm0
        rw [Nat.cast_sub (by omega : m + 1 ≤ N)] at hm1
        rw [Nat.cast_sub hk]; push_cast at hm0 hm1 ⊢; linarith
  intro k hk
  cases N with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp [h0]
  | succ M =>
    have hg1 : g 1 = 0 :=
      (mul_eq_zero.1 ((hg (M + 1) le_rfl).symm.trans (by simp [g, hN]))).resolve_left
        (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))
    have hgk : g k = 0 := by rw [hg k hk, hg1, mul_zero]
    dsimp only [g] at hgk; linarith
private noncomputable abbrev fairCoin : Measure Bool := Measure.uniformOfFinset Finset.univ
private theorem lintegral_exitTime_fairCoin (a b : ℕ) :
    ∫⁻ u, (exitTime a b u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) =
      (a * b : ℝ≥0∞) := by
  have hcoin (x : Bool) : fairCoin {x} = (2 : ℝ≥0∞)⁻¹ := by
    rw [fairCoin, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ x)]; simp
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin
  set N := a + b
  let E (k : ℕ) : ℝ≥0∞ := ∫⁻ u, (exitTime k (N - k) u : ℝ≥0∞) ∂μ
  have hfin (k : ℕ) : E k ≠ ⊤ := lintegral_exitTime_ne_top fairCoin k (N - k)
  let f (k : ℕ) : ℝ := (E k).toReal
  have hfrec : ∀ k, 1 ≤ k → k < N → 2 * f k = 2 + f (k - 1) + f (k + 1) := by
    intro k hk1 hkN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    obtain ⟨m, hm⟩ : ∃ m, N - (j + 1) = m + 1 := ⟨N - (j + 2), by omega⟩
    have hrec := lintegral_exitTime_succ_succ fairCoin j m
    rw [hcoin true, hcoin false] at hrec
    have hreal := congrArg ENNReal.toReal (show 2 * E (j + 1) = 2 + E j + E (j + 2) by
      dsimp only [E, μ]
      rw [hm, show N - j = m + 2 by omega, show N - (j + 2) = m by omega, hrec]
      simp only [mul_add, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul, mul_one])
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨by norm_num, hfin j⟩)
      (hfin (j + 2)), ENNReal.toReal_add (by norm_num) (hfin j)] at hreal
    simpa [f] using hreal
  have hfa := discrete_poisson_eq (by simp [f, E, exitTime_zero_left])
    (by simp [f, E, exitTime_zero_right]) hfrec a (Nat.le_add_right a b)
  simpa [E, N] using (show E a = (a * b : ℝ≥0∞) by
    rw [← ENNReal.ofReal_toReal (hfin a), show (E a).toReal = f a from rfl, hfa,
      Nat.add_sub_cancel_left, ENNReal.ofReal_mul (Nat.cast_nonneg a), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast])

/-! ### Expected hitting time of the range -/

private theorem eq_add_of_le_iff {k : ℕ} {a b : ℕ∞} (hka : (k : ℕ∞) ≤ a)
    (hiff : ∀ j : ℕ, a ≤ (k : ℕ∞) + j ↔ b ≤ j) : a = (k : ℕ∞) + b := by
  refine eq_of_forall_ge_iff fun c => ?_
  cases c using ENat.recTopCoe with
  | top => simp
  | coe m =>
    by_cases hkm : k ≤ m
    · rw [show (m : ℕ∞) = (k : ℕ∞) + ((m - k : ℕ) : ℕ∞) by
          rw [← Nat.cast_add, Nat.add_sub_of_le hkm],
        hiff (m - k)]
      cases b using ENat.recTopCoe with
      | top => simp
      | coe b => rw [← Nat.cast_add]; norm_cast; omega
    · exact iff_of_false (fun h => hkm (ENat.natCast_le_natCast.1 (hka.trans h)))
        (fun h => hkm (ENat.natCast_le_natCast.1 (le_self_add.trans h)))
private theorem stepRange_and_extreme_of_rangeHitTime_eq {r k : ℕ} {u : ℕ → Bool}
    (hk : rangeHitTime r u = k) :
    stepRange u k = r ∧
      (stepSum u k = partialSups (stepSum u) k ∨
        stepSum (flipCoins u) k = partialSups (stepSum (flipCoins u)) k) := by
  obtain ⟨hge, hmin⟩ := TauCeti.leastENatBound_eq_natCast_iff.1 hk
  cases k with
  | zero => rw [stepRange_zero] at hge ⊢; exact ⟨by omega, Or.inl (by simp)⟩
  | succ m =>
    have hlt : stepRange u m < r := not_le.1 (hmin m (Nat.lt_succ_self m))
    have hstep := stepRange_succ_le u m
    refine ⟨by omega, ?_⟩
    have h1 : stepSum u m ≤ partialSups (stepSum u) m := le_partialSups _ m
    have h2 : stepSum (flipCoins u) m ≤ partialSups (stepSum (flipCoins u)) m := le_partialSups _ m
    have hS := stepSum_succ u m; have hF := stepSum_flip u m; have hF1 := stepSum_flip u (m + 1)
    have hM := partialSups_add_one (stepSum u) m
    have hm := partialSups_add_one (stepSum (flipCoins u)) m
    have hRm := stepRange_eq_partialSups_add_flip u m
    have hRm1 := stepRange_eq_partialSups_add_flip u (m + 1)
    cases hu : u m <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hS <;> omega
private theorem rangeHitTime_succ_of_eq_max {r k : ℕ} {u : ℕ → Bool}
    (hk : rangeHitTime r u = k) (hmax : stepSum u k = partialSups (stepSum u) k) :
    rangeHitTime (r + 1) u = k + exitTime 1 (r + 1) (fun i => u (k + i)) := by
  have hreq : stepRange u k = r := (stepRange_and_extreme_of_rangeHitTime_eq hk).left
  have hle : (k : ℕ∞) ≤ rangeHitTime (r + 1) u :=
    hk ▸ TauCeti.leastENatBound_antitone fun _ ht => by omega
  refine eq_add_of_le_iff hle fun j => ?_
  rw [← Nat.cast_add, rangeHitTime, TauCeti.leastENatBound_le_iff_of_monotone
      (fun _ _ hst h => h.trans (monotone_stepRange u hst)),
    exitTime, TauCeti.leastENatBound_le_iff]
  have hR := stepRange_eq_partialSups_add_flip u (k + j)
  have hRk := stepRange_eq_partialSups_add_flip u k
  have hMadd := partialSups_stepSum_add u k j
  have hmadd := partialSups_stepSum_add (flipCoins u) k j
  have hF := stepSum_flip u k
  have hM0 : 0 ≤ partialSups (stepSum fun i => u (k + i)) j := by
    simpa [stepSum_zero] using le_partialSups_of_le (stepSum fun i => u (k + i)) (Nat.zero_le j)
  have hfeq : (fun i => flipCoins u (k + i)) = flipCoins (fun i => u (k + i)) := rfl
  refine ⟨fun hge => ?_, fun ⟨i, hij, h⟩ => ?_⟩
  · have hor : (1 : ℤ) ≤ partialSups (stepSum fun i => u (k + i)) j ∨
        ((r + 1 : ℕ) : ℤ) ≤ partialSups (stepSum fun i => flipCoins u (k + i)) j := by omega
    rcases hor with h1 | h2
    · obtain ⟨i, hi, heq⟩ := exists_partialSups_eq (stepSum fun i => u (k + i)) j
      exact ⟨i, hi, Or.inl (heq ▸ h1)⟩
    · obtain ⟨i, hi, heq⟩ := exists_partialSups_eq (stepSum fun i => flipCoins u (k + i)) j
      have hfi := stepSum_flip (fun i => u (k + i)) i
      rw [← hfeq] at hfi
      exact ⟨i, hi, Or.inr (by omega)⟩
  · rcases h with h1 | h2
    · have := le_partialSups_of_le (stepSum fun i => u (k + i)) hij; omega
    · have hfi := stepSum_flip (fun i => u (k + i)) i
      have := le_partialSups_of_le (stepSum fun i => flipCoins u (k + i)) hij
      rw [← hfeq] at hfi; omega

private theorem rangeHitTime_succ_of_eq_min {r k : ℕ} {u : ℕ → Bool}
    (hk : rangeHitTime r u = k)
    (hmin : stepSum (flipCoins u) k = partialSups (stepSum (flipCoins u)) k) :
    rangeHitTime (r + 1) u = k + exitTime (r + 1) 1 (fun i => u (k + i)) := by
  rw [← rangeHitTime_flip, rangeHitTime_succ_of_eq_max (by rwa [rangeHitTime_flip]) hmin,
    show (fun i => flipCoins u (k + i)) = flipCoins fun i => u (k + i) from rfl, exitTime_flip]
private theorem rangeHitTime_eq_natCast_congr {r k : ℕ} {u v : ℕ → Bool}
    (h : ∀ i < k, u i = v i) : rangeHitTime r u = k ↔ rangeHitTime r v = k := by
  simp only [rangeHitTime, TauCeti.leastENatBound_eq_natCast_iff]
  rw [stepRange_congr h]
  exact and_congr_right fun _ => forall₂_congr fun s hs => by
    rw [stepRange_congr fun i hi => h i (hi.trans hs)]
private theorem setLIntegral_rangeHitTime_succ_eq (r k : ℕ) :
    ∫⁻ u in {u | rangeHitTime r u = k}, (rangeHitTime (r + 1) u : ℝ≥0∞) ∂
        Measure.infinitePi (fun _ : ℕ => fairCoin) =
      ((k : ℝ≥0∞) + (r + 1 : ℝ≥0∞)) *
        Measure.infinitePi (fun _ : ℕ => fairCoin) {u | rangeHitTime r u = k} := by
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin
  set A : Set (ℕ → Bool) := {u | rangeHitTime r u = k ∧ stepSum u k = partialSups (stepSum u) k}
  set B : Set (ℕ → Bool) := {u | rangeHitTime r u = k ∧ stepSum u k ≠ partialSups (stepSum u) k}
  have hAdep : ∀ u v, (∀ i < k, u i = v i) → (u ∈ A ↔ v ∈ A) := fun _ _ h => by
    simp only [A, Set.mem_ofPred_eq, rangeHitTime_eq_natCast_congr h, stepSum_congr h,
      partialSups_stepSum_congr h]
  have hBdep : ∀ u v, (∀ i < k, u i = v i) → (u ∈ B ↔ v ∈ B) := fun _ _ h => by
    simp only [B, Set.mem_ofPred_eq, rangeHitTime_eq_natCast_congr h, stepSum_congr h,
      partialSups_stepSum_congr h]
  have hIA : ∫⁻ u in A, (rangeHitTime (r + 1) u : ℝ≥0∞) ∂μ = ((k : ℝ≥0∞) + (r + 1)) * μ A := by
    rw [setLIntegral_natCast_add_shift fairCoin hAdep
      (fun _ ⟨h1, h2⟩ => rangeHitTime_succ_of_eq_max h1 h2), lintegral_exitTime_fairCoin 1 (r + 1)]
    push_cast; ring
  have hIB : ∫⁻ u in B, (rangeHitTime (r + 1) u : ℝ≥0∞) ∂μ = ((k : ℝ≥0∞) + (r + 1)) * μ B := by
    rw [setLIntegral_natCast_add_shift fairCoin hBdep
      (fun _ ⟨h1, h2⟩ => rangeHitTime_succ_of_eq_min h1
        ((stepRange_and_extreme_of_rangeHitTime_eq h1).right.resolve_left h2)),
      lintegral_exitTime_fairCoin (r + 1) 1]
    push_cast; ring
  have hBm : MeasurableSet B := measurableSet_of_prefix hBdep
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨_, h2⟩ => h2 h1
  rw [show {u | rangeHitTime r u = k} = A ∪ B by
      ext u; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]; tauto,
    lintegral_union hBm hdisj, hIA, hIB, measure_union hdisj hBm, mul_add]
private theorem rangeHitTime_le_exitTime (r : ℕ) (u : ℕ → Bool) :
    rangeHitTime r u ≤ exitTime r r u :=
  TauCeti.leastENatBound_antitone fun t ht => by
    have hR := stepRange_eq_partialSups_add_flip u t
    have h0 (v : ℕ → Bool) : 0 ≤ partialSups (stepSum v) t := by
      simpa using le_partialSups_of_le (stepSum v) t.zero_le
    have hM0 := h0 u; have hm0 := h0 (flipCoins u)
    have hS : stepSum u t ≤ partialSups (stepSum u) t := le_partialSups _ t
    have hF : stepSum (flipCoins u) t ≤ partialSups (stepSum (flipCoins u)) t := le_partialSups _ t
    rw [stepSum_flip] at hF; omega
private theorem lintegral_rangeHitTime_succ (r : ℕ) :
    ∫⁻ u, (rangeHitTime (r + 1) u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) =
      ∫⁻ u, (rangeHitTime r u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) +
        (r + 1 : ℝ≥0∞) := by
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin
  have hfin : ∫⁻ u, (rangeHitTime r u : ℝ≥0∞) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (lintegral_exitTime_ne_top fairCoin r r)
      (lintegral_mono fun u => ENat.toENNReal_mono (rangeHitTime_le_exitTime r u))
  let S (k : ℕ) : Set (ℕ → Bool) := {u | rangeHitTime r u = k}
  have hSm (k : ℕ) : MeasurableSet (S k) :=
    measurable_rangeHitTime r (measurableSet_singleton (k : ℕ∞))
  have hdisj : Pairwise (Disjoint on S) := fun _ _ hij =>
    Set.disjoint_left.2 fun _ hi hj => hij (ENat.natCast_inj.1 (hi.symm.trans hj))
  have hcompl : μ (⋃ k : ℕ, S k)ᶜ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    refine (ae_lt_top ((Measurable.of_discrete (f := ENat.toENNReal)).comp
      (measurable_rangeHitTime r)) hfin).mono fun u hu hmem => ?_
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 fun (h : rangeHitTime r u = ⊤) => by simp [h] at hu
    exact hmem (Set.mem_iUnion.2 ⟨k, hk.symm⟩)
  have hsum_prob : ∑' k : ℕ, μ (S k) = 1 := by
    rw [← measure_iUnion hdisj hSm]
    have hadd := measure_add_measure_compl (MeasurableSet.iUnion hSm) (μ := μ)
    rwa [hcompl, add_zero, measure_univ] at hadd
  have hsum_r : ∫⁻ u, (rangeHitTime r u : ℝ≥0∞) ∂μ = ∑' k : ℕ, (k : ℝ≥0∞) * μ (S k) := by
    rw [← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.2 hcompl), lintegral_iUnion hSm hdisj]
    exact tsum_congr fun k => by
      rw [setLIntegral_congr_fun (hSm k) (fun _ hu => by rw [hu, ENat.toENNReal_coe]),
        setLIntegral_const]
  rw [← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.2 hcompl), lintegral_iUnion hSm hdisj]
  dsimp only [S, μ]
  rw [tsum_congr fun k => (setLIntegral_rangeHitTime_succ_eq r k).trans (add_mul _ _ _),
    tsum_add, ENNReal.tsum_mul_left, hsum_r, hsum_prob, mul_one]
private theorem lintegral_rangeHitTime_fairCoin (n : ℕ) :
    ∫⁻ u, (rangeHitTime n u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) =
      (n * (n + 1) / 2 : ℝ≥0∞) := by
  induction n with
  | zero =>
    have h0 : ∀ u, rangeHitTime 0 u = 0 := fun u => TauCeti.leastENatBound_eq_zero_iff.2 (by simp)
    simp [h0]
  | succ n ih =>
    rw [lintegral_rangeHitTime_succ n, ih]
    have hhalf : ((n : ℝ≥0∞) + 1) = 2 * (n + 1) / 2 := by
      rw [mul_comm, mul_div_assoc, ENNReal.div_self (by norm_num) (by norm_num), mul_one]
    conv_lhs => arg 2; rw [hhalf]
    rw [← ENNReal.add_div]; congr 1; push_cast; ring

/-! ### Exact mean coalescence times for fair coin flips -/

/-- **Mean forward coalescence time of the walk on a path.** For independent fair coin flips, the
expected forward coalescence time of `pathUpdate n` on `{0, 1, …, n}` is `n (n + 1) / 2`. -/
theorem lintegral_forwardCoalescenceTime_pathUpdate {Ω : Type*} (n : ℕ) [MeasurableSpace Ω]
    {U : ℕ → Ω → Bool} {P : Measure Ω} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (Measure.uniformOfFinset Finset.univ) P) :
    ∫⁻ ω, (forwardCoalescenceTime (pathUpdate n) (fun i => U i ω) : ℝ≥0∞) ∂P =
      (n * (n + 1) / 2 : ℝ≥0∞) := by
  have := hindep.isProbabilityMeasure
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hmeas : Measurable fun u : ℕ → Bool => (forwardCoalescenceTime (pathUpdate n) u : ℝ≥0∞) :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp
      (measurable_forwardCoalescenceTime Measurable.of_discrete)
  rw [← lintegral_map' hmeas.aemeasurable hU, (hindep.hasLaw_infinitePi hlaw hU).map_eq]
  simp_rw [forwardCoalescenceTime_pathUpdate, ← TauCeti.leastENatBound_eq_iInf]
  exact lintegral_rangeHitTime_fairCoin n

/-- **Mean backward coalescence time of the walk on a path.** For independent fair coin flips, the
expected backward coalescence time of `pathUpdate n` on `{0, 1, …, n}` is `n (n + 1) / 2`. -/
theorem lintegral_backwardCoalescenceTime_pathUpdate {Ω : Type*} (n : ℕ) [MeasurableSpace Ω]
    {U : ℕ → Ω → Bool} {P : Measure Ω} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (Measure.uniformOfFinset Finset.univ) P) :
    ∫⁻ ω, (backwardCoalescenceTime (pathUpdate n) (fun i => U i ω) : ℝ≥0∞) ∂P =
      (n * (n + 1) / 2 : ℝ≥0∞) := by
  simp_rw [backwardCoalescenceTime_pathUpdate_eq_forward]
  exact lintegral_forwardCoalescenceTime_pathUpdate n hindep hlaw

/-! ### Checks and hypothesis sharpness -/

/-- Degenerate path (`n = 0`): one state, coalescence time `0`, and `0 * 1 / 2 = 0`. -/
example (u : ℕ → Bool) :
    forwardCoalescenceTime (pathUpdate 0) u = 0 ∧
      ((0 : ℕ) * ((0 : ℕ) + 1) / 2 : ℝ≥0∞) = 0 :=
  ⟨forwardCoalescenceTime_eq_zero_iff.2 ⟨fun a b => by omega⟩, by simp⟩

/-- On `{0, 1, 2}` with flips starting `true, true`: `stepRange u 2 = 2`, `G_2` sends every state
to `2`, and the forward coalescence time is `2`. -/
example :
    let u : ℕ → Bool := fun _ => true
    stepRange u 2 = 2 ∧
      (∀ x : Fin 3, forwardMap (pathUpdate 2) u 2 x = 2) ∧
      forwardCoalescenceTime (pathUpdate 2) u = 2 := by
  intro u
  have hG : ∀ x : Fin 3, forwardMap (pathUpdate 2) u 2 x = 2 := fun x => by
    fin_cases x <;> simp [u, pathUpdate]
  refine ⟨by decide, hG, ?_⟩
  change forwardCoalescenceTime (pathUpdate 2) u = ((2 : ℕ) : ℕ∞)
  rw [forwardCoalescenceTime_eq_natCast_iff]
  refine ⟨fun x y => by rw [hG x, hG y], fun s hs h => ?_⟩
  have h02 := h 0 2
  interval_cases s <;> simp [u, pathUpdate] at h02

/-- On `{0, 1, 2}` with flips starting `true, false`: `stepRange u 2 = 1` and `G_2` sends
`0, 1, 2` to `0, 1, 1` (not constant). -/
example :
    let u : ℕ → Bool := fun k => decide (k = 0)
    stepRange u 2 = 1 ∧
      forwardMap (pathUpdate 2) u 2 0 = 0 ∧
      forwardMap (pathUpdate 2) u 2 1 = 1 ∧
      forwardMap (pathUpdate 2) u 2 2 = 1 := by
  intro u
  exact ⟨by decide, by simp [u, pathUpdate], by simp [u, pathUpdate], by simp [u, pathUpdate]⟩

private theorem rangeHitTime_one_eq_one (u : ℕ → Bool) : rangeHitTime 1 u = 1 := by
  change rangeHitTime 1 u = ((1 : ℕ) : ℕ∞)
  rw [rangeHitTime, TauCeti.leastENatBound_eq_natCast_iff]
  refine ⟨?_, fun s hs => by obtain rfl : s = 0 := Nat.lt_one_iff.1 hs; simp⟩
  rw [stepRange_congr (u := u) (v := fun _ => u 0) fun _ hi => congrArg u (Nat.lt_one_iff.1 hi)]
  cases u 0 <;> decide
private theorem lintegral_rangeHitTime_two_one_third (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (ht : ρ {true} = 1 / 3) :
    ∫⁻ u, (rangeHitTime 2 u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) = 20 / 7 := by
  have hf : ρ {false} = 2 / 3 := by
    rw [← ENNReal.add_right_inj (a := ρ {true}) (measure_ne_top ρ _),
      measure_true_add_false ρ, ht, ← ENNReal.add_div]
    norm_num; exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
  set E1 : ℝ≥0∞ := ∫⁻ u, (exitTime 1 2 u : ℝ≥0∞) ∂μ
  set E2 : ℝ≥0∞ := ∫⁻ u, (exitTime 2 1 u : ℝ≥0∞) ∂μ
  have hfin1 : E1 ≠ ⊤ := lintegral_exitTime_ne_top ρ 1 2
  have hfin2 : E2 ≠ ⊤ := lintegral_exitTime_ne_top ρ 2 1
  have hr1 : E1.toReal = 1 + (2 / 3) * E2.toReal := by
    have h' := congrArg ENNReal.toReal (show E1 = 1 + (2 / 3 : ℝ≥0∞) * E2 by
      simpa [E1, E2, μ, ht, hf, exitTime_zero_left] using lintegral_exitTime_succ_succ ρ 0 1)
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (by finiteness) hfin2),
      ENNReal.toReal_mul, ENNReal.toReal_div] at h'; norm_num at h'; exact h'
  have hr2 : E2.toReal = 1 + (1 / 3) * E1.toReal := by
    have h' := congrArg ENNReal.toReal (show E2 = 1 + (1 / 3 : ℝ≥0∞) * E1 by
      simpa [E1, E2, μ, ht, hf, exitTime_zero_right] using lintegral_exitTime_succ_succ ρ 1 0)
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (by finiteness) hfin1),
      ENNReal.toReal_mul, ENNReal.toReal_div] at h'; norm_num at h'; exact h'
  have hsplit := lintegral_enat_split_first ρ
    (fun u hu => by
      simpa only [Nat.cast_one, add_comm 1] using rangeHitTime_succ_of_eq_max
        (rangeHitTime_one_eq_one u) (by rw [show (1 : ℕ) = 0 + 1 from rfl, partialSups_add_one,
          partialSups_zero, stepSum_succ, stepSum_zero, hu]; decide))
    (fun u hu => by
      simpa only [Nat.cast_one, add_comm 1] using rangeHitTime_succ_of_eq_min
        (rangeHitTime_one_eq_one u) (by rw [show (1 : ℕ) = 0 + 1 from rfl, partialSups_add_one,
          partialSups_zero, stepSum_succ, stepSum_zero, flipCoins, hu]; decide))
  rw [hsplit, ht, hf]
  change 1 + (1 / 3 : ℝ≥0∞) * E1 + (2 / 3 : ℝ≥0∞) * E2 = 20 / 7
  rw [← ENNReal.ofReal_toReal (by finiteness : 1 + (1 / 3 : ℝ≥0∞) * E1 + (2 / 3 : ℝ≥0∞) * E2 ≠ ⊤),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_div, show E1.toReal = 15 / 7 by linarith,
    show E2.toReal = 12 / 7 by linarith]
  norm_num; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num

/-- Sharpness of fairness: for `n = 2` with i.i.d. biased coins (`P(true) = 1/3`, `P(false) = 2/3`),
the mean backward coalescence time is `20 / 7 ≠ 2 * (2 + 1) / 2 = 3`. -/
example :
    let ρ : Measure Bool :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac true + (2 / 3 : ℝ≥0∞) • Measure.dirac false
    let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
    ∫⁻ u, (backwardCoalescenceTime (pathUpdate 2) u : ℝ≥0∞) ∂μ = 20 / 7 ∧
      ∫⁻ u, (backwardCoalescenceTime (pathUpdate 2) u : ℝ≥0∞) ∂μ ≠
        ((2 : ℕ) * ((2 : ℕ) + 1) / 2 : ℝ≥0∞) := by
  intro ρ μ
  have : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hEq : ∫⁻ u, (backwardCoalescenceTime (pathUpdate 2) u : ℝ≥0∞) ∂μ = 20 / 7 := by
    simp_rw [backwardCoalescenceTime_pathUpdate_eq_forward, forwardCoalescenceTime_pathUpdate,
      ← TauCeti.leastENatBound_eq_iInf]
    exact lintegral_rangeHitTime_two_one_third ρ (by simp [ρ])
  refine ⟨hEq, fun h => ?_⟩
  have hr := congrArg ENNReal.toReal (hEq.symm.trans h)
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr; norm_num at hr

/-- Sharpness of independence: repeating a single fair coin (`U i ω = ω`) gives fair marginals
`HasLaw (U i) (Measure.uniformOfFinset Finset.univ) P`, yet for `n = 2` the mean backward
coalescence time is `2 ≠ 2 * (2 + 1) / 2 = 3`. -/
example :
    (∀ _ : ℕ, HasLaw (id : Bool → Bool) fairCoin fairCoin) ∧
      ∫⁻ b, (backwardCoalescenceTime (pathUpdate 2) (fun _ => b) : ℝ≥0∞) ∂fairCoin = 2 ∧
      ∫⁻ b, (backwardCoalescenceTime (pathUpdate 2) (fun _ => b) : ℝ≥0∞) ∂fairCoin ≠
        ((2 : ℕ) * ((2 : ℕ) + 1) / 2 : ℝ≥0∞) := by
  have hconst (b : Bool) : backwardCoalescenceTime (pathUpdate 2) (fun _ => b) = 2 := by
    change backwardCoalescenceTime (pathUpdate 2) (fun _ => b) = ((2 : ℕ) : ℕ∞)
    rw [backwardCoalescenceTime_eq_natCast_iff]
    refine ⟨fun x y => by cases b <;> fin_cases x <;> fin_cases y <;> simp [pathUpdate],
      fun s hs h => by have h02 := h 0 2; interval_cases s <;> cases b <;> simp [pathUpdate] at h02⟩
  have hint : ∫⁻ b, (backwardCoalescenceTime (pathUpdate 2) (fun _ => b) : ℝ≥0∞) ∂fairCoin = 2 := by
    simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]; norm_num
  refine ⟨fun _ => HasLaw.id, hint, fun h => ?_⟩
  have hr := congrArg ENNReal.toReal (hint.symm.trans h)
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr; norm_num at hr

end TauCeti.Probability
