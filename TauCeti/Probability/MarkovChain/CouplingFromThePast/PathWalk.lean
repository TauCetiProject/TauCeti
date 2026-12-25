/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.MeasurableSpace.LeastENatBound
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Monotone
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
`R_t` reaches `n`.

For independent fair coin flips, the backward and forward coalescence times have the same law. At
the first time `τ_r` that the range reaches `r`, the walk `S` sits at an endpoint of an interval of
width `r`, so reaching range `r + 1` takes the exit time of a fresh simple random walk from an
interval of width `r + 2` starting at distance `1` from one boundary. That expected exit time is
`r + 1`, so summing from `r = 0` to `n - 1` gives `E T = n (n + 1) / 2`.

## Main definitions

* `TauCeti.Probability.pathUpdate`: the monotone update of the reflecting walk on `Fin (n + 1)`.
* `TauCeti.Probability.stepSum`: the partial sums `S_s = ∑_{k < s} (±1)` of the coin flips.
* `TauCeti.Probability.stepRange`: the range `max_{s ≤ t} S_s - min_{s ≤ t} S_s` up to time `t`.

## Main statements

* `TauCeti.Probability.monotone_pathUpdate`: `pathUpdate n` is monotone for every coin value.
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
  (range (t + 1)).sup' nonempty_range_add_one (stepSum u) -
    (range (t + 1)).inf' nonempty_range_add_one (stepSum u)

private def stepMax (u : ℕ → Bool) (t : ℕ) : ℤ :=
  (range (t + 1)).sup' nonempty_range_add_one (stepSum u)

private def stepMin (u : ℕ → Bool) (t : ℕ) : ℤ :=
  (range (t + 1)).inf' nonempty_range_add_one (stepSum u)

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
private theorem stepMax_zero (u : ℕ → Bool) : stepMax u 0 = 0 := by simp [stepMax]
private theorem stepMin_zero (u : ℕ → Bool) : stepMin u 0 = 0 := by simp [stepMin]
private theorem stepMax_succ (u : ℕ → Bool) (t : ℕ) :
    stepMax u (t + 1) = max (stepMax u t) (stepSum u (t + 1)) := by
  rw [stepMax, stepMax, sup'_congr nonempty_range_add_one (range_add_one (n := t + 1))
    fun _ _ => rfl, sup'_insert nonempty_range_add_one, max_comm]
private theorem stepMin_succ (u : ℕ → Bool) (t : ℕ) :
    stepMin u (t + 1) = min (stepMin u t) (stepSum u (t + 1)) := by
  rw [stepMin, stepMin, inf'_congr nonempty_range_add_one (range_add_one (n := t + 1))
    fun _ _ => rfl, inf'_insert nonempty_range_add_one, min_comm]
private theorem stepMin_le_stepSum (u : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    stepMin u t ≤ stepSum u s :=
  inf'_le (stepSum u) (mem_range.2 (Nat.lt_succ_of_le hst))
private theorem stepSum_le_stepMax (u : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    stepSum u s ≤ stepMax u t :=
  le_sup' (stepSum u) (mem_range.2 (Nat.lt_succ_of_le hst))
private theorem stepMax_mono (u : ℕ → Bool) : Monotone (stepMax u) :=
  monotone_nat_of_le_succ fun t => by rw [stepMax_succ]; exact le_max_left _ _
private theorem stepMin_anti (u : ℕ → Bool) : Antitone (stepMin u) :=
  antitone_nat_of_succ_le fun t => by rw [stepMin_succ]; exact min_le_left _ _
private theorem stepMax_flip (u : ℕ → Bool) (t : ℕ) : stepMax (flipCoins u) t = -stepMin u t := by
  induction t with
  | zero => simp [stepMax_zero, stepMin_zero]
  | succ t ih => rw [stepMax_succ, stepMin_succ, ih, stepSum_flip]; omega
private theorem stepMin_flip (u : ℕ → Bool) (t : ℕ) : stepMin (flipCoins u) t = -stepMax u t := by
  have h := stepMax_flip (flipCoins u) t
  rw [show flipCoins (flipCoins u) = u from funext fun i => Bool.not_not (u i)] at h; omega
private theorem stepMax_congr {u v : ℕ → Bool} {t : ℕ} (h : ∀ i < t, u i = v i) :
    stepMax u t = stepMax v t :=
  sup'_congr nonempty_range_add_one rfl fun s hs =>
    stepSum_congr fun i hi => h i (by have := mem_range.1 hs; omega)

/-- The range at time `0` is `0`. -/
@[simp]
theorem stepRange_zero (u : ℕ → Bool) : stepRange u 0 = 0 := by simp [stepRange]

/-- The range is nondecreasing in time. -/
theorem stepRange_mono (u : ℕ → Bool) : Monotone (stepRange u) := fun _ _ hst =>
  sub_le_sub (stepMax_mono u hst) (stepMin_anti u hst)

private theorem stepRange_flip (u : ℕ → Bool) (t : ℕ) :
    stepRange (flipCoins u) t = stepRange u t := by
  change stepMax (flipCoins u) t - stepMin (flipCoins u) t = stepMax u t - stepMin u t
  rw [stepMax_flip, stepMin_flip]; omega
private theorem stepRange_congr {u v : ℕ → Bool} {t : ℕ} (h : ∀ i < t, u i = v i) :
    stepRange u t = stepRange v t := by
  change stepMax u t - stepMin u t = stepMax v t - stepMin v t
  have hmin : stepMin u t = stepMin v t := by
    have := stepMax_congr (u := flipCoins u) (v := flipCoins v) (t := t) fun i hi => by
      simp [flipCoins, h i hi]
    rw [stepMax_flip, stepMax_flip] at this; omega
  rw [stepMax_congr h, hmin]
private theorem stepRange_succ_le (u : ℕ → Bool) (t : ℕ) :
    stepRange u (t + 1) ≤ stepRange u t + 1 := by
  change stepMax u (t + 1) - stepMin u (t + 1) ≤ stepMax u t - stepMin u t + 1
  have h1 := stepMin_le_stepSum u (le_refl t)
  have h2 := stepSum_le_stepMax u (le_refl t)
  rw [stepMax_succ, stepMin_succ, stepSum_succ]
  cases u t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem stepMax_add (u : ℕ → Bool) (k j : ℕ) :
    stepMax u (k + j) = max (stepMax u k) (stepSum u k + stepMax (fun i => u (k + i)) j) := by
  refine le_antisymm ?_ (max_le (stepMax_mono u (Nat.le_add_right k j)) ?_)
  · refine sup'_le _ _ fun s hs => ?_
    have hskj : s ≤ k + j := Nat.lt_succ_iff.1 (mem_range.1 hs)
    by_cases hsk : s ≤ k
    · exact (stepSum_le_stepMax u hsk).trans (le_max_left _ _)
    · rw [show s = k + (s - k) by omega, stepSum_add]
      exact (add_le_add_right (stepSum_le_stepMax (fun i => u (k + i)) (by omega)) _).trans
        (le_max_right _ _)
  · obtain ⟨i, hi, heq⟩ := exists_mem_eq_sup' nonempty_range_add_one (stepSum fun i => u (k + i))
    rw [show stepMax (fun i => u (k + i)) j = stepSum (fun i => u (k + i)) i from heq,
      ← stepSum_add]
    exact stepSum_le_stepMax u (Nat.add_le_add_left (Nat.lt_succ_iff.1 (mem_range.1 hi)) k)

private theorem stepMin_add (u : ℕ → Bool) (k j : ℕ) :
    stepMin u (k + j) = min (stepMin u k) (stepSum u k + stepMin (fun i => u (k + i)) j) := by
  have h := stepMax_add (flipCoins u) k j
  rw [stepMax_flip, stepMax_flip, stepSum_flip,
    show (fun i => flipCoins u (k + i)) = flipCoins fun i => u (k + i) from rfl,
    stepMax_flip] at h; omega

/-! ### Deterministic forward coalescence time -/

/-- While the range up to time `t` is at most `n`, the bottom and top forward trajectories satisfy
`G_t ⊥ = S_t - min_{s ≤ t} S_s` and `G_t ⊤ = n + S_t - max_{s ≤ t} S_s`. -/
private theorem forwardMap_pathUpdate_bot_and_top (n : ℕ) (u : ℕ → Bool) (t : ℕ)
    (ht : stepRange u t ≤ n) :
    ((forwardMap (pathUpdate n) u t ⊥).val : ℤ) = stepSum u t - stepMin u t ∧
      ((forwardMap (pathUpdate n) u t ⊤).val : ℤ) = (n : ℤ) + stepSum u t - stepMax u t := by
  induction t with
  | zero => exact ⟨by simp [stepMin_zero]; rfl, by simp [Fin.top_eq_last, stepMax_zero]⟩
  | succ t ih =>
    obtain ⟨hbot, htop⟩ := ih ((stepRange_mono u (Nat.le_succ t)).trans ht)
    have hR : stepMax u (t + 1) - stepMin u (t + 1) ≤ n := ht
    have hS := stepSum_succ u t
    have hM := stepMax_succ u t
    have hm := stepMin_succ u t
    rw [forwardMap_succ, forwardMap_succ]
    cases hu : u t <;>
      simp only [hu, pathUpdate, Bool.false_eq_true, ↓reduceIte] at hS hM hm ⊢ <;> omega

private theorem exists_stepRange_eq_of_le (n : ℕ) (u : ℕ → Bool) {t : ℕ}
    (ht : (n : ℤ) ≤ stepRange u t) : ∃ s ≤ t, stepRange u s = n := by
  classical
  have hex : ∃ k, (n : ℤ) ≤ stepRange u k := ⟨t, ht⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ht, ?_⟩
  have hge := Nat.find_spec hex
  cases hk : Nat.find hex with
  | zero => rw [hk, stepRange_zero] at hge; rw [stepRange_zero]; omega
  | succ m =>
    have hlt : stepRange u m < n := not_le.1 (Nat.find_min hex (hk ▸ Nat.lt_succ_self m))
    have hstep := stepRange_succ_le u m
    rw [hk] at hge; omega

/-- The forward composition of `t` path updates is constant if and only if the range of the first
`t` partial sums is at least `n`. -/
theorem forall_forwardMap_pathUpdate_eq_iff (n : ℕ) (u : ℕ → Bool) (t : ℕ) :
    (∀ x y, forwardMap (pathUpdate n) u t x = forwardMap (pathUpdate n) u t y) ↔
      (n : ℤ) ≤ stepRange u t := by
  constructor
  · intro hconst
    by_contra hlt; push Not at hlt
    obtain ⟨hbot, htop⟩ := forwardMap_pathUpdate_bot_and_top n u t hlt.le
    have heq : ((forwardMap (pathUpdate n) u t ⊥).val : ℤ) =
        ((forwardMap (pathUpdate n) u t ⊤).val : ℤ) := by rw [hconst ⊥ ⊤]
    have hR : stepRange u t = stepMax u t - stepMin u t := rfl
    omega
  · intro hge
    obtain ⟨s, hst, hs⟩ := exists_stepRange_eq_of_le n u hge
    obtain ⟨hbot, htop⟩ := forwardMap_pathUpdate_bot_and_top n u s hs.le
    have hR : stepRange u s = stepMax u s - stepMin u s := rfl
    have heq : forwardMap (pathUpdate n) u s ⊥ = forwardMap (pathUpdate n) u s ⊤ :=
      Fin.ext (by omega)
    exact forwardMap_apply_eq_of_le
      ((forall_forwardMap_eq_iff_bot_eq_top (monotone_pathUpdate n) u s).2 heq) hst

/-- **Forward coalescence time of the walk on a path.** For every coin sequence `u`, the forward
coalescence time of `pathUpdate n` is the least `t` at which `stepRange u t ≥ n`. -/
theorem forwardCoalescenceTime_pathUpdate (n : ℕ) (u : ℕ → Bool) :
    forwardCoalescenceTime (pathUpdate n) u =
      ⨅ (t : ℕ) (_ : (n : ℤ) ≤ stepRange u t), (t : ℕ∞) := by
  rw [forwardCoalescenceTime_eq_iInf]
  simp_rw [forall_forwardMap_pathUpdate_eq_iff]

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
private theorem measurable_stepSum (t : ℕ) : Measurable fun u : ℕ → Bool => stepSum u t := by
  induction t with
  | zero => simp [stepSum_zero]
  | succ t ih =>
    simp_rw [stepSum_succ]
    exact ih.add ((Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℤ) else -1)).comp
      (measurable_pi_apply t))
private theorem measurable_stepMax (t : ℕ) : Measurable fun u : ℕ → Bool => stepMax u t := by
  induction t with
  | zero => simp [stepMax_zero]
  | succ t ih => simp_rw [stepMax_succ]; exact ih.max (measurable_stepSum (t + 1))
private theorem measurable_stepMin (t : ℕ) : Measurable fun u : ℕ → Bool => stepMin u t := by
  induction t with
  | zero => simp [stepMin_zero]
  | succ t ih => simp_rw [stepMin_succ]; exact ih.min (measurable_stepSum (t + 1))
private theorem measurable_exitTime (a b : ℕ) : Measurable (exitTime a b) :=
  TauCeti.measurable_leastENatBound fun t =>
    (measurableSet_le measurable_const (measurable_stepSum t)).union
      (measurableSet_le (measurable_stepSum t) measurable_const)
private theorem measurable_rangeHitTime (r : ℕ) : Measurable (rangeHitTime r) :=
  TauCeti.measurable_leastENatBound fun t =>
    measurableSet_le measurable_const ((measurable_stepMax t).sub (measurable_stepMin t))

/-- Integrating an `ℕ∞`-valued function of the `k`-shifted coin sequence over an event depending
only on the first `k` coordinates factorizes under the product measure `ρ^ℕ`. -/
private theorem setLIntegral_enat_shift_eq_mul (ρ : Measure Bool)
    {k : ℕ} {A : Set (ℕ → Bool)} (hA : ∀ u v, (∀ i < k, u i = v i) → (u ∈ A ↔ v ∈ A))
    {f : (ℕ → Bool) → ℕ∞} (hf : Measurable f) :
    ∫⁻ u in A, (f (fun i => u (k + i)) : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      Measure.infinitePi (fun _ : ℕ => ρ) A *
        ∫⁻ v, (f v : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) := by
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
  have hsh : Measurable fun u : ℕ → Bool => fun i => u (k + i) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (k + i)
  have hlt (t : ℕ) : MeasurableSet {v : ℕ → Bool | (t : ℕ∞) < f v} :=
    hf (MeasurableSet.of_discrete (s := Set.Ioi (t : ℕ∞)))
  rw [lintegral_enat_eq_tsum (μ.restrict A) fun t => (hlt t).preimage hsh,
    lintegral_enat_eq_tsum μ hlt, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  change (μ.restrict A) ((fun u i => u (k + i)) ⁻¹' {v | (t : ℕ∞) < f v}) = _
  rw [Measure.restrict_apply ((hlt t).preimage hsh), Set.inter_comm]
  exact TauCeti.infinitePi_inter_preimage_shift_eq_mul hA {v | (t : ℕ∞) < f v}

private theorem setLIntegral_natCast_add_shift (ρ : Measure Bool)
    {k : ℕ} {A : Set (ℕ → Bool)} (hAm : MeasurableSet A)
    (hA : ∀ u v, (∀ i < k, u i = v i) → (u ∈ A ↔ v ∈ A))
    {g f : (ℕ → Bool) → ℕ∞} (hf : Measurable f)
    (hg : ∀ u ∈ A, g u = k + f (fun i => u (k + i))) :
    ∫⁻ u in A, (g u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      ((k : ℝ≥0∞) + ∫⁻ v, (f v : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ)) *
        Measure.infinitePi (fun _ : ℕ => ρ) A := by
  have hc : ∀ u ∈ A, (g u : ℝ≥0∞) = (k : ℝ≥0∞) + (f (fun i => u (k + i)) : ℝ≥0∞) := fun u hu => by
    simpa only [ENat.toENNReal_add, ENat.toENNReal_coe] using congrArg ENat.toENNReal (hg u hu)
  rw [setLIntegral_congr_fun hAm hc, lintegral_add_left measurable_const, setLIntegral_const,
    setLIntegral_enat_shift_eq_mul ρ hA hf]; ring

/-! ### Expected exit time from a finite interval -/

private theorem leastENatBound_eq_one_add_of_not_zero {P : ℕ → Prop} (h0 : ¬ P 0) :
    TauCeti.leastENatBound P = 1 + TauCeti.leastENatBound (fun t => P (t + 1)) := by
  classical
  by_cases hex : ∃ t, P (t + 1)
  · have hex' : ∃ s, P s := ⟨hex.choose + 1, hex.choose_spec⟩
    rw [TauCeti.leastENatBound_eq_find hex', TauCeti.leastENatBound_eq_find hex,
      ← Nat.cast_one, ← Nat.cast_add, ENat.natCast_inj]
    refine (Nat.find_eq_iff hex').2 ⟨by rw [add_comm]; exact Nat.find_spec hex, fun s hs => ?_⟩
    cases s with | zero => exact h0 | succ m => exact Nat.find_min hex (by omega)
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

private theorem lintegral_enat_split_first (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    {g f₁ f₀ : (ℕ → Bool) → ℕ∞} (hf₁ : Measurable f₁) (hf₀ : Measurable f₀)
    (ht : ∀ u, u 0 = true → g u = 1 + f₁ (fun i => u (i + 1)))
    (hf : ∀ u, u 0 = false → g u = 1 + f₀ (fun i => u (i + 1))) :
    ∫⁻ u, (g u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      1 + ρ {true} * ∫⁻ u, (f₁ u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) +
        ρ {false} * ∫⁻ u, (f₀ u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) := by
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
  let A : Set (ℕ → Bool) := (fun u => u 0) ⁻¹' {true}
  have hAm : MeasurableSet A := measurable_pi_apply 0 (measurableSet_singleton true)
  have hcoord (b : Bool) : μ ((fun u => u 0) ⁻¹' {b}) = ρ {b} := by
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
      Measure.infinitePi_map_eval]
  have hAcμ : μ Aᶜ = ρ {false} := by
    rw [show Aᶜ = (fun u : ℕ → Bool => u 0) ⁻¹' {false} by ext u; simp [A], hcoord]
  have h1 := setLIntegral_natCast_add_shift ρ (k := 1) hAm
    (fun _ _ h => by simp [A, h 0 (by omega)]) hf₁
    (fun u hu => by simpa only [Nat.cast_one, add_comm 1] using ht u hu)
  have h2 := setLIntegral_natCast_add_shift ρ (k := 1) hAm.compl
    (fun _ _ h => by simp [A, h 0 (by omega)]) hf₀
    (fun u hu => by simpa only [Nat.cast_one, add_comm 1] using hf u (Bool.eq_false_iff.2 hu))
  have hsum : ρ {true} + ρ {false} = 1 := by
    rw [← hcoord true, ← hAcμ, measure_add_measure_compl hAm, measure_univ]
  rw [← lintegral_add_compl _ hAm, h1, h2, hcoord true, hAcμ, Nat.cast_one]
  calc ((1 : ℝ≥0∞) + ∫⁻ v, (f₁ v : ℝ≥0∞) ∂μ) * ρ {true} +
        ((1 : ℝ≥0∞) + ∫⁻ v, (f₀ v : ℝ≥0∞) ∂μ) * ρ {false}
      = (ρ {true} + ρ {false}) + ρ {true} * ∫⁻ v, (f₁ v : ℝ≥0∞) ∂μ +
          ρ {false} * ∫⁻ v, (f₀ v : ℝ≥0∞) ∂μ := by ring
    _ = _ := by rw [hsum]
private theorem lintegral_exitTime_succ_succ (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (a b : ℕ) :
    ∫⁻ u, (exitTime (a + 1) (b + 1) u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) =
      1 + ρ {true} * ∫⁻ u, (exitTime a (b + 2) u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) +
        ρ {false} * ∫⁻ u, (exitTime (a + 2) b u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) :=
  lintegral_enat_split_first ρ (measurable_exitTime a (b + 2)) (measurable_exitTime (a + 2) b)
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
  have hallm : MeasurableSet S := by
    rw [show S = ⋂ k ∈ range N, (fun u : ℕ → Bool => u k) ⁻¹' {true} by ext u; simp [S]]
    exact measurableSet_biInter _ fun k _ => measurable_pi_apply k (measurableSet_singleton _)
  have hcompl : μ {u | ¬ ∀ k < N, u k = true} = 1 - (ρ {true}) ^ N := by
    rw [← hall, ← prob_compl_eq_one_sub hallm]; rfl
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
  have hnot {s : ℕ} (hs : s ≤ m * (a + b)) : ¬ ((a : ℤ) ≤ stepSum u s ∨ stepSum u s ≤ -(b : ℤ)) :=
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
private def divModEquiv {N : ℕ} (hN : 0 < N) : ℕ × Fin N ≃ ℕ where
  toFun p := p.fst * N + p.snd.val
  invFun t := (t / N, ⟨t % N, Nat.mod_lt t hN⟩)
  left_inv := fun ⟨m, ⟨r, hr⟩⟩ => by
    ext <;> dsimp only
    · rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hr, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  right_inv t := by dsimp only; rw [mul_comm]; exact Nat.div_add_mod t N

private theorem lintegral_exitTime_ne_top (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (hp : ρ {true} ≠ 0) (a b : ℕ) :
    ∫⁻ u, (exitTime a b u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) ≠ ⊤ := by
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
  by_cases hN : a + b = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    simp [exitTime_zero_left]
  have hpos : 0 < a + b := Nat.pos_of_ne_zero hN
  set N := a + b
  set q : ℝ≥0∞ := 1 - (ρ {true}) ^ N
  have htail : ∫⁻ u, (exitTime a b u : ℝ≥0∞) ∂μ ≤ (N : ℝ≥0∞) * (1 - q)⁻¹ := by
    rw [lintegral_enat_eq_tsum μ fun t =>
        (measurable_exitTime a b) (MeasurableSet.of_discrete (s := Set.Ioi (t : ℕ∞))),
      ← (divModEquiv hpos).tsum_eq]
    simp only [divModEquiv, Equiv.coe_fn_mk]
    rw [tsum_prod (f := fun (m : ℕ) (r : Fin N) =>
        μ {u | ((m * N + r.val : ℕ) : ℕ∞) < exitTime a b u}),
      ← ENNReal.tsum_geometric q, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m => ?_
    calc
      ∑' r : Fin N, μ {u | ((m * N + r.val : ℕ) : ℕ∞) < exitTime a b u}
        ≤ ∑' _ : Fin N, μ (noAllTrue N m) :=
          tsum_le_tsum fun r => measure_mono fun u hu =>
            lt_exitTime_subset_noAllTrue a b m
              ((ENat.natCast_le_natCast.2 (Nat.le_add_right _ _)).trans_lt hu)
      _ = (N : ℝ≥0∞) * q ^ m := by
          rw [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            measure_noAllTrue ρ N m]
  have h1q : 1 - q = (ρ {true}) ^ N :=
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (pow_le_one₀ zero_le prob_le_one)
  refine ne_top_of_le_ne_top ?_ htail
  rw [h1q]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.inv_ne_top.2 (pow_ne_zero N hp))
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
    have hmul : ((M + 1 : ℕ) : ℝ) * g 1 = 0 := (hg (M + 1) le_rfl).symm.trans (by simp [g, hN])
    have hg1 : g 1 = 0 :=
      (mul_eq_zero.1 hmul).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))
    have hgk : g k = 0 := by rw [hg k hk, hg1, mul_zero]
    dsimp only [g] at hgk; linarith
private noncomputable abbrev fairCoin : Measure Bool := Measure.uniformOfFinset Finset.univ
private theorem isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
private theorem fairCoin_singleton (b : Bool) : fairCoin {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ b)]; simp
private theorem lintegral_exitTime_fairCoin (a b : ℕ) :
    ∫⁻ u, (exitTime a b u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) =
      (a * b : ℝ≥0∞) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin
  set N := a + b
  let E (k : ℕ) : ℝ≥0∞ := ∫⁻ u, (exitTime k (N - k) u : ℝ≥0∞) ∂μ
  have hfin (k : ℕ) : E k ≠ ⊤ :=
    lintegral_exitTime_ne_top fairCoin (by rw [fairCoin_singleton]; simp) k (N - k)
  let f (k : ℕ) : ℝ := (E k).toReal
  have hfrec : ∀ k, 1 ≤ k → k < N → 2 * f k = 2 + f (k - 1) + f (k + 1) := by
    intro k hk1 hkN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    obtain ⟨m, hm⟩ : ∃ m, N - (j + 1) = m + 1 := ⟨N - (j + 2), by omega⟩
    have hrec := lintegral_exitTime_succ_succ fairCoin j m
    rw [fairCoin_singleton, fairCoin_singleton] at hrec
    have h2 : 2 * E (j + 1) = 2 + E j + E (j + 2) := by
      dsimp only [E, μ]
      rw [hm, show N - j = m + 2 by omega, show N - (j + 2) = m by omega, hrec]
      simp only [mul_add, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul, mul_one]
    have hreal := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨by norm_num, hfin j⟩)
      (hfin (j + 2)), ENNReal.toReal_add (by norm_num) (hfin j)] at hreal
    simpa [f] using hreal
  have hfa := discrete_poisson_eq (by simp [f, E, exitTime_zero_left])
    (by simp [f, E, exitTime_zero_right]) hfrec a (Nat.le_add_right a b)
  have hEa : E a = (a * b : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (hfin a), show (E a).toReal = f a from rfl, hfa,
      Nat.add_sub_cancel_left, ENNReal.ofReal_mul (Nat.cast_nonneg a),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simpa [E, N] using hEa

/-! ### Expected hitting time of the range -/

private theorem eq_add_of_le_iff {k : ℕ} {a b : ℕ∞} (hka : (k : ℕ∞) ≤ a)
    (hiff : ∀ j : ℕ, a ≤ (k : ℕ∞) + j ↔ b ≤ j) : a = (k : ℕ∞) + b := by
  cases b using ENat.recTopCoe with
  | top =>
    rw [add_top]; refine ENat.eq_top_iff_forall_ne.2 fun s hs => ?_
    have hks : k ≤ s := ENat.natCast_le_natCast.1 (hs ▸ hka)
    have hle : a ≤ (k : ℕ∞) + ((s - k : ℕ) : ℕ∞) := by
      rw [← hs, ← Nat.cast_add, Nat.add_sub_of_le hks]
    exact not_le_of_gt (ENat.natCast_lt_top (s - k)) ((hiff (s - k)).1 hle)
  | coe m =>
    have hle : a ≤ ((k + m : ℕ) : ℕ∞) := by rw [Nat.cast_add]; exact (hiff m).2 le_rfl
    obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
    have hks : k ≤ s := ENat.natCast_le_natCast.1 (hs ▸ hka)
    have hsm : s ≤ k + m := ENat.natCast_le_natCast.1 (hs ▸ hle)
    have hmle : m ≤ s - k := ENat.natCast_le_natCast.1 <| (hiff (s - k)).1 <| by
      rw [← hs, ← Nat.cast_add, Nat.add_sub_of_le hks]
    rw [← hs, ← Nat.cast_add, ENat.natCast_inj]; omega
private theorem stepRange_and_extreme_of_rangeHitTime_eq {r k : ℕ} {u : ℕ → Bool}
    (hk : rangeHitTime r u = k) :
    stepRange u k = r ∧ (stepSum u k = stepMax u k ∨ stepSum u k = stepMin u k) := by
  obtain ⟨hge, hmin⟩ := TauCeti.leastENatBound_eq_natCast_iff.1 hk
  cases k with
  | zero => rw [stepRange_zero] at hge ⊢; exact ⟨by omega, Or.inl (by simp [stepMax_zero])⟩
  | succ m =>
    have hlt : stepRange u m < r := not_le.1 (hmin m (Nat.lt_succ_self m))
    have hstep := stepRange_succ_le u m
    refine ⟨by omega, ?_⟩
    have h1 := stepMin_le_stepSum u (le_refl m); have h2 := stepSum_le_stepMax u (le_refl m)
    have hS := stepSum_succ u m; have hM := stepMax_succ u m; have hm := stepMin_succ u m
    have hRm : stepRange u m = stepMax u m - stepMin u m := rfl
    have hRm1 : stepRange u (m + 1) = stepMax u (m + 1) - stepMin u (m + 1) := rfl
    cases hu : u m <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hS hM hm <;> omega
private theorem rangeHitTime_succ_of_eq_max {r k : ℕ} {u : ℕ → Bool}
    (hk : rangeHitTime r u = k) (hmax : stepSum u k = stepMax u k) :
    rangeHitTime (r + 1) u = k + exitTime 1 (r + 1) (fun i => u (k + i)) := by
  have hreq : stepRange u k = r := (stepRange_and_extreme_of_rangeHitTime_eq hk).left
  have hle : (k : ℕ∞) ≤ rangeHitTime (r + 1) u :=
    hk ▸ TauCeti.leastENatBound_antitone fun t ht => by omega
  refine eq_add_of_le_iff hle fun j => ?_
  rw [← Nat.cast_add, rangeHitTime, TauCeti.leastENatBound_le_iff_of_monotone
      (fun _ _ hst h => h.trans (stepRange_mono u hst)),
    exitTime, TauCeti.leastENatBound_le_iff]
  have hR : stepRange u (k + j) = stepMax u (k + j) - stepMin u (k + j) := rfl
  have hRk : stepRange u k = stepMax u k - stepMin u k := rfl
  have hMadd := stepMax_add u k j; have hmadd := stepMin_add u k j
  have hM0 : 0 ≤ stepMax (fun i => u (k + i)) j := by
    simpa [stepSum_zero] using stepSum_le_stepMax (fun i => u (k + i)) (Nat.zero_le j)
  refine ⟨fun hge => ?_, fun ⟨i, hij, h⟩ => ?_⟩
  · have hor : (1 : ℤ) ≤ stepMax (fun i => u (k + i)) j ∨
        stepMin (fun i => u (k + i)) j ≤ -((r + 1 : ℕ) : ℤ) := by omega
    rcases hor with h1 | h2
    · obtain ⟨i, hi, heq⟩ := exists_mem_eq_sup' nonempty_range_add_one (stepSum fun i => u (k + i))
      exact ⟨i, Nat.lt_succ_iff.1 (mem_range.1 hi), Or.inl (by rw [← heq]; exact h1)⟩
    · obtain ⟨i, hi, heq⟩ := exists_mem_eq_inf' nonempty_range_add_one (stepSum fun i => u (k + i))
      exact ⟨i, Nat.lt_succ_iff.1 (mem_range.1 hi), Or.inr (by rw [← heq]; exact h2)⟩
  · rcases h with h1 | h2
    · have := stepSum_le_stepMax (fun i => u (k + i)) hij; omega
    · have := stepMin_le_stepSum (fun i => u (k + i)) hij; omega

private theorem rangeHitTime_succ_of_eq_min {r k : ℕ} {u : ℕ → Bool}
    (hk : rangeHitTime r u = k) (hmin : stepSum u k = stepMin u k) :
    rangeHitTime (r + 1) u = k + exitTime (r + 1) 1 (fun i => u (k + i)) := by
  have hk' : rangeHitTime r (flipCoins u) = k := by rwa [rangeHitTime_flip]
  have hmax : stepSum (flipCoins u) k = stepMax (flipCoins u) k := by
    rw [stepSum_flip, stepMax_flip, hmin]
  rw [← rangeHitTime_flip, rangeHitTime_succ_of_eq_max hk' hmax,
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
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin
  set A : Set (ℕ → Bool) := {u | rangeHitTime r u = k ∧ stepSum u k = stepMax u k}
  set B : Set (ℕ → Bool) := {u | rangeHitTime r u = k ∧ stepSum u k ≠ stepMax u k}
  have hEm : MeasurableSet {u | rangeHitTime r u = k} :=
    measurable_rangeHitTime r (measurableSet_singleton (k : ℕ∞))
  have hM : MeasurableSet {u : ℕ → Bool | stepSum u k = stepMax u k} :=
    measurableSet_eq_fun (measurable_stepSum k) (measurable_stepMax k)
  have hAm : MeasurableSet A := hEm.inter hM
  have hBm : MeasurableSet B := hEm.inter hM.compl
  have hAdep : ∀ u v, (∀ i < k, u i = v i) → (u ∈ A ↔ v ∈ A) := fun _ _ h => by
    simp only [A, Set.mem_ofPred_eq, rangeHitTime_eq_natCast_congr h, stepSum_congr h,
      stepMax_congr h]
  have hBdep : ∀ u v, (∀ i < k, u i = v i) → (u ∈ B ↔ v ∈ B) := fun _ _ h => by
    simp only [B, Set.mem_ofPred_eq, rangeHitTime_eq_natCast_congr h, stepSum_congr h,
      stepMax_congr h]
  have hIA : ∫⁻ u in A, (rangeHitTime (r + 1) u : ℝ≥0∞) ∂μ = ((k : ℝ≥0∞) + (r + 1)) * μ A := by
    rw [setLIntegral_natCast_add_shift fairCoin hAm hAdep (measurable_exitTime 1 (r + 1))
      (fun _ ⟨h1, h2⟩ => rangeHitTime_succ_of_eq_max h1 h2), lintegral_exitTime_fairCoin 1 (r + 1)]
    push_cast; ring
  have hIB : ∫⁻ u in B, (rangeHitTime (r + 1) u : ℝ≥0∞) ∂μ = ((k : ℝ≥0∞) + (r + 1)) * μ B := by
    rw [setLIntegral_natCast_add_shift fairCoin hBm hBdep (measurable_exitTime (r + 1) 1)
      (fun _ ⟨h1, h2⟩ => rangeHitTime_succ_of_eq_min h1
        ((stepRange_and_extreme_of_rangeHitTime_eq h1).right.resolve_left h2)),
      lintegral_exitTime_fairCoin (r + 1) 1]
    push_cast; ring
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨_, h2⟩ => h2 h1
  have hunion : A ∪ B = {u | rangeHitTime r u = k} := by
    ext u; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]; tauto
  rw [← hunion, lintegral_union hBm hdisj, hIA, hIB, measure_union hdisj hBm, mul_add]
private theorem lintegral_rangeHitTime_succ (r : ℕ)
    (hfin : ∫⁻ u, (rangeHitTime r u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) ≠ ⊤) :
    ∫⁻ u, (rangeHitTime (r + 1) u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) =
      ∫⁻ u, (rangeHitTime r u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) +
        (r + 1 : ℝ≥0∞) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin
  let S (k : ℕ) : Set (ℕ → Bool) := {u | rangeHitTime r u = k}
  have hSm (k : ℕ) : MeasurableSet (S k) :=
    measurable_rangeHitTime r (measurableSet_singleton (k : ℕ∞))
  have hdisj : Pairwise (Disjoint on S) := fun i j hij =>
    Set.disjoint_left.2 fun u hi hj => hij (ENat.natCast_inj.1 (hi.symm.trans hj))
  have hcompl : μ (⋃ k : ℕ, S k)ᶜ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    refine (ae_lt_top ((Measurable.of_discrete (f := ENat.toENNReal)).comp
      (measurable_rangeHitTime r)) hfin).mono fun u hu hmem => ?_
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 fun (htop : rangeHitTime r u = ⊤) => by
      simp [htop] at hu
    exact hmem (Set.mem_iUnion.2 ⟨k, hk.symm⟩)
  have hae_univ : (⋃ k : ℕ, S k) =ᵐ[μ] Set.univ := ae_eq_univ.2 hcompl
  have hsum_prob : ∑' k : ℕ, μ (S k) = 1 := by
    rw [← measure_iUnion hdisj hSm]
    have hadd := measure_add_measure_compl (MeasurableSet.iUnion hSm) (μ := μ)
    rwa [hcompl, add_zero, measure_univ] at hadd
  have hsum_r : ∫⁻ u, (rangeHitTime r u : ℝ≥0∞) ∂μ = ∑' k : ℕ, (k : ℝ≥0∞) * μ (S k) := by
    rw [← setLIntegral_univ, ← setLIntegral_congr hae_univ, lintegral_iUnion hSm hdisj]
    exact tsum_congr fun k => by
      rw [setLIntegral_congr_fun (hSm k) (fun u (hu : rangeHitTime r u = k) => by
        rw [hu, ENat.toENNReal_coe]), setLIntegral_const]
  rw [← setLIntegral_univ, ← setLIntegral_congr hae_univ, lintegral_iUnion hSm hdisj]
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
    have hfin : ∫⁻ u, (rangeHitTime n u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => fairCoin) ≠ ⊤ :=
      by rw [ih]; finiteness
    rw [lintegral_rangeHitTime_succ n hfin, ih]
    have hhalf : ((n : ℝ≥0∞) + 1) = 2 * (n + 1) / 2 := by
      rw [mul_comm, mul_div_assoc, ENNReal.div_self (by norm_num) (by norm_num), mul_one]
    calc
      (n : ℝ≥0∞) * (n + 1) / 2 + (n + 1)
        = (n : ℝ≥0∞) * (n + 1) / 2 + 2 * (n + 1) / 2 := by rw [← hhalf]
      _ = ((n : ℝ≥0∞) * (n + 1) + 2 * (n + 1)) / 2 := ENNReal.add_div.symm
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) + 1) / 2 := by congr 1; push_cast; ring

/-! ### Exact mean coalescence times for fair coin flips -/

private theorem lintegral_backwardCoalescenceTime_eq_forward {Ω : Type*} (n : ℕ)
    [MeasurableSpace Ω] {U : ℕ → Ω → Bool} {P : Measure Ω} {ρ : Measure Bool}
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    ∫⁻ ω, (backwardCoalescenceTime (pathUpdate n) (fun i => U i ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω, (forwardCoalescenceTime (pathUpdate n) (fun i => U i ω) : ℝ≥0∞) ∂P := by
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hTb : AEMeasurable (fun ω => backwardCoalescenceTime (pathUpdate n) (fun i => U i ω)) P :=
    (measurable_backwardCoalescenceTime Measurable.of_discrete).comp_aemeasurable hU
  have hTf : AEMeasurable (fun ω => forwardCoalescenceTime (pathUpdate n) (fun i => U i ω)) P :=
    (measurable_forwardCoalescenceTime Measurable.of_discrete).comp_aemeasurable hU
  rw [← lintegral_map' (Measurable.of_discrete (f := ENat.toENNReal)).aemeasurable hTb,
    map_backwardCoalescenceTime_eq_map_forwardCoalescenceTime Measurable.of_discrete hindep hlaw,
    lintegral_map' (Measurable.of_discrete (f := ENat.toENNReal)).aemeasurable hTf]

/-- **Mean forward coalescence time of the walk on a path.** For independent fair coin flips, the
expected forward coalescence time of `pathUpdate n` on `{0, 1, …, n}` is `n (n + 1) / 2`. -/
theorem lintegral_forwardCoalescenceTime_pathUpdate {Ω : Type*} (n : ℕ) [MeasurableSpace Ω]
    {U : ℕ → Ω → Bool} {P : Measure Ω} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (Measure.uniformOfFinset Finset.univ) P) :
    ∫⁻ ω, (forwardCoalescenceTime (pathUpdate n) (fun i => U i ω) : ℝ≥0∞) ∂P =
      (n * (n + 1) / 2 : ℝ≥0∞) := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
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
      (n * (n + 1) / 2 : ℝ≥0∞) :=
  (lintegral_backwardCoalescenceTime_eq_forward n hindep hlaw).trans
    (lintegral_forwardCoalescenceTime_pathUpdate n hindep hlaw)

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
  have h1 : stepRange u 1 = stepMax u 1 - stepMin u 1 := rfl
  have hM := stepMax_succ u 0; have hm := stepMin_succ u 0; have hS := stepSum_succ u 0
  rw [stepMax_zero] at hM; rw [stepMin_zero] at hm; rw [stepSum_zero] at hS
  simp only [zero_add] at hM hm hS
  cases hu : u 0 <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hS <;> omega
private theorem lintegral_rangeHitTime_two_one_third (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (ht : ρ {true} = 1 / 3) (hf : ρ {false} = 2 / 3) :
    ∫⁻ u, (rangeHitTime 2 u : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => ρ) = 20 / 7 := by
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => ρ
  set E1 : ℝ≥0∞ := ∫⁻ u, (exitTime 1 2 u : ℝ≥0∞) ∂μ
  set E2 : ℝ≥0∞ := ∫⁻ u, (exitTime 2 1 u : ℝ≥0∞) ∂μ
  have hfin1 : E1 ≠ ⊤ := lintegral_exitTime_ne_top ρ (by rw [ht]; norm_num) 1 2
  have hfin2 : E2 ≠ ⊤ := lintegral_exitTime_ne_top ρ (by rw [ht]; norm_num) 2 1
  have hr1 : E1.toReal = 1 + (2 / 3) * E2.toReal := by
    have h' := congrArg ENNReal.toReal (show E1 = 1 + (2 / 3 : ℝ≥0∞) * E2 by
      simpa [E1, E2, μ, ht, hf, exitTime_zero_left] using lintegral_exitTime_succ_succ ρ 0 1)
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (by finiteness) hfin2),
      ENNReal.toReal_mul, ENNReal.toReal_div] at h'
    norm_num at h'; exact h'
  have hr2 : E2.toReal = 1 + (1 / 3) * E1.toReal := by
    have h' := congrArg ENNReal.toReal (show E2 = 1 + (1 / 3 : ℝ≥0∞) * E1 by
      simpa [E1, E2, μ, ht, hf, exitTime_zero_right] using lintegral_exitTime_succ_succ ρ 1 0)
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (by finiteness) hfin1),
      ENNReal.toReal_mul, ENNReal.toReal_div] at h'
    norm_num at h'; exact h'
  have hsplit := lintegral_enat_split_first ρ (measurable_exitTime 1 2) (measurable_exitTime 2 1)
    (fun u hu => by
      simpa only [Nat.cast_one, add_comm 1] using rangeHitTime_succ_of_eq_max
        (rangeHitTime_one_eq_one u) (by rw [show (1 : ℕ) = 0 + 1 from rfl, stepMax_succ,
          stepMax_zero, stepSum_succ, stepSum_zero, hu]; decide))
    (fun u hu => by
      simpa only [Nat.cast_one, add_comm 1] using rangeHitTime_succ_of_eq_min
        (rangeHitTime_one_eq_one u) (by rw [show (1 : ℕ) = 0 + 1 from rfl, stepMin_succ,
          stepMin_zero, stepSum_succ, stepSum_zero, hu]; decide))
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
  have hlaw : ∀ i, HasLaw (fun u : ℕ → Bool => u i) ρ μ := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  have hEq : ∫⁻ u, (backwardCoalescenceTime (pathUpdate 2) u : ℝ≥0∞) ∂μ = 20 / 7 := by
    rw [lintegral_backwardCoalescenceTime_eq_forward 2 (iIndepFun_eval_infinitePi _) hlaw]
    simp_rw [forwardCoalescenceTime_pathUpdate, ← TauCeti.leastENatBound_eq_iInf]
    exact lintegral_rangeHitTime_two_one_third ρ (by simp [ρ]) (by simp [ρ])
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
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have hconst : ∀ b : Bool, backwardCoalescenceTime (pathUpdate 2) (fun _ => b) = 2 := by
    intro b
    change backwardCoalescenceTime (pathUpdate 2) (fun _ => b) = ((2 : ℕ) : ℕ∞)
    rw [backwardCoalescenceTime_eq_natCast_iff]
    refine ⟨fun x y => by cases b <;> fin_cases x <;> fin_cases y <;> simp [pathUpdate],
      fun s hs h => ?_⟩
    have h02 := h 0 2
    interval_cases s <;> cases b <;> simp [pathUpdate] at h02
  have hint : ∫⁻ b, (backwardCoalescenceTime (pathUpdate 2) (fun _ => b) : ℝ≥0∞) ∂fairCoin = 2 := by
    simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]; norm_num
  refine ⟨fun _ => HasLaw.id, hint, fun h => ?_⟩
  have hr := congrArg ENNReal.toReal (hint.symm.trans h)
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr; norm_num at hr

end TauCeti.Probability
