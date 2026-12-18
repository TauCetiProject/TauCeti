/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic

/-!
# Drift bounds and the fitness-level method for mean hitting times

This file turns a potential function that decreases in mean into an upper bound on the mean
hitting time `κ.meanHittingTime ν A` of a Markov chain, and derives from it the fitness-level
method used in the runtime analysis of elitist randomized search heuristics.

**Additive drift.** Let `g : S → ℝ≥0∞` be a potential and `δ > 0`. If at every state `x ∉ A` the
mean of `g` after one step is smaller by at least `δ`, that is
`∫⁻ y, g y ∂κ x + ofReal δ ≤ g x`, then the chain started at `x` reaches `A` after at most
`g x / ofReal δ` steps in mean, and from an initial law `ν` after at most
`(∫⁻ x, g x ∂ν) / ofReal δ` steps. This is the Markov-chain form of the additive drift theorem of
He and Yao. The state space is an arbitrary measurable space, the potential may take the value `⊤`
and need not be measurable, and no integrability condition is imposed: dividing by `ofReal δ`
turns the potential into a supersolution of the first-step equations, which bounds the mean
hitting times by `ProbabilityTheory.Kernel.meanHittingTime_dirac_le`.

**Fitness levels.** Let `f : S → ℕ` be a measurable *level* function, `m ∈ ℕ` a target level, and
`p i` a lower bound on the probability of leaving level `i < m` upwards. If the chain never moves
to a lower level from a state below level `m`, then from a state `x` the mean time to reach the
levels `≥ m` is at most `∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹`. The probabilities are read in
`ℝ≥0∞`, so a level `i` with `p i = 0` contributes `⊤`. This is the drift bound with `δ = 1` for
the potential `x ↦ ∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹`, the mean time to climb the remaining
levels one after the other: its mean drops by at least `1` in every step from below level `m`.

## Main results

* `ProbabilityTheory.Kernel.meanHittingTime_dirac_le_of_drift` and
  `ProbabilityTheory.Kernel.meanHittingTime_le_of_drift`: the additive drift bound, from a fixed
  state and from an initial law.
* `ProbabilityTheory.Kernel.meanHittingTime_dirac_le_of_fitnessLevels` and
  `ProbabilityTheory.Kernel.meanHittingTime_le_of_fitnessLevels`: the fitness-level method, from a
  fixed state and from an initial law.

## References

* J. He and X. Yao, *Drift analysis and average time complexity of evolutionary algorithms*,
  Artificial Intelligence 127 (2001), 57–85.
* T. Kötzing and M. S. Krejca, *First-hitting times under additive drift*, arXiv:1805.09415
  (2018), pp. 1–2.
* B. Doerr, *Probabilistic tools for the analysis of randomized optimization heuristics*,
  arXiv:1801.06733v6 (2021), Theorem 1.8.6 and the remark after its proof.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S}

/-- **Additive drift bound, from a fixed state.** Let `g : S → ℝ≥0∞` and `δ > 0`. If at every state
`x ∉ A` one step of the chain lowers the mean of `g` by at least `δ`, that is
`∫⁻ y, g y ∂κ x + ofReal δ ≤ g x`, then the mean hitting time of `A` from every state `x` is at most
`g x / ofReal δ`. Neither measurability nor finiteness of `g` is required. -/
theorem meanHittingTime_dirac_le_of_drift (hA : MeasurableSet A) {g : S → ℝ≥0∞} {δ : ℝ}
    (hδ : 0 < δ) (hg : ∀ x ∉ A, ∫⁻ y, g y ∂κ x + ENNReal.ofReal δ ≤ g x) (x : S) :
    κ.meanHittingTime (Measure.dirac x) A ≤ g x / ENNReal.ofReal δ := by
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  refine meanHittingTime_dirac_le (κ := κ) (h := fun y => g y / ENNReal.ofReal δ) hA
    (fun z hz => ?_) x
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hδ0)]
  calc 1 + (∫⁻ y, g y ∂κ z) * (ENNReal.ofReal δ)⁻¹
      = (∫⁻ y, g y ∂κ z + ENNReal.ofReal δ) * (ENNReal.ofReal δ)⁻¹ := by
        rw [add_mul, ENNReal.mul_inv_cancel hδ0 ENNReal.ofReal_ne_top, add_comm]
    _ ≤ g z * (ENNReal.ofReal δ)⁻¹ := by
        gcongr
        exact hg z hz

/-- **Additive drift bound.** Let `g : S → ℝ≥0∞` and `δ > 0`. If at every state `x ∉ A` one step of
the chain lowers the mean of `g` by at least `δ`, that is `∫⁻ y, g y ∂κ x + ofReal δ ≤ g x`, then
the mean hitting time of `A` from every initial measure `ν` is at most
`(∫⁻ x, g x ∂ν) / ofReal δ`. Neither measurability nor finiteness of `g` is required. -/
theorem meanHittingTime_le_of_drift (hA : MeasurableSet A) {g : S → ℝ≥0∞} {δ : ℝ}
    (hδ : 0 < δ) (hg : ∀ x ∉ A, ∫⁻ y, g y ∂κ x + ENNReal.ofReal δ ≤ g x) (ν : Measure S) :
    κ.meanHittingTime ν A ≤ (∫⁻ x, g x ∂ν) / ENNReal.ofReal δ := by
  rw [meanHittingTime_eq_lintegral hA, div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hδ).ne')]
  exact lintegral_mono fun x =>
    (meanHittingTime_dirac_le_of_drift hA hδ hg x).trans_eq (div_eq_mul_inv _ _)

variable {f : S → ℕ} {m : ℕ} {p : ℕ → ℝ≥0∞}

/-- At a state `x` of level `f x < m`, the potential `y ↦ ∑ i ∈ Finset.Ico (f y) m, (p i)⁻¹` of
the fitness-level method satisfies the first-step inequality: one step of the chain lowers its
mean by at least `1`. Almost surely the next state is on level `f x`, where the potential is
unchanged, or on a higher level, where the potential has lost at least `(p (f x))⁻¹`; the second
happens with probability at least `p (f x)`. -/
private theorem one_add_lintegral_sum_Ico_inv_le (hf : Measurable f)
    (hdec : ∀ x, f x < m → κ x {y | f y < f x} = 0)
    (hp : ∀ x, f x < m → p (f x) ≤ κ x {y | f x < f y}) {x : S} (hx : f x < m) :
    1 + ∫⁻ y, ∑ i ∈ Finset.Ico (f y) m, (p i)⁻¹ ∂κ x ≤
      ∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹ := by
  set a := (p (f x))⁻¹
  set G := ∑ i ∈ Finset.Ico (f x + 1) m, (p i)⁻¹
  set r := κ x {y | f x < f y}
  have hsplit : ∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹ = G + a := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hx, add_comm]
  have hs : MeasurableSet {y | f y ≤ f x} := measurableSet_le hf measurable_const
  -- Almost surely the next state is not below level `f x`, which bounds the potential there.
  have hae : ∀ᵐ y ∂κ x,
      ∑ i ∈ Finset.Ico (f y) m, (p i)⁻¹ ≤ G + {y | f y ≤ f x}.indicator (fun _ => a) y := by
    have hge : ∀ᵐ y ∂κ x, f x ≤ f y := by
      rw [ae_iff]
      simpa only [not_le] using hdec x hx
    filter_upwards [hge] with y hy
    rcases hy.lt_or_eq with hlt | heq
    · rw [Set.indicator_of_notMem (not_le.2 hlt : ¬f y ≤ f x), add_zero]
      exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hlt)
    · rw [Set.indicator_of_mem (heq.ge : f y ≤ f x), ← heq, hsplit]
  have hκ : κ x {y | f y ≤ f x} = 1 - r := by
    rw [← prob_compl_eq_one_sub (measurableSet_lt measurable_const hf)]
    congr 1
    ext y
    simp
  have hr1 : r ≤ 1 := prob_le_one
  -- Leaving level `f x` with probability `r ≥ p (f x)` gains `a = (p (f x))⁻¹` in mean.
  have hstep : 1 + a * (1 - r) ≤ a := by
    rcases eq_or_ne (p (f x)) 0 with h0 | h0
    · simp [a, h0]
    · have hpt : p (f x) ≠ ∞ := ((hp x hx).trans hr1).trans_lt ENNReal.one_lt_top |>.ne
      have h1 : 1 ≤ a * r :=
        calc (1 : ℝ≥0∞) = a * p (f x) := (ENNReal.inv_mul_cancel h0 hpt).symm
          _ ≤ a * r := by gcongr; exact hp x hx
      calc 1 + a * (1 - r) ≤ a * r + a * (1 - r) := by gcongr
        _ = a := by rw [← mul_add, add_tsub_cancel_of_le hr1, mul_one]
  calc 1 + ∫⁻ y, ∑ i ∈ Finset.Ico (f y) m, (p i)⁻¹ ∂κ x
      ≤ 1 + ∫⁻ y, (G + {y | f y ≤ f x}.indicator (fun _ => a) y) ∂κ x := by
        gcongr 1 + ?_
        exact lintegral_mono_ae hae
    _ = G + (1 + a * (1 - r)) := by
        rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ,
          mul_one, lintegral_indicator_const hs, hκ, add_left_comm]
    _ ≤ G + a := by gcongr
    _ = ∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹ := hsplit.symm

/-- **The fitness-level method, from a fixed state.** Let `f : S → ℕ` be a measurable level
function and `m ∈ ℕ`. Suppose that from every state `x` of level `f x < m` the chain moves to a
lower level with probability `0`, and to a higher level with probability at least `p (f x)`. Then
from every state `x` the mean hitting time of the levels `≥ m` is at most
`∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹`, where `(p i)⁻¹ = ⊤` when `p i = 0`. -/
theorem meanHittingTime_dirac_le_of_fitnessLevels (hf : Measurable f)
    (hdec : ∀ x, f x < m → κ x {y | f y < f x} = 0)
    (hp : ∀ x, f x < m → p (f x) ≤ κ x {y | f x < f y}) (x : S) :
    κ.meanHittingTime (Measure.dirac x) {y | m ≤ f y} ≤ ∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹ :=
  meanHittingTime_dirac_le (measurableSet_le measurable_const hf)
    (fun _ hz => one_add_lintegral_sum_Ico_inv_le hf hdec hp (not_le.1 hz)) x

/-- **The fitness-level method.** Let `f : S → ℕ` be a measurable level function and `m ∈ ℕ`.
Suppose that from every state `x` of level `f x < m` the chain moves to a lower level with
probability `0`, and to a higher level with probability at least `p (f x)`. Then from every initial
measure `ν` the mean hitting time of the levels `≥ m` is at most
`∫⁻ x, ∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹ ∂ν`, where `(p i)⁻¹ = ⊤` when `p i = 0`. -/
theorem meanHittingTime_le_of_fitnessLevels (hf : Measurable f)
    (hdec : ∀ x, f x < m → κ x {y | f y < f x} = 0)
    (hp : ∀ x, f x < m → p (f x) ≤ κ x {y | f x < f y}) (ν : Measure S) :
    κ.meanHittingTime ν {y | m ≤ f y} ≤ ∫⁻ x, ∑ i ∈ Finset.Ico (f x) m, (p i)⁻¹ ∂ν := by
  rw [meanHittingTime_eq_lintegral (measurableSet_le measurable_const hf)]
  exact lintegral_mono (meanHittingTime_dirac_le_of_fitnessLevels hf hdec hp)

end ProbabilityTheory.Kernel
