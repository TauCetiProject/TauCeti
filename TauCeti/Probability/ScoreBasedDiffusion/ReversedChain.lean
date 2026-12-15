/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.VariationalBound
public import TauCeti.Probability.ScoreBasedDiffusion.TwoTimeLaw

/-!
# The reversed discrete chain

The forward chain of a denoising diffusion model with noise schedule `β` moves from the state at
time `t - 1` to the state at time `t` by the noising kernel `noiseKernel (1 - β t)`, which is the
Gaussian observation kernel with signal level `√(1 - β t)` and variance `β t`. So the joint law of
two consecutive states is the forward marginal at time `t - 1` followed by a Gaussian observation,
and Bayes' rule for the Gaussian observation model reverses it explicitly: the conditional law of
the state at time `t - 1` given the state at time `t` is the Gaussian posterior of the forward
marginal at time `t - 1`. These kernels are therefore reverse kernels of the forward chain in the
sense of `TauCeti.Probability.IsReverseKernel`, with no appeal to the existence of conditional
distributions.

The state at time `t` of the forward chain is the data observed at the level
`(√(alphaBar β t), √(1 - alphaBar β t))`. In the language of Gaussian noising paths the reverse
kernels are the backward kernels `TauCeti.Probability.backwardKernel` between the levels of
consecutive times; at `t = 1` the first level is `(1, 0)`, the data itself, and the backward kernel
is the posterior law of the data. By the moments of the backward kernel the mean of the reverse
kernel at `y` is `(y + β t • ∇ log p_t (y)) / √(1 - β t)`, where `p_t` is the density of the state
at time `t`.

The variance-preserving path of a continuous-time schedule `β`, observed on a grid of times
`τ 0 = 0 < τ 1 < …`, is of this form: with the discrete schedule
`vpGridSchedule β τ k = 1 - exp (-∫_{τ (k - 1)}^{τ k} β)` the cumulative signal level at step `k` is
`vpSignal β (τ k) ^ 2`, and the reverse kernels of the forward chain are the backward kernels of the
variance-preserving path between consecutive grid times.

## Main definitions

* `TauCeti.Probability.vpGridSchedule`: the discrete noise schedule of the variance-preserving path
  observed on a grid of times.

## Main results

* `TauCeti.Probability.isReverseKernel_gaussianPosterior`: the Gaussian posteriors of the forward
  marginals are reverse kernels of the forward chain.
* `TauCeti.Probability.backwardKernel_sqrt_alphaBar`: the backward kernel between the levels of
  consecutive times is the Gaussian posterior of the forward marginal.
* `TauCeti.Probability.isReverseKernel_backwardKernel`: the backward kernels between the levels of
  consecutive times are reverse kernels of the forward chain.
* `TauCeti.Probability.integral_id_backwardKernel_sqrt_alphaBar`: their means are
  `(y + β t • ∇ log p_t (y)) / √(1 - β t)`.
* `TauCeti.Probability.alphaBar_vpGridSchedule`: the cumulative signal level of the grid schedule
  is the squared signal level of the variance-preserving path.
* `TauCeti.Probability.isReverseKernel_backwardKernel_vpSignal`: the backward kernels of the
  variance-preserving path between consecutive grid times are reverse kernels of the forward
  chain with the grid schedule.

## References

* J. Ho, A. Jain and P. Abbeel, *Denoising diffusion probabilistic models*, NeurIPS 2020,
  equations (2), (4) and (11).
* Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based
  generative modeling through stochastic differential equations*, ICLR 2021, Appendix B.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Reverse kernels of the forward chain -/

/-- **The reverse kernels of the forward chain are Gaussian posteriors.** For a noise schedule with
levels in `[0, 1]` and a finite initial law `μ₀`, if the noise level `β t` is nonzero at every step
`1 ≤ t ≤ T`, then the Gaussian posterior of the forward marginal at time `t - 1` for the
observation `√(1 - β t) • x + √(β t) • z` is a conditional law of the state at time `t - 1` given
the state at time `t`. -/
theorem isReverseKernel_gaussianPosterior (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {T : ℕ}
    (hβT : ∀ t, 1 ≤ t → t ≤ T → β t ≠ 0) :
    IsReverseKernel μ₀ β T
      (fun t ↦ gaussianPosterior (forwardMarginal μ₀ β (t - 1)) √(1 - β t) √(β t)) := by
  rw [isReverseKernel_iff]
  intro t ht₁ htT
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht₁
  have hb := hβ (n + 1) ht₁
  have hs : √(β (n + 1)) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne hb.1 (hβT (n + 1) ht₁ htT).symm)).ne'
  -- The forward step is the Gaussian observation with signal level `√(1 - β)` and variance `β`.
  have hstep : noiseKernel (ι := ι) (1 - β (n + 1)) =
      gaussianKernel √(1 - β (n + 1)) (√(β (n + 1)) ^ 2) := by
    rw [noiseKernel_eq_gaussianKernel, Real.sq_sqrt hb.1, sub_sub_cancel]
  -- The joint law of the states at times `n` and `n + 1`.
  have hpair :
      (forwardPath μ₀ β T).map (fun x ↦ (pathEval n (by lia) x, pathEval (n + 1) htT x)) =
        forwardMarginal μ₀ β n ⊗ₘ gaussianKernel √(1 - β (n + 1)) (√(β (n + 1)) ^ 2) := by
    rw [forwardPath_def, chainPath_map_pair_succ μ₀ _ (by lia), chainMarginal_noiseKernel μ₀ hβ,
      hstep]
  have hswap : (fun x : Finset.Iic T → EuclideanSpace ℝ ι ↦
      (pathEval (n + 1) htT x, pathEval (n + 1 - 1) ((Nat.sub_le (n + 1) 1).trans htT) x)) =
      Prod.swap ∘ fun x ↦ (pathEval n (by lia) x, pathEval (n + 1) htT x) := by
    funext x
    simp only [Function.comp_apply, Prod.swap_prod_mk, pathEval_apply, Nat.add_sub_cancel]
  rw [hswap, ← Measure.map_map measurable_swap (by fun_prop), hpair,
    ← compProd_gaussianPosterior_eq_map_swap hs, ← hstep, Nat.add_sub_cancel,
    ← forwardMarginal_succ μ₀ hβ]

/-- The ratio of the signal levels of the forward chain at times `t` and `t - 1` is the signal
level `√(1 - β t)` of step `t`. -/
private theorem sqrt_alphaBar_div_sqrt_alphaBar {β : ℕ → ℝ}
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {t : ℕ} (ht : t ≠ 0) (hα : alphaBar β (t - 1) ≠ 0) :
    √(alphaBar β t) / √(alphaBar β (t - 1)) = √(1 - β t) := by
  rw [sqrt_alphaBar_eq_sub_one_mul ht (hβ t (Nat.one_le_iff_ne_zero.2 ht)).2,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne
      (alphaBar_nonneg (fun s hs ↦ (hβ s hs).2) _) hα.symm))]

/-- The variance of the transition from the level of time `t - 1` to the level of time `t` of the
forward chain is the noise level `β t` of step `t`. -/
private theorem transitionVariance_sqrt_alphaBar {β : ℕ → ℝ}
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {t : ℕ} (ht : t ≠ 0) :
    √(1 - alphaBar β t) ^ 2 - √(1 - β t) ^ 2 * √(1 - alphaBar β (t - 1)) ^ 2 = β t := by
  rw [Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ t)),
    Real.sq_sqrt (sub_nonneg.2 (hβ t (Nat.one_le_iff_ne_zero.2 ht)).2),
    Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ (t - 1))), alphaBar_eq_sub_one_mul ht]
  ring

/-- **The backward kernel between the levels of consecutive times.** The state at time `t` of the
forward chain is the data observed at the level `(√(alphaBar β t), √(1 - alphaBar β t))`. Where
`alphaBar β (t - 1) ≠ 0`, the backward kernel from the level of time `t` to the level of time
`t - 1` is the Gaussian posterior of the forward marginal at time `t - 1` for the observation
`√(1 - β t) • x + √(β t) • z`. At `t = 1` the first level is `(1, 0)`, the data itself. -/
theorem backwardKernel_sqrt_alphaBar (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀]
    {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {t : ℕ} (ht : t ≠ 0)
    (hα : alphaBar β (t - 1) ≠ 0) :
    backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
        √(1 - alphaBar β t) =
      gaussianPosterior (forwardMarginal μ₀ β (t - 1)) √(1 - β t) √(β t) := by
  have hlaw : μ₀.bind (gaussianKernel √(alphaBar β (t - 1)) (√(1 - alphaBar β (t - 1)) ^ 2)) =
      forwardMarginal μ₀ β (t - 1) := by
    rw [Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ (t - 1))),
      ← noiseKernel_eq_gaussianKernel, forwardMarginal_def]
  rw [backwardKernel_def, sqrt_alphaBar_div_sqrt_alphaBar hβ ht hα,
    transitionVariance_sqrt_alphaBar hβ ht]
  simp only [hlaw]

/-- **The backward kernels are reverse kernels of the forward chain.** For a noise schedule with
levels in `[0, 1]`, nonzero at every step `1 ≤ t ≤ T`, and with `alphaBar β (T - 1) ≠ 0`, the
backward kernels from the level of time `t` to the level of time `t - 1` are conditional laws of
the state at time `t - 1` given the state at time `t` under the forward chain started from a
finite law `μ₀`. For `t = 1` the backward kernel is the posterior law of the data. -/
theorem isReverseKernel_backwardKernel (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀]
    {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {T : ℕ}
    (hβT : ∀ t, 1 ≤ t → t ≤ T → β t ≠ 0) (hα : alphaBar β (T - 1) ≠ 0) :
    IsReverseKernel μ₀ β T fun t ↦
      backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
        √(1 - alphaBar β t) := by
  rw [isReverseKernel_iff]
  intro t ht₁ htT
  have hαt : alphaBar β (t - 1) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (alphaBar_antitone hβ (Nat.sub_le_sub_right htT 1)))
    exact lt_of_le_of_ne (alphaBar_nonneg (fun s hs ↦ (hβ s hs).2) _) hα.symm
  rw [backwardKernel_sqrt_alphaBar μ₀ hβ (Nat.one_le_iff_ne_zero.1 ht₁) hαt]
  exact (isReverseKernel_iff.1 (isReverseKernel_gaussianPosterior μ₀ hβ hβT)) t ht₁ htT

/-- **The mean of the reverse kernel.** For a finite nonzero law `μ₀` and a noise schedule with
levels in `[0, 1]`, at a step `t ≥ 1` with `0 < β t < 1` and `alphaBar β (t - 1) ≠ 0`, the
backward kernel from the level of time `t` to the level of time `t - 1` has at `y` the mean
`(y + β t • ∇ log p_t (y)) / √(1 - β t)`, where `p_t` is the density of the state at time `t`. -/
theorem integral_id_backwardKernel_sqrt_alphaBar {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1)
    {t : ℕ} (ht : t ≠ 0) (hβt : 0 < β t) (hβt₁ : β t < 1) (hα : alphaBar β (t - 1) ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
        √(1 - alphaBar β t) y) =
      (√(1 - β t))⁻¹ • (y + β t • noisyScore μ₀ √(alphaBar β t) √(1 - alphaBar β t) y) := by
  have hm := sqrt_alphaBar_div_sqrt_alphaBar hβ ht hα
  have hv := transitionVariance_sqrt_alphaBar hβ ht
  have hc₁ : √(alphaBar β (t - 1)) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (alphaBar_nonneg (fun s hs ↦ (hβ s hs).2) _) hα.symm)
  have hc₂ : √(alphaBar β t) ≠ 0 := by
    rw [← div_mul_cancel₀ √(alphaBar β t) hc₁, hm]
    exact mul_ne_zero (Real.sqrt_ne_zero'.2 (sub_pos.2 hβt₁)) hc₁
  have hlt : (√(alphaBar β t) / √(alphaBar β (t - 1))) ^ 2 * √(1 - alphaBar β (t - 1)) ^ 2 <
      √(1 - alphaBar β t) ^ 2 := by
    rw [hm]
    linarith
  rw [integral_id_backwardKernel hc₁ hc₂ hlt y, hm, hv]

/-! ### The variance-preserving path on a grid of times -/

/-- The discrete noise schedule of the variance-preserving path with continuous-time schedule `β`
observed on the grid of times `τ`: the noise level of step `k` is
`1 - exp (-∫_{τ (k - 1)}^{τ k} β)`.
The noising kernel `noiseKernel (1 - vpGridSchedule β τ k)` is the transition kernel of the
variance-preserving path from time `τ (k - 1)` to time `τ k`
(`TauCeti.Probability.gaussianKernel_vpSignal_div_eq_noiseKernel`). -/
def vpGridSchedule (β : ℝ → ℝ) (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - Real.exp (-∫ u in τ (k - 1)..τ k, β u)

/-- Unfolding lemma for `vpGridSchedule`. -/
theorem vpGridSchedule_def (β : ℝ → ℝ) (τ : ℕ → ℝ) (k : ℕ) :
    vpGridSchedule β τ k = 1 - Real.exp (-∫ u in τ (k - 1)..τ k, β u) :=
  (rfl)

variable {β : ℝ → ℝ} {τ : ℕ → ℝ}

/-- The noise level of a step of the grid schedule is below `1`. -/
theorem vpGridSchedule_lt_one (k : ℕ) : vpGridSchedule β τ k < 1 :=
  sub_lt_self _ (Real.exp_pos _)

/-- Where `∫_{τ (k - 1)}^{τ k} β > 0`, the noise level of step `k` of the grid schedule is
positive. -/
theorem vpGridSchedule_pos {k : ℕ} (h : 0 < ∫ u in τ (k - 1)..τ k, β u) :
    0 < vpGridSchedule β τ k :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 h))

/-- **The cumulative signal level of the grid schedule.** If the grid starts at `τ 0 = 0` and
`β` is integrable between consecutive grid times up to `τ k`, then the cumulative signal level of
the grid schedule at step `k` is the squared signal level
`vpSignal β (τ k) ^ 2 = exp (-∫₀^{τ k} β)` of the variance-preserving path at time `τ k`. -/
theorem alphaBar_vpGridSchedule (hτ : τ 0 = 0) {k : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ k → IntervalIntegrable β volume (τ (j - 1)) (τ j)) :
    alphaBar (vpGridSchedule β τ) k = vpSignal β (τ k) ^ 2 := by
  induction k with
  | zero => rw [alphaBar_zero, hτ, vpSignal_zero, one_pow]
  | succ k ih =>
    have hk := h (k + 1) (by lia) le_rfl
    rw [Nat.add_sub_cancel] at hk
    -- The schedule is integrable on `[0, τ k]`, piece by piece.
    have hint : ∀ j ≤ k, IntervalIntegrable β volume 0 (τ j) := by
      intro j hj
      induction j with
      | zero => rw [hτ]
      | succ j ihj =>
        have hj' := h (j + 1) (by lia) (by lia)
        rw [Nat.add_sub_cancel] at hj'
        exact (ihj (by lia)).trans hj'
    rw [alphaBar_succ, ih fun j hj₁ hjk ↦ h j hj₁ (by lia), vpGridSchedule_def,
      Nat.add_sub_cancel, sub_sub_cancel, vpSignal_sq, vpSignal_sq, ← Real.exp_add, ← neg_add,
      intervalIntegral.integral_add_adjacent_intervals (hint k le_rfl) hk]

/-- **The reversed chain of the variance-preserving path on a grid.** Let the grid of times `τ`
start at `τ 0 = 0` with `∫_{τ (k - 1)}^{τ k} β > 0` for every step `k ≥ 1`. Then the backward
kernels of the variance-preserving path from time `τ k` to time `τ (k - 1)` are conditional laws of
the state at time `k - 1` given the state at time `k`, under the forward chain with the grid
schedule `vpGridSchedule β τ` started from a finite law `μ₀`. At `k = 1` the first level is
`(1, 0)`, and the backward kernel is the posterior law of the data. -/
theorem isReverseKernel_backwardKernel_vpSignal (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] (hτ : τ 0 = 0) (h : ∀ k, 1 ≤ k → 0 < ∫ u in τ (k - 1)..τ k, β u)
    (T : ℕ) :
    IsReverseKernel μ₀ (vpGridSchedule β τ) T fun k ↦
      backwardKernel μ₀ (vpSignal β (τ (k - 1))) (vpNoise β (τ (k - 1))) (vpSignal β (τ k))
        (vpNoise β (τ k)) := by
  have hβ : ∀ s, 1 ≤ s → 0 ≤ vpGridSchedule β τ s ∧ vpGridSchedule β τ s ≤ 1 :=
    fun s hs ↦ ⟨(vpGridSchedule_pos (h s hs)).le, (vpGridSchedule_lt_one s).le⟩
  -- At every grid time the level of the path is the level of the forward chain.
  have hlevel : ∀ k, vpSignal β (τ k) = √(alphaBar (vpGridSchedule β τ) k) ∧
      vpNoise β (τ k) = √(1 - alphaBar (vpGridSchedule β τ) k) := by
    intro k
    rw [alphaBar_vpGridSchedule hτ fun j hj _ ↦
        intervalIntegral.intervalIntegrable_of_integral_ne_zero (h j hj).ne',
      Real.sqrt_sq (vpSignal_pos β _).le,
      vpNoise_def]
    exact ⟨rfl, rfl⟩
  have hrev := isReverseKernel_backwardKernel μ₀ hβ (T := T)
    (fun t ht _ ↦ (vpGridSchedule_pos (h t ht)).ne')
    (alphaBar_pos (fun s _ ↦ vpGridSchedule_lt_one s) _).ne'
  simpa only [← (hlevel _).1, ← (hlevel _).2] using hrev

end TauCeti.Probability
