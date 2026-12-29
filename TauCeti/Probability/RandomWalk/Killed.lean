/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Data.Nat.RevPrefix
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Process.Filtration.Draw
public import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Real random walks killed on leaving a half-line

A real random walk is realised on the space `ℕ → ℝ` of increment sequences, carrying the
product `Measure.infinitePi (fun _ ↦ μ)` of the increment law `μ`. Started at `x`, its position
at time `n` is `position x n w = x + w 0 + ⋯ + w (n - 1)`. The walk is *killed* when it leaves
the half-line `allowed strict`, which is `[0, ∞)` for the closed test (`strict = false`) and
`(0, ∞)` for the strict test (`strict = true`); the start itself is never tested. The event
`survives strict x n` that the positions at times `1, …, n` are allowed, and the endpoint
measure `μ.killedWalk strict x n` of the walk on that event, are the basic objects in the study of
random walks conditioned to stay positive: their total mass is the survival probability
`μ.survivalProb strict x n`, and normalising them by it gives the conditioned endpoint laws.

The killed endpoint measures form a Markov semigroup of subprobability kernels. The one-step
kernel `μ.killedStep strict` moves from `x` to `x + z`, with `z` of law `μ`, and discards the
mass that leaves the half-line. Splitting off the first increment shows that its `n`-th power
in the monoid of kernels on `ℝ` is the killed endpoint measure after `n` steps
(`MeasureTheory.Measure.killedStep_pow_apply`). The Chapman–Kolmogorov equation for the
killed walk therefore follows from the one for kernel powers.

Under the standing hypothesis of the theory of walks conditioned to stay positive,
`MeasureTheory.Measure.CenteredFiniteVariance`, the increments are positive with positive
probability (`MeasureTheory.Measure.CenteredFiniteVariance.measure_Ioi_pos`), so the walk started
at any `x ≥ 0` survives every finite horizon with positive probability.

Reversing the order of the first `n` increments preserves their product law and turns the walk
at time `j ≤ n` into the displacement of the original walk between the times `n - j` and `n`;
negating the increments reflects the walk. These are the path transformations behind the
fluctuation identities for ladder variables.

## Main declarations

* `TauCeti.Probability.RandomWalk.position`, `TauCeti.Probability.RandomWalk.allowed`,
  `TauCeti.Probability.RandomWalk.survives`: positions, the allowed half-line and the
  survival event.
* `TauCeti.Probability.RandomWalk.pastSteps`, `TauCeti.Probability.RandomWalk.adapted_position`:
  the filtration of past increments, to which the positions are adapted.
* `TauCeti.Probability.RandomWalk.splitWindow`: closed survival with a raised barrier after a
  fraction of the horizon and a prescribed final window.
* `TauCeti.Probability.RandomWalk.mem_survives_succ`,
  `TauCeti.Probability.RandomWalk.mem_survives_succ'`: the survival event before the last step
  and after the first step.
* `MeasureTheory.Measure.killedWalk`, `MeasureTheory.Measure.survivalProb`: the killed
  endpoint measure and the survival probability.
* `MeasureTheory.Measure.killedWalk_succ_apply`: the first-step decomposition.
* `MeasureTheory.Measure.killedStep`, `MeasureTheory.Measure.killedStep_pow_apply`: the
  one-step killed kernel, whose powers are the killed endpoint measures.
* `MeasureTheory.Measure.killedWalk_add_apply`, `MeasureTheory.Measure.lintegral_killedWalk_add`:
  the Chapman–Kolmogorov equation, for sets and for nonnegative functions.
* `TauCeti.Probability.RandomWalk.position_reversePrefix`,
  `TauCeti.Probability.RandomWalk.position_neg`: the walk after reversing the first increments
  (`Nat.reversePrefix`, which preserves their law by `TauCeti.measurePreserving_reversePrefix`)
  and after reflecting them.
* `TauCeti.Probability.RandomWalk.neg_mem_survives_not_iff`: the reflected walk survives under
  the other test exactly when the original walk stays outside the allowed half-line.
* `MeasureTheory.Measure.infinitePi_map_position`: the position process is the Markov chain of
  the additive walk.
* `MeasureTheory.Measure.survivalProb_pos`: from a nonnegative start, every finite horizon is
  survived with positive probability as soon as positive increments are possible.

## References

* F. Caravenna, *A local limit theorem for random walks conditioned to stay positive*,
  arXiv:math/0406182v2.
* P. Boutaud and P. Maillard, *A revisited proof of the Seneta–Heyde norming for branching
  random walks under optimal assumptions*, arXiv:1902.05330v3, Appendix A.
* Z. Shi, *Branching Random Walks*, Lecture Notes in Mathematics 2151, Springer, 2015,
  Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability.RandomWalk

/-! ### Positions and survival events -/

/-- The position at time `n` of the walk started at `x` whose increments are the coordinates of
`w`: `x + w 0 + ⋯ + w (n - 1)`. -/
def position (x : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  x + partialSum (fun i (u : ℕ → ℝ) ↦ u i) n w

theorem position_eq_add_sum (x : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    position x n w = x + ∑ i ∈ Finset.range n, w i := by
  rw [position, partialSum_apply]

@[simp]
theorem position_zero (x : ℝ) (w : ℕ → ℝ) : position x 0 w = x := by
  simp [position_eq_add_sum]

/-- The position after one more step adds the next increment. -/
theorem position_succ (x : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    position x (n + 1) w = position x n w + w n := by
  simp [position_eq_add_sum, Finset.sum_range_succ, add_assoc]

/-- After the first step, the walk is the walk started at `x + w 0` with the shifted
increments. -/
theorem position_succ' (x : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    position (x + w 0) n (fun i ↦ w (i + 1)) = position x (n + 1) w := by
  simp [position_eq_add_sum, Finset.sum_range_succ', add_assoc, add_comm (w 0)]

/-- Changing the start translates the walk. -/
theorem position_eq_add_position_zero_left (x : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    position x n w = x + position 0 n w := by
  simp [position_eq_add_sum]

/-- The displacement of the walk over the `n` steps after time `m` is the position at time `n` of
the walk started at zero whose increments are those from time `m` on. -/
theorem position_add_sub_position (x : ℝ) (m n : ℕ) (w : ℕ → ℝ) :
    position x (m + n) w - position x m w = position 0 n ((shift ℝ)^[m] w) := by
  simp only [position_eq_add_sum, sum_range_add_eq_add_sum_shift_iterate]
  ring

/-- The position is jointly measurable in the start and the increments. -/
@[fun_prop]
theorem measurable_position (n : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦ position p.1 n p.2 := by
  simp only [position_eq_add_sum]
  fun_prop

@[fun_prop]
theorem measurable_position_right (x : ℝ) (n : ℕ) : Measurable (position x n) :=
  (measurable_position n).comp measurable_prodMk_left

/-- The filtration of past increments: at time `n` the increments `w 0, …, w (n - 1)`, which
determine the positions up to time `n`, are known. -/
abbrev pastSteps : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  drawFiltration (fun i (w : ℕ → ℝ) ↦ w i) measurable_pi_apply

/-- The position at time `n` is known at time `n`. -/
theorem adapted_position (x : ℝ) : Adapted pastSteps (position x) := by
  intro n
  simp only [funext (position_eq_add_sum x n)]
  exact measurable_const.add (Finset.measurable_sum _ fun i hi ↦
    measurable_drawFiltration measurable_pi_apply (Finset.mem_range.1 hi))

/-- The half-line in which the walk must stay at positive times: `[0, ∞)` for the closed test
and `(0, ∞)` for the strict test. -/
def allowed (strict : Bool) : Set ℝ :=
  if strict then Ioi 0 else Ici 0

@[simp]
theorem allowed_true : allowed true = Ioi 0 := (rfl)

@[simp]
theorem allowed_false : allowed false = Ici 0 := (rfl)

theorem measurableSet_allowed (strict : Bool) : MeasurableSet (allowed strict) := by
  cases strict <;> simp [measurableSet_Ioi, measurableSet_Ici]

theorem Ioi_subset_allowed (strict : Bool) : Ioi (0 : ℝ) ⊆ allowed strict := by
  cases strict <;> simp

theorem allowed_subset_Ici (strict : Bool) : allowed strict ⊆ Ici 0 := by
  cases strict <;> simp

theorem isUpperSet_allowed (strict : Bool) : IsUpperSet (allowed strict) := by
  cases strict <;> simp [IsUpperSet.Ioi, IsUpperSet.Ici]

/-- The complement of the allowed half-line, `(-∞, 0)` or `(-∞, 0]`, is closed under addition. -/
theorem add_notMem_allowed {strict : Bool} {a b : ℝ} (ha : a ∉ allowed strict)
    (hb : b ∉ allowed strict) : a + b ∉ allowed strict := by
  cases strict <;> simp_all <;> linarith

/-- Subtracting an allowed value from a value outside the allowed half-line stays outside it. -/
theorem sub_notMem_allowed {strict : Bool} {a b : ℝ} (ha : a ∉ allowed strict)
    (hb : b ∈ allowed strict) : a - b ∉ allowed strict := by
  cases strict <;> simp_all <;> linarith

/-- Reflection exchanges the complement of one allowed half-line with the other half-line:
`-a ∈ (0, ∞)` exactly when `a ∉ [0, ∞)`, and `-a ∈ [0, ∞)` exactly when `a ∉ (0, ∞)`. -/
theorem neg_mem_allowed_not {strict : Bool} {a : ℝ} :
    -a ∈ allowed (!strict) ↔ a ∉ allowed strict := by
  cases strict <;> simp

/-- The event that the walk started at `x` is in the allowed half-line at each of the times
`1, …, n`. The start is not tested. -/
def survives (strict : Bool) (x : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {w | ∀ j ∈ Icc 1 n, position x j w ∈ allowed strict}

@[simp]
theorem mem_survives {strict : Bool} {x : ℝ} {n : ℕ} {w : ℕ → ℝ} :
    w ∈ survives strict x n ↔ ∀ j ∈ Icc 1 n, position x j w ∈ allowed strict :=
  Iff.rfl

@[simp]
theorem survives_zero (strict : Bool) (x : ℝ) : survives strict x 0 = univ := by
  ext w
  simp only [mem_survives, mem_univ, iff_true]
  intro j hj
  exact absurd hj.2 (by have := hj.1; omega)

/-- A path survives `n + 1` steps exactly when it survives `n` steps and its position at time
`n + 1` is in the allowed half-line. -/
theorem mem_survives_succ {strict : Bool} {x : ℝ} {n : ℕ} {w : ℕ → ℝ} :
    w ∈ survives strict x (n + 1) ↔
      w ∈ survives strict x n ∧ position x (n + 1) w ∈ allowed strict := by
  simp only [mem_survives]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, by have := hj.2; omega⟩, h _ ⟨by omega, le_rfl⟩⟩, ?_⟩
  rintro ⟨h1, h2⟩ j hj
  rcases Nat.le_succ_iff.1 hj.2 with hjn | rfl
  exacts [h1 j ⟨hj.1, hjn⟩, h2]

/-- A path survives `n + 1` steps from `x` exactly when its first step lands in the allowed
half-line and the shifted path survives `n` steps from there. -/
theorem mem_survives_succ' {strict : Bool} {x : ℝ} {n : ℕ} {w : ℕ → ℝ} :
    w ∈ survives strict x (n + 1) ↔
      x + w 0 ∈ allowed strict ∧ (fun i ↦ w (i + 1)) ∈ survives strict (x + w 0) n := by
  simp only [mem_survives, mem_Icc]
  constructor
  · intro h
    refine ⟨by simpa [position_eq_add_sum] using h 1 ⟨le_rfl, by omega⟩, fun j hj ↦ ?_⟩
    rw [position_succ']
    exact h (j + 1) ⟨by omega, by omega⟩
  · rintro ⟨h0, h⟩ j ⟨hj1, hjn⟩
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases j.eq_zero_or_pos with rfl | hj
    · simpa [position_eq_add_sum] using h0
    · rw [← position_succ']
      exact h j ⟨hj, by omega⟩

/-- A surviving walk started in `[0, ∞)` ends in `[0, ∞)`. -/
theorem position_nonneg_of_mem_survives {strict : Bool} {x : ℝ} {n : ℕ} {w : ℕ → ℝ}
    (hx : 0 ≤ x) (hw : w ∈ survives strict x n) : 0 ≤ position x n w := by
  cases n with
  | zero => simpa using hx
  | succ n => exact allowed_subset_Ici strict (mem_survives_succ.1 hw).2

/-- Surviving more steps is a smaller event. -/
theorem antitone_survives (strict : Bool) (x : ℝ) : Antitone (survives strict x) :=
  fun _ _ hmn _ hw j hj ↦ hw j ⟨hj.1, hj.2.trans hmn⟩

/-- The survival event is jointly measurable in the start and the increments. -/
theorem measurableSet_survives_prod (strict : Bool) (n : ℕ) :
    MeasurableSet {p : ℝ × (ℕ → ℝ) | p.2 ∈ survives strict p.1 n} := by
  simp only [mem_survives, ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurable_position j (measurableSet_allowed strict)

theorem measurableSet_survives (strict : Bool) (x : ℝ) (n : ℕ) :
    MeasurableSet (survives strict x n) :=
  measurable_prodMk_left (measurableSet_survives_prod strict n)

/-- Survival up to time `n` is known at time `n`. -/
theorem measurableSet_pastSteps_survives (strict : Bool) (x : ℝ) (n : ℕ) :
    MeasurableSet[pastSteps n] (survives strict x n) := by
  have : survives strict x n = ⋂ j ∈ Icc 1 n, position x j ⁻¹' allowed strict := by
    ext w
    simp [mem_survives]
  rw [this]
  exact .biInter (to_countable _) fun j hj ↦ pastSteps.mono hj.2 _
    (adapted_position x j (measurableSet_allowed strict))

/-- Closed survival through time `n` from `x`, with the raised barrier `y` at every time `j`
with `q * n < j ≤ n` and the final position in `[y + a, y + b]`. -/
def splitWindow (q x y a b : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {w | w ∈ survives false x n ∧ (∀ j : ℕ, q * n < j → j ≤ n → y ≤ position x j w) ∧
    position x n w ∈ Icc (y + a) (y + b)}

@[simp]
theorem mem_splitWindow {q x y a b : ℝ} {n : ℕ} {w : ℕ → ℝ} :
    w ∈ splitWindow q x y a b n ↔ w ∈ survives false x n ∧
      (∀ j : ℕ, q * n < j → j ≤ n → y ≤ position x j w) ∧
      position x n w ∈ Icc (y + a) (y + b) :=
  Iff.rfl

theorem splitWindow_subset_survives (q x y a b : ℝ) (n : ℕ) :
    splitWindow q x y a b n ⊆ survives false x n :=
  fun _ hw ↦ hw.1

/-- The split-window event is jointly measurable in the start and the increments. -/
theorem measurableSet_splitWindow_prod (q y a b : ℝ) (n : ℕ) :
    MeasurableSet {p : ℝ × (ℕ → ℝ) | p.2 ∈ splitWindow q p.1 y a b n} := by
  simp only [mem_splitWindow, ofPred_and]
  refine (measurableSet_survives_prod false n).inter (MeasurableSet.inter ?_
    (measurable_position n measurableSet_Icc))
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le measurable_const (measurable_position j)

theorem measurableSet_splitWindow (q x y a b : ℝ) (n : ℕ) :
    MeasurableSet (splitWindow q x y a b n) :=
  measurable_prodMk_left (measurableSet_splitWindow_prod q y a b n)

/-! ### Reversal and reflection of increments -/

/-- After reversing the first `n` increments, the walk at time `j ≤ n` has moved by the
displacement of the original walk between the times `n - j` and `n`. -/
theorem position_reversePrefix (x : ℝ) {j n : ℕ} (hj : j ≤ n) (w : ℕ → ℝ) :
    position x j (n.reversePrefix w) = x + (position 0 n w - position 0 (n - j) w) := by
  have h := partialSum_reflect (fun i (u : ℕ → ℝ) ↦ u i) hj w
  simp only [partialSum_apply] at h
  rw [position_eq_add_sum, position_eq_add_sum, position_eq_add_sum, zero_add, zero_add, ← h]
  refine congrArg (x + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Nat.reversePrefix_apply_of_lt ((Finset.mem_range.mp hi).trans_le hj)]

/-- Negating the start and the increments negates every position. This path identity is what
compares the walk with increments of law `μ` to the walk with increments of the reflected law
`μ.neg`. -/
theorem position_neg (x : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    position (-x) n (fun i ↦ -w i) = -position x n w := by
  simp only [position_eq_add_sum, Finset.sum_neg_distrib]
  abel

/-- Negating the start and the increments, the walk survives `n` steps under the other test
exactly when the original walk is outside the allowed half-line at each of the times `1, …, n`. -/
theorem neg_mem_survives_not_iff {strict : Bool} {x : ℝ} {n : ℕ} {w : ℕ → ℝ} :
    (fun i ↦ -w i) ∈ survives (!strict) (-x) n ↔
      ∀ j ∈ Icc 1 n, position x j w ∉ allowed strict := by
  simp only [mem_survives]
  refine forall₂_congr fun j _ ↦ ?_
  rw [position_neg x j w, neg_mem_allowed_not]

end TauCeti.Probability.RandomWalk

namespace MeasureTheory.Measure

open TauCeti.Probability TauCeti.Probability.RandomWalk

variable (μ : Measure ℝ)

/-! ### The killed endpoint measures -/

/-- The endpoint measure after `n` steps of the walk with increment law `μ` started at `x`,
killed when it leaves the allowed half-line: the law of the position at time `n` restricted to
the survival event. -/
def killedWalk (strict : Bool) (x : ℝ) (n : ℕ) : Measure ℝ :=
  ((infinitePi fun _ : ℕ ↦ μ).restrict (survives strict x n)).map (position x n)

/-- The probability that the walk with increment law `μ` started at `x` survives `n` steps. -/
def survivalProb (strict : Bool) (x : ℝ) (n : ℕ) : ℝ :=
  (infinitePi fun _ : ℕ ↦ μ).real (survives strict x n)

variable {μ}

theorem killedWalk_def (strict : Bool) (x : ℝ) (n : ℕ) :
    μ.killedWalk strict x n =
      ((infinitePi fun _ : ℕ ↦ μ).restrict (survives strict x n)).map (position x n) :=
  (rfl)

theorem survivalProb_def (strict : Bool) (x : ℝ) (n : ℕ) :
    μ.survivalProb strict x n = (infinitePi fun _ : ℕ ↦ μ).real (survives strict x n) :=
  (rfl)

theorem killedWalk_apply (strict : Bool) (x : ℝ) (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.killedWalk strict x n A =
      infinitePi (fun _ : ℕ ↦ μ) (survives strict x n ∩ position x n ⁻¹' A) := by
  rw [killedWalk_def, map_apply (measurable_position_right x n) hA, restrict_apply
    (measurable_position_right x n hA), inter_comm]

/-- The total mass of the killed endpoint measure is the probability of survival. -/
theorem killedWalk_apply_univ (strict : Bool) (x : ℝ) (n : ℕ) :
    μ.killedWalk strict x n univ = infinitePi (fun _ : ℕ ↦ μ) (survives strict x n) := by
  rw [killedWalk_apply strict x n MeasurableSet.univ]
  simp

theorem survivalProb_eq_measureReal_killedWalk (strict : Bool) (x : ℝ) (n : ℕ) :
    μ.survivalProb strict x n = (μ.killedWalk strict x n).real univ := by
  rw [survivalProb_def, measureReal_def, measureReal_def, killedWalk_apply_univ]

/-- If `μ` is not a probability measure, the product measure vanishes and so does every killed
endpoint measure. -/
private theorem killedWalk_of_not_isProbabilityMeasure (hμ : ¬ IsProbabilityMeasure μ)
    (strict : Bool) (x : ℝ) (n : ℕ) : μ.killedWalk strict x n = 0 := by
  rw [killedWalk_def, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
    (fun h ↦ hμ (h 0))]
  simp

instance isFiniteMeasure_killedWalk (strict : Bool) (x : ℝ) (n : ℕ) :
    IsFiniteMeasure (μ.killedWalk strict x n) := by
  by_cases hμ : IsProbabilityMeasure μ
  · rw [killedWalk_def]
    infer_instance
  · rw [killedWalk_of_not_isProbabilityMeasure hμ]
    infer_instance

/-- The killed endpoint measures are subprobability measures. -/
theorem killedWalk_apply_le_one (strict : Bool) (x : ℝ) (n : ℕ) (A : Set ℝ) :
    μ.killedWalk strict x n A ≤ 1 := by
  by_cases hμ : IsProbabilityMeasure μ
  · exact (measure_mono (subset_univ A)).trans (killedWalk_apply_univ strict x n ▸ prob_le_one)
  · simp [killedWalk_of_not_isProbabilityMeasure hμ]

@[simp]
theorem killedWalk_zero [IsProbabilityMeasure μ] (strict : Bool) (x : ℝ) :
    μ.killedWalk strict x 0 = dirac x := by
  have hpos : position x 0 = fun _ ↦ x := funext (position_zero x)
  simp [killedWalk_def, hpos, map_const]

/-- **First-step decomposition.** The walk survives `n + 1` steps from `x` and ends in `A`
exactly when its first step `z` keeps it allowed and the walk restarted at `x + z` survives `n`
steps and ends in `A`; the first increment is independent of the later ones. -/
theorem killedWalk_succ_apply (strict : Bool) (x : ℝ) (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    μ.killedWalk strict x (n + 1) A =
      ∫⁻ z, (allowed strict).indicator (fun y ↦ μ.killedWalk strict y n A) (x + z) ∂μ := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · simp [killedWalk_of_not_isProbabilityMeasure hμ]
  -- The event, as a set of pairs (first increment, later increments).
  set S : Set (ℝ × (ℕ → ℝ)) :=
    {p | x + p.1 ∈ allowed strict ∧ p.2 ∈ survives strict (x + p.1) n ∧
      position (x + p.1) n p.2 ∈ A} with hS_def
  have hshift : Measurable fun p : ℝ × (ℕ → ℝ) ↦ (x + p.1, p.2) := by fun_prop
  have hS : MeasurableSet S :=
    (measurable_const_add x |>.comp measurable_fst <| measurableSet_allowed strict).inter
      ((hshift (measurableSet_survives_prod strict n)).inter
        ((measurable_position n).comp hshift hA))
  have hpre : survives strict x (n + 1) ∩ position x (n + 1) ⁻¹' A =
      (fun w : ℕ → ℝ ↦ (w 0, fun i ↦ w (i + 1))) ⁻¹' S := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hS_def, mem_survives_succ',
      position_succ']
    tauto
  rw [killedWalk_apply strict x (n + 1) hA, hpre, ← map_apply (by fun_prop) hS,
    TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ, prod_apply hS]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : x + z ∈ allowed strict
  · rw [indicator_of_mem hz, killedWalk_apply strict (x + z) n hA]
    congr 1
    ext v
    simp [hS_def, hz]
  · rw [indicator_of_notMem hz]
    convert measure_empty (μ := infinitePi fun _ : ℕ ↦ μ)
    ext v
    simp [hS_def, hz]

/-! ### The one-step killed kernel and Chapman–Kolmogorov -/

variable (μ) in
/-- The one-step kernel of the killed walk: from `x`, move to `x + z` with `z` of law `μ`, and
discard the mass outside the allowed half-line. -/
def killedStep (strict : Bool) : Kernel ℝ ℝ :=
  μ.additiveWalk.restrict (measurableSet_allowed strict)

theorem killedStep_apply [SFinite μ] (strict : Bool) (x : ℝ) :
    μ.killedStep strict x = (μ.map (x + ·)).restrict (allowed strict) := by
  rw [killedStep, Kernel.restrict_apply, additiveWalk_apply]

theorem killedStep_apply' [SFinite μ] (strict : Bool) (x : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    μ.killedStep strict x A = μ ((x + ·) ⁻¹' (A ∩ allowed strict)) := by
  rw [killedStep, Kernel.restrict_apply' _ _ _ hA,
    additiveWalk_apply' μ x (hA.inter (measurableSet_allowed strict))]

/-- A killed step ends in `[0, ∞)`. -/
theorem ae_nonneg_killedStep (strict : Bool) (x : ℝ) : ∀ᵐ y ∂μ.killedStep strict x, 0 ≤ y := by
  rw [killedStep, Kernel.restrict_apply]
  exact (ae_restrict_mem (measurableSet_allowed strict)).mono fun _ hy ↦
    allowed_subset_Ici strict hy

instance isFiniteKernel_killedStep [IsFiniteMeasure μ] (strict : Bool) :
    IsFiniteKernel (μ.killedStep strict) := by
  rw [killedStep]
  infer_instance

/-- The `n`-th power of the one-step killed kernel is the killed endpoint measure after `n`
steps. -/
theorem killedStep_pow_apply [IsProbabilityMeasure μ] (strict : Bool) (n : ℕ) (x : ℝ) :
    (μ.killedStep strict ^ n) x = μ.killedWalk strict x n := by
  induction n generalizing x with
  | zero => rw [pow_zero, Kernel.one_apply, killedWalk_zero]
  | succ n ih =>
    ext A hA
    have hB := measurableSet_allowed strict
    have hm : Measurable fun y ↦ μ.killedWalk strict y n A := by
      simpa only [ih] using Kernel.measurable_coe (μ.killedStep strict ^ n) hA
    rw [pow_succ, Kernel.mul_def, Kernel.comp_apply' _ _ _ hA, killedWalk_succ_apply strict x n hA]
    simp only [ih]
    rw [killedStep, Kernel.restrict_apply, ← lintegral_indicator hB,
      lintegral_additiveWalk μ x (hm.indicator hB)]

/-- The killed walk after one step: its endpoint is `x + z` with `z` of law `μ`, restricted to
the allowed half-line. -/
theorem killedWalk_one [IsProbabilityMeasure μ] (strict : Bool) (x : ℝ) :
    μ.killedWalk strict x 1 = μ.killedStep strict x := by
  rw [← killedStep_pow_apply, pow_one]

theorem killedWalk_one_apply [IsProbabilityMeasure μ] (strict : Bool) (x : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    μ.killedWalk strict x 1 A = μ ((x + ·) ⁻¹' (A ∩ allowed strict)) := by
  rw [killedWalk_one, killedStep_apply' strict x hA]

/-- The killed endpoint measure of a fixed set depends measurably on the start. -/
theorem measurable_killedWalk_apply (strict : Bool) (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun x ↦ μ.killedWalk strict x n A := by
  by_cases hμ : IsProbabilityMeasure μ
  · simp_rw [← killedStep_pow_apply]
    exact Kernel.measurable_coe _ hA
  · simp [killedWalk_of_not_isProbabilityMeasure hμ]

/-- **Chapman–Kolmogorov equation** for the killed walk. -/
theorem killedWalk_add_apply (strict : Bool) (x : ℝ) (m n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    μ.killedWalk strict x (m + n) A =
      ∫⁻ y, μ.killedWalk strict y n A ∂μ.killedWalk strict x m := by
  by_cases hμ : IsProbabilityMeasure μ
  · simp_rw [← killedStep_pow_apply]
    exact Kernel.pow_add_apply_eq_lintegral _ m n x hA
  · simp [killedWalk_of_not_isProbabilityMeasure hμ]

/-- **Chapman–Kolmogorov equation** for the killed walk, integrated against a nonnegative
measurable function. -/
theorem lintegral_killedWalk_add (strict : Bool) (x : ℝ) (m n : ℕ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂μ.killedWalk strict x (m + n) =
      ∫⁻ y, ∫⁻ z, f z ∂μ.killedWalk strict y n ∂μ.killedWalk strict x m := by
  by_cases hμ : IsProbabilityMeasure μ
  · simp_rw [← killedStep_pow_apply]
    rw [add_comm, pow_add, Kernel.mul_def, Kernel.lintegral_comp _ _ _ hf]
  · simp [killedWalk_of_not_isProbabilityMeasure hμ]

/-! ### Survival probabilities -/

theorem survivalProb_nonneg (strict : Bool) (x : ℝ) (n : ℕ) : 0 ≤ μ.survivalProb strict x n :=
  measureReal_nonneg

theorem survivalProb_le_one (strict : Bool) (x : ℝ) (n : ℕ) : μ.survivalProb strict x n ≤ 1 := by
  rw [survivalProb_eq_measureReal_killedWalk, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using killedWalk_apply_le_one ..)

@[simp]
theorem survivalProb_zero [IsProbabilityMeasure μ] (strict : Bool) (x : ℝ) :
    μ.survivalProb strict x 0 = 1 := by
  simp [survivalProb_def]

/-- Surviving longer is less likely. -/
theorem antitone_survivalProb (strict : Bool) (x : ℝ) : Antitone (μ.survivalProb strict x) := by
  intro m n hmn
  by_cases hμ : IsProbabilityMeasure μ
  · exact measureReal_mono (antitone_survives strict x hmn)
  · simp [survivalProb_def, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) (fun h ↦ hμ (h 0))]

/-- **Positive survival probability.** If increments are positive with positive probability,
the walk started at `x ≥ 0` survives each finite horizon with positive probability, under
either test: it suffices that all of the first `n` increments are positive. -/
theorem survivalProb_pos [IsProbabilityMeasure μ] (h : 0 < μ (Ioi 0)) (strict : Bool) {x : ℝ}
    (hx : 0 ≤ x) (n : ℕ) : 0 < μ.survivalProb strict x n := by
  have hsub : (↑(Finset.range n) : Set ℕ).pi (fun _ ↦ Ioi (0 : ℝ)) ⊆ survives strict x n := by
    intro w hw j hj
    apply Ioi_subset_allowed strict
    rw [position_eq_add_sum, mem_Ioi]
    have hpos : 0 < ∑ i ∈ Finset.range j, w i := by
      refine Finset.sum_pos (fun i hi ↦ hw i ?_) (Finset.nonempty_range_iff.mpr ?_)
      · simp only [Finset.coe_range, mem_Iio, Finset.mem_range] at hi ⊢
        exact hi.trans_le hj.2
      · have := hj.1
        omega
    linarith
  have hpi : 0 < infinitePi (fun _ : ℕ ↦ μ) ((↑(Finset.range n) : Set ℕ).pi fun _ ↦ Ioi 0) := by
    rw [TauCeti.infinitePi_pi', Finset.prod_const]
    exact ENNReal.pow_pos h _
  rw [survivalProb_def, measureReal_def]
  exact ENNReal.toReal_pos (hpi.trans_le (measure_mono hsub)).ne' (measure_ne_top _ _)

/-! ### The position process as a Markov chain -/

/-- Under the product law of the increments, the positions of the walk started at `x` form the
Markov chain started at `x` whose transition kernel adds an increment of law `μ`. By
`TauCeti.Probability.hasLaw_markovChainLaw_partialSums`, the same holds for partial sums of any
independent increments with common law `μ`. -/
theorem infinitePi_map_position [IsProbabilityMeasure μ] (x : ℝ) :
    (infinitePi fun _ : ℕ ↦ μ).map (fun w n ↦ position x n w) =
      markovChainLaw (dirac x) μ.additiveWalk := by
  have h := hasLaw_markovChainLaw_partialSums (U := fun i (w : ℕ → ℝ) ↦ w i)
    (iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, infinitePi_map_eval _ i⟩) x
  simpa [position_eq_add_sum] using h.map_eq

end MeasureTheory.Measure
