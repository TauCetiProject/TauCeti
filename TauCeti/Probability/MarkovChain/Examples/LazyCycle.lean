/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Kernel.Posterior
public import TauCeti.Probability.MarkovChain.Coupling.Coalescing
public import TauCeti.Probability.MarkovChain.Coupling.Mixing
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Kernel.Reversibility
import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# The lazy walk on the cycle

For `n ≥ 1` and `p` in the unit interval, `cycleWalk n p` is the lazy walk on `ZMod n`: from `x`
it stays put with probability `1/2`, steps to `x + 1` with probability `p/2` and to `x - 1` with
probability `(1 - p)/2`. It is the lazy version `ProbabilityTheory.Kernel.lazyKernel` of the
nearest-neighbour walk `cycleStep n p`, which steps to `x + 1` with probability `p` and to `x - 1`
with probability `1 - p`. Every row is a probability measure and the uniform law is stationary,
whatever `p` is. Under the uniform law, reversing `cycleStep n p` exchanges the probabilities
of the two directions, even when the two neighbours coincide. Once `n ≥ 3`, the lazy walk
is reversible for the uniform law only when `p = 1/2`.

The main result is the coupling bound `4 t d(t) ≤ n²` on the distance `d(t)` to the uniform law,
for every `t`, and its consequence `t_mix(1/4) ≤ n²`. The coupling `cycleWalkCoupling n p` moves
one of the two walkers, chosen by a fair coin, by a step of the walk, until they meet, after
which they move together. Under it the clockwise distance `y - x` performs a simple symmetric
walk until it is absorbed at `0`, so the potential `d (n - d)` of the distance `d = (y - x).val`
decreases by exactly `1` in expectation at every step before the walkers meet. Summing over the
first `t` steps, `t` times the probability that the walkers have not met by time `t` is at most
the initial potential, which is at most `n² / 4`.

## Main declarations

* `TauCeti.Probability.cycleStep`: the nearest-neighbour walk on `ZMod n` with drift parameter `p`.
* `TauCeti.Probability.cycleWalk`: its lazy version, the lazy walk on `ZMod n`.
* `TauCeti.Probability.cycleWalk_eq_lazyKernel`: `cycleWalk n p` is the lazy version of
  `cycleStep n p`.
* `TauCeti.Probability.cycleWalk_apply_singleton`: the transition probabilities.
* `TauCeti.Probability.cycleWalk_real_singleton`: the same, as real numbers, with the forward and
  backward steps `TauCeti.Probability.cycleWalk_real_singleton_add_one` and
  `TauCeti.Probability.cycleWalk_real_singleton_sub_one` on at least three states.
* `TauCeti.Probability.transitionMatrix_cycleStep` and
  `TauCeti.Probability.transitionMatrix_cycleWalk`: the transition matrices of both walks are
  circulant.
* `TauCeti.Probability.transitionMatrix_cycleWalk_mulVec`: one step of the walk on functions.
* `TauCeti.Probability.conductance_cycleWalk_half`: without drift, every edge of the cycle has
  weight `1 / (4 n)` under the uniform law.
* `TauCeti.Probability.cycleWalk_invariant_uniformOn`: the uniform law is stationary.
* `TauCeti.Probability.cycleStep_invariant_uniformOn`: the non-lazy walk also preserves this law.
* `TauCeti.Probability.posterior_cycleStep`: reversal replaces the drift parameter by `1 - p`.
* `TauCeti.Probability.cycleWalk_isReversible_uniformOn`: without drift, the walk is reversible
  for the uniform law.
* `TauCeti.Probability.cycleWalk_isReversible_uniformOn_iff`: for `n ≥ 3`, the walk is reversible
  for the uniform law exactly when `p = 1/2`.
* `TauCeti.Probability.cycleWalkCoupling`: the coupling that moves one walker chosen by a fair
  coin, until the walkers meet.
* `TauCeti.Probability.isMarkovCoupling_cycleWalkCoupling`: it is a Markovian coupling.
* `TauCeti.Probability.natCast_mul_measureReal_pow_cycleWalkCoupling_le`: from `(x, y)`, `t`
  times the probability that the walkers differ at time `t` is at most `d (n - d)`, where
  `d = (y - x).val`.
* `TauCeti.Probability.tvToStationary_cycleWalk_le`: `4 t d(t) ≤ n²`.
* `TauCeti.Probability.mixingTime_cycleWalk_le`: `t_mix(1/4) ≤ n²`.
* `TauCeti.Probability.tvToStationary_cycleWalk_eq_zero_of_le_two`: for `n ≤ 2`, `d(t) = 0` for
  every `t ≥ 1`.
* `TauCeti.Probability.cycleStep_reaches`: the non-lazy walk reaches every state from every state,
  for every `p`.
* `TauCeti.Probability.isIrreducible_cycleStep`, `TauCeti.Probability.isIrreducible_cycleWalk`: both
  walks are irreducible, for every drift.
* `TauCeti.Probability.meanHittingTime_dirac_cycleStep`: with uniform steps, the non-lazy walk has
  `E_x τ_y = k (n - k)`, where `k = (x - y).val`.
* `TauCeti.Probability.meanHittingTime_uniformOn_cycleStep`,
  `TauCeti.Probability.meanHittingTime_uniformOn_cycleWalk`: with uniform steps, from the uniform
  law `π`, the mean hitting time `E_π τ_y` is `(n² - 1) / 6` for the non-lazy walk and
  `(n² - 1) / 3` for the lazy walk.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 5.3.2 and Proposition 2.1.
  See also Example 1.22 for time reversal of the non-lazy walk.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory unitInterval Matrix
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable (n : ℕ) [NeZero n]

/-- The nearest-neighbour walk on the `n`-cycle `ZMod n`: from `x` it steps to `x + 1` with
probability `p` and to `x - 1` with probability `1 - p`. -/
def cycleStep (p : I) : Kernel (ZMod n) (ZMod n) :=
  Kernel.ofFunOfCountable fun x ↦ bernoulliMeasure (x + 1) (x - 1) p

/-- The lazy walk on the `n`-cycle `ZMod n`: from `x` it stays put with probability `1/2`, steps
to `x + 1` with probability `p/2` and to `x - 1` with probability `(1 - p)/2`. It is the lazy
version of the nearest-neighbour walk `cycleStep n p`. -/
def cycleWalk (p : I) : Kernel (ZMod n) (ZMod n) :=
  (cycleStep n p).lazyKernel

variable {n}

/-- A row of the nearest-neighbour walk on the cycle is the two-point law of its two
neighbours. -/
@[simp]
theorem cycleStep_apply (p : I) (x : ZMod n) :
    cycleStep n p x = bernoulliMeasure (x + 1) (x - 1) p := by
  rw [cycleStep, Kernel.ofFunOfCountable, Kernel.coe_mk]

/-- Every row of the nearest-neighbour walk on the cycle is a probability measure. -/
instance (p : I) : IsMarkovKernel (cycleStep n p) :=
  ⟨fun x ↦ by rw [cycleStep_apply]; infer_instance⟩

/-- The transition matrix of the nearest-neighbour walk on the cycle is circulant: its entry at
`(x, y)` depends only on `x - y`. The two terms are added, so the formula also covers `n ≤ 2`, where
the two neighbours coincide. -/
theorem transitionMatrix_cycleStep (p : I) :
    (cycleStep n p).transitionMatrix =
      circulant (Pi.single (-1) (p : ℝ) + Pi.single 1 (1 - p : ℝ)) := by
  ext x y
  have h₁ : x - y = -1 ↔ y = x + 1 := by constructor <;> intro h <;> linear_combination -h
  have h₂ : x - y = 1 ↔ y = x - 1 := by constructor <;> intro h <;> linear_combination -h
  rw [Kernel.transitionMatrix_apply, cycleStep_apply, measureReal_bernoulliMeasure_singleton]
  simp only [circulant_apply, Pi.add_apply, Pi.single_apply, h₁, h₂, add_apply,
    Finsupp.single_apply]

/-- The lazy walk on the cycle is the lazy version of the nearest-neighbour walk. -/
theorem cycleWalk_eq_lazyKernel (p : I) : cycleWalk n p = (cycleStep n p).lazyKernel := by
  rw [cycleWalk]

/-- The rows of the lazy walk on the cycle. -/
@[simp]
theorem cycleWalk_apply (p : I) (x : ZMod n) :
    cycleWalk n p x =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac x + (2⁻¹ : ℝ≥0∞) • bernoulliMeasure (x + 1) (x - 1) p := by
  rw [cycleWalk_eq_lazyKernel, Kernel.lazyKernel_apply, cycleStep_apply, smul_add]

/-- Every row of the lazy walk on the cycle is a probability measure. -/
instance (p : I) : IsMarkovKernel (cycleWalk n p) :=
  inferInstanceAs (IsMarkovKernel (cycleStep n p).lazyKernel)

/-- The transition probabilities of the lazy walk on the cycle. The three terms are added, so the
formula also covers `n ≤ 2`, where some of the states `x - 1`, `x` and `x + 1` coincide. -/
theorem cycleWalk_apply_singleton (p : I) (x y : ZMod n) :
    cycleWalk n p x {y} = (if x = y then 2⁻¹ else 0) +
      (if x + 1 = y then (2⁻¹ : ℝ≥0∞) * toNNReal p else 0) +
        (if x - 1 = y then (2⁻¹ : ℝ≥0∞) * toNNReal (σ p) else 0) := by
  simp [cycleWalk_apply, bernoulliMeasure_def, Pi.single_apply, eq_comm, add_assoc]

/-- The transition probabilities of the lazy walk on the cycle, as real numbers. As in
`cycleWalk_apply_singleton`, the three terms are added, so the formula also covers `n ≤ 2`. -/
theorem cycleWalk_real_singleton (p : I) (x y : ZMod n) :
    (cycleWalk n p x).real {y} = (if x = y then 2⁻¹ else 0) +
      (if x + 1 = y then (p : ℝ) / 2 else 0) + (if x - 1 = y then (1 - (p : ℝ)) / 2 else 0) := by
  have hp (a : ℝ≥0) : (2⁻¹ : ℝ≥0∞) * a ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
  rw [measureReal_def, cycleWalk_apply_singleton]
  split_ifs <;> simp [ENNReal.toReal_add, hp, div_eq_inv_mul, coe_symm_eq]

/-- On a cycle of at least three states, the lazy walk steps forward with probability `p/2`. -/
theorem cycleWalk_real_singleton_add_one (hn : 2 < n) (p : I) (x : ZMod n) :
    (cycleWalk n p x).real {x + 1} = (p : ℝ) / 2 := by
  have : Fact (2 < n) := ⟨hn⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h₁ := (succ_ne_self x).symm
  have h₂ := ZMod.sub_one_ne_add_one x
  rw [cycleWalk_real_singleton]
  simp [h₁, h₂]

/-- On a cycle of at least three states, the lazy walk steps backward with probability
`(1 - p)/2`. -/
theorem cycleWalk_real_singleton_sub_one (hn : 2 < n) (p : I) (x : ZMod n) :
    (cycleWalk n p x).real {x - 1} = (1 - (p : ℝ)) / 2 := by
  have : Fact (2 < n) := ⟨hn⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h₁ := (pred_ne_self x).symm
  have h₂ := (ZMod.sub_one_ne_add_one x).symm
  rw [cycleWalk_real_singleton]
  simp [h₁, h₂]

/-- The transition matrix of the lazy walk on the cycle is circulant: its entry at `(x, y)` depends
only on `x - y`. -/
theorem transitionMatrix_cycleWalk (p : I) :
    (cycleWalk n p).transitionMatrix = circulant
      (Pi.single 0 2⁻¹ + Pi.single (-1) (p / 2 : ℝ) + Pi.single 1 ((1 - p) / 2 : ℝ)) := by
  ext x y
  have h₀ : x - y = 0 ↔ x = y := sub_eq_zero
  have h₁ : x - y = -1 ↔ x + 1 = y := by constructor <;> intro h <;> linear_combination h
  have h₂ : x - y = 1 ↔ x - 1 = y := by constructor <;> intro h <;> linear_combination h
  rw [Kernel.transitionMatrix_apply, cycleWalk_real_singleton]
  simp only [circulant_apply, Pi.add_apply, Pi.single_apply, h₀, h₁, h₂]

/-- One step of the lazy walk on the cycle averages a function over the states `x`, `x + 1` and
`x - 1` with weights `1/2`, `p/2` and `(1 - p)/2`. -/
theorem transitionMatrix_cycleWalk_mulVec (p : I) (f : ZMod n → ℝ) :
    (cycleWalk n p).transitionMatrix *ᵥ f =
      fun x ↦ (f x + p * f (x + 1) + (1 - p) * f (x - 1)) / 2 := by
  ext x
  have hsingle (s : ZMod n) (c : ℝ) : (circulant (Pi.single s c) *ᵥ f) x = c * f (x - s) := by
    simp [mulVec, dotProduct, Pi.single_apply, sub_eq_iff_comm (a := x) (c := s)]
  rw [transitionMatrix_cycleWalk, circulant_add, circulant_add, add_mulVec, add_mulVec]
  simp only [Pi.add_apply, hsingle, sub_zero, sub_neg_eq_add]
  ring

/-- On a cycle of at least three states, every edge of the lazy walk without drift has weight
`1 / (4 n)` under the uniform law. -/
theorem conductance_cycleWalk_half (hn : 2 < n) {z w : ZMod n} (hw : w = z + 1 ∨ w = z - 1) :
    (uniformOn (Set.univ : Set (ZMod n))).real {z} * (cycleWalk n half z).real {w} =
      1 / (4 * n) := by
  rcases hw with rfl | rfl
  · rw [uniformOn_univ_real_singleton, ZMod.card, cycleWalk_real_singleton_add_one hn, coe_half]
    ring
  · rw [uniformOn_univ_real_singleton, ZMod.card, cycleWalk_real_singleton_sub_one hn, coe_half]
    ring

/-- The total mass that a translate `x ↦ x + c` of the cycle sends to a state is `1`. -/
private theorem sum_dirac_add_apply_singleton (c y : ZMod n) :
    ∑ x : ZMod n, Measure.dirac (x + c) {y} = 1 := by
  have h := Equiv.sum_comp (Equiv.addRight c) fun z ↦ Measure.dirac z {y}
  simp only [Equiv.coe_addRight] at h
  rw [h]
  simp [Set.indicator_apply]

/-- The uniform law on the cycle is stationary for the lazy walk, for every drift `p`. -/
theorem cycleWalk_invariant_uniformOn (p : I) :
    (cycleWalk n p).Invariant (uniformOn (Set.univ : Set (ZMod n))) := by
  rw [cycleWalk_eq_lazyKernel, Kernel.invariant_lazyKernel_iff]
  refine Kernel.invariant_iff_singleton.2 fun y ↦ ?_
  have hsum : ∑ x : ZMod n, cycleStep n p x {y} = 1 := by
    simp only [cycleStep_apply, bernoulliMeasure_def, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, sub_eq_add_neg,
      sum_dirac_add_apply_singleton]
    rw [← add_smul, toNNReal_add_toNNReal_symm, one_smul]
  simp [uniformOn_univ, tsum_fintype, ← Finset.mul_sum, hsum, -cycleStep_apply]

/-- The uniform law is stationary for the nearest-neighbour walk with any drift. -/
theorem cycleStep_invariant_uniformOn (p : I) :
    (cycleStep n p).Invariant (uniformOn Set.univ) := by
  simpa only [cycleWalk_eq_lazyKernel, Kernel.invariant_lazyKernel_iff] using
    cycleWalk_invariant_uniformOn (n := n) p

variable (n) in
/-- Reversing the nearest-neighbour walk under the uniform law exchanges the forward and
backward probabilities. -/
@[simp] theorem posterior_cycleStep (p : I) :
    (cycleStep n p)†(uniformOn Set.univ) = cycleStep n (σ p) := by
  refine Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦ ?_
  rw [(cycleStep_invariant_uniformOn p).posterior_uniformOn_apply_singleton]
  simp [bernoulliMeasure_def, Pi.single_apply, sub_eq_iff_eq_add.trans eq_comm, add_comm]

/-- With no drift, that is for `p = 1/2`, the lazy walk on the cycle is reversible for the uniform
law, for every `n ≥ 1`. -/
theorem cycleWalk_isReversible_uniformOn {p : I} (hp : (p : ℝ) = 2⁻¹) :
    (cycleWalk n p).IsReversible (uniformOn (Set.univ : Set (ZMod n))) := by
  obtain rfl : p = half := Subtype.ext (by rw [hp, coe_half, one_div])
  rw [cycleWalk_eq_lazyKernel, Kernel.isReversible_lazyKernel_iff,
    Kernel.isReversible_iff_invariant_and_ae_eq_posterior, posterior_cycleStep, symm_half]
  exact ⟨cycleStep_invariant_uniformOn half, .rfl⟩

/-- **Reversibility of the lazy walk on the cycle.** Once `n ≥ 3`, the lazy walk on the cycle is
reversible for the uniform law exactly when it has no drift, that is when `p = 1/2`. For other
`p` the uniform law is stationary without being reversible. -/
theorem cycleWalk_isReversible_uniformOn_iff (hn : 3 ≤ n) (p : I) :
    (cycleWalk n p).IsReversible (uniformOn (Set.univ : Set (ZMod n))) ↔ (p : ℝ) = 2⁻¹ := by
  refine ⟨fun h ↦ ?_, cycleWalk_isReversible_uniformOn⟩
  -- Detailed balance between the states `0` and `1`: the walk steps from `0` to `1` with
  -- probability `p/2` and from `1` to `0` with probability `(1 - p)/2`.
  have h01 := h.measureReal_mul_transitionMatrix 0 1
  have hstep := cycleWalk_real_singleton_add_one hn p 0
  have hstep' := cycleWalk_real_singleton_sub_one hn p 1
  rw [zero_add] at hstep
  rw [sub_self] at hstep'
  rw [Kernel.transitionMatrix_apply, Kernel.transitionMatrix_apply, hstep, hstep',
    uniformOn_univ_real_singleton, uniformOn_univ_real_singleton, ZMod.card,
    mul_right_inj' (inv_ne_zero (NeZero.ne (n : ℝ)))] at h01
  linarith

variable (n) in
/-- The coupling of two lazy walks on the cycle in which, until the walkers meet, a fair coin
chooses one of them, and the chosen walker steps to the right with probability `p` and to the
left otherwise while the other stays put. Once the walkers meet, they move together. -/
def cycleWalkCoupling (p : I) : Kernel (ZMod n × ZMod n) (ZMod n × ZMod n) :=
  (cycleWalk n p).coalescingCoupling <| Kernel.ofFunOfCountable fun z ↦
    (2⁻¹ : ℝ≥0∞) • bernoulliMeasure (z.1 + 1, z.2) (z.1 - 1, z.2) p +
      (2⁻¹ : ℝ≥0∞) • bernoulliMeasure (z.1, z.2 + 1) (z.1, z.2 - 1) p

/-- From two distinct positions, the coupling moves one walker, chosen by a fair coin, by a step
of the walk. -/
@[simp]
theorem cycleWalkCoupling_apply_of_ne (p : I) {z : ZMod n × ZMod n} (hz : z.1 ≠ z.2) :
    cycleWalkCoupling n p z =
      (2⁻¹ : ℝ≥0∞) • bernoulliMeasure (z.1 + 1, z.2) (z.1 - 1, z.2) p +
        (2⁻¹ : ℝ≥0∞) • bernoulliMeasure (z.1, z.2 + 1) (z.1, z.2 - 1) p := by
  rw [cycleWalkCoupling, Kernel.coalescingCoupling_apply_of_ne _ _ hz, Kernel.ofFunOfCountable,
    Kernel.coe_mk]

/-- Once the walkers meet, the coupling moves them together by one step of the walk. -/
@[simp]
theorem cycleWalkCoupling_apply_self (p : I) (x : ZMod n) :
    cycleWalkCoupling n p (x, x) = (cycleWalk n p x).diagonalCoupling := by
  rw [cycleWalkCoupling, Kernel.coalescingCoupling_apply_self]

/-- The coin coupling is a Markovian coupling of the lazy walk on the cycle. -/
theorem isMarkovCoupling_cycleWalkCoupling (p : I) :
    (cycleWalk n p).IsMarkovCoupling (cycleWalkCoupling n p) := by
  rw [cycleWalkCoupling]
  refine Kernel.IsMarkovCoupling.coalescingCoupling ⟨fun z ↦ ⟨?_, ?_⟩⟩ <;>
  · rw [cycleWalk_apply]
    simp only [Kernel.ofFunOfCountable, Kernel.coe_mk, Measure.fst, Measure.snd]
    rw [Measure.map_add _ _ (measurable_of_countable _), Measure.map_smul, Measure.map_smul,
      map_bernoulliMeasure, map_bernoulliMeasure]
    · simp [add_comm]
    all_goals fun_prop

/-- The coin coupling is a Markov kernel. -/
instance (p : I) : IsMarkovKernel (cycleWalkCoupling n p) :=
  (isMarkovCoupling_cycleWalkCoupling p).isMarkovKernel_iff.2 inferInstance

/-- The potential `d (n - d)` of the clockwise distance `d = (y - x).val` between the walkers. -/
private def gapPotential (z : ZMod n × ZMod n) : ℕ :=
  (z.2 - z.1).val * (n - (z.2 - z.1).val)

/-- The potential is discrete-concave in the position of the second walker, with second
difference `-2` as long as the walkers are apart. -/
private theorem gapPotential_add_one_add_gapPotential_sub_one {x y : ZMod n} (hxy : x ≠ y) :
    gapPotential (x, y + 1) + gapPotential (x, y - 1) + 2 = 2 * gapPotential (x, y) := by
  have h₁ : y + 1 - x = y - x + 1 := by ring
  have h₂ : y - 1 - x = y - x - 1 := by ring
  simp only [gapPotential, h₁, h₂]
  have ha : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  generalize y - x = a at ha ⊢
  obtain ⟨k, hk0, hk, rfl⟩ : ∃ k, 0 < k ∧ k < n ∧ (k : ZMod n) = a :=
    ⟨a.val, ZMod.val_pos.2 ha, a.val_lt, a.natCast_zmod_val⟩
  have hsub : (k : ZMod n) - 1 = ((k - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hk0, Nat.cast_one]
  have hadd : (k : ZMod n) + 1 = ((k + 1 : ℕ) : ZMod n) := (Nat.cast_succ k).symm
  rw [hsub, hadd, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (by omega : k - 1 < n)]
  rcases Nat.lt_or_ge (k + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    zify [h.le, (by omega : k - 1 ≤ n), hk.le, hk0]
    ring
  · obtain rfl : n = k + 1 := by omega
    rw [Nat.mod_self]
    zify [(by omega : k - 1 ≤ k + 1), (by omega : k ≤ k + 1), hk0]
    ring

omit [NeZero n] in
/-- The potential vanishes when the walkers have met. -/
@[simp]
private theorem gapPotential_self (x : ZMod n) : gapPotential (x, x) = 0 := by
  simp [gapPotential]

/-- **The potential is a supermartingale.** One step of the coupling lowers the expected
potential by exactly one before the walkers meet, and keeps it at zero afterwards. -/
private theorem lintegral_gapPotential_cycleWalkCoupling_add (p : I) (z : ZMod n × ZMod n) :
    ∫⁻ w, (gapPotential w : ℝ≥0∞) ∂(cycleWalkCoupling n p z) +
        {w : ZMod n × ZMod n | w.1 ≠ w.2}.indicator 1 z = gapPotential z := by
  obtain ⟨x, y⟩ := z
  obtain rfl | hxy := eq_or_ne x y
  · rw [cycleWalkCoupling_apply_self, ← (Measure.measurePreserving_diagonal _).map_eq,
      lintegral_map (measurable_of_countable _) (by fun_prop)]
    simp
  rw [cycleWalkCoupling_apply_of_ne p hxy]
  -- Moving the first walker by `±1` changes the distance as moving the second one by `∓1`.
  have h₁ : gapPotential (x + 1, y) = gapPotential (x, y - 1) := by
    simp only [gapPotential, show y - (x + 1) = y - 1 - x by ring]
  have h₂ : gapPotential (x - 1, y) = gapPotential (x, y + 1) := by
    simp only [gapPotential, show y - (x - 1) = y + 1 - x by ring]
  have hpq : (toNNReal p : ℝ≥0∞) + toNNReal (σ p) = 1 := by
    rw [← ENNReal.coe_add, toNNReal_add_toNNReal_symm, ENNReal.coe_one]
  have hABC : (gapPotential (x, y + 1) : ℝ≥0∞) + gapPotential (x, y - 1) + 2 =
      2 * gapPotential (x, y) := by
    exact_mod_cast gapPotential_add_one_add_gapPotential_sub_one hxy
  simp only [lintegral_add_measure, lintegral_smul_measure, bernoulliMeasure_def, lintegral_dirac,
    h₁, h₂, ENNReal.smul_def, smul_eq_mul, Set.indicator_of_mem
      (show (x, y) ∈ {w : ZMod n × ZMod n | w.1 ≠ w.2} from hxy), Pi.one_apply]
  calc _ = 2⁻¹ * (((toNNReal p : ℝ≥0∞) + toNNReal (σ p)) *
        (gapPotential (x, y + 1) + gapPotential (x, y - 1))) + 2⁻¹ * 2 := by
        rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
        ring
    _ = 2⁻¹ * (2 * gapPotential (x, y)) := by rw [hpq, one_mul, ← mul_add, ← hABC]
    _ = gapPotential (x, y) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Summed over the first `t` steps, the probabilities that the walkers have not yet met, plus the
expected potential at time `t`, equal the initial potential. -/
private theorem lintegral_gapPotential_pow_add_sum (p : I) (t : ℕ) (z : ZMod n × ZMod n) :
    ∫⁻ w, (gapPotential w : ℝ≥0∞) ∂((cycleWalkCoupling n p ^ t) z) +
        ∑ s ∈ Finset.range t, (cycleWalkCoupling n p ^ s) z {w | w.1 ≠ w.2} = gapPotential z := by
  induction t with
  | zero => simp [Kernel.one_def, Kernel.id_apply, lintegral_dirac]
  | succ t ih =>
    have hD : MeasurableSet {w : ZMod n × ZMod n | w.1 ≠ w.2} := measurableSet_diagonal.compl
    rw [pow_succ', Kernel.mul_def, Kernel.lintegral_comp _ _ _ (measurable_of_countable _),
      Finset.sum_range_succ, ← add_assoc, add_right_comm, ← ih, ← lintegral_indicator_one hD,
      ← lintegral_add_right _ (measurable_of_countable _)]
    simp only [lintegral_gapPotential_cycleWalkCoupling_add]

/-- Once the walkers have met they stay together, so the probability that they differ at time
`t` is antitone in `t`. -/
private theorem pow_succ_apply_ne_le (p : I) (t : ℕ) (z : ZMod n × ZMod n) :
    (cycleWalkCoupling n p ^ (t + 1)) z {w | w.1 ≠ w.2} ≤
      (cycleWalkCoupling n p ^ t) z {w | w.1 ≠ w.2} := by
  have hD : MeasurableSet {w : ZMod n × ZMod n | w.1 ≠ w.2} := measurableSet_diagonal.compl
  rw [pow_succ', Kernel.mul_def, Kernel.comp_apply' _ _ _ hD, ← lintegral_indicator_one hD]
  refine lintegral_mono fun w ↦ ?_
  obtain ⟨x, y⟩ := w
  obtain rfl | hxy := eq_or_ne x y
  · simp [Measure.diagonalCoupling_apply _ hD]
  · simpa [Set.indicator_of_mem (show (x, y) ∈ {w : ZMod n × ZMod n | w.1 ≠ w.2} from hxy)]
      using prob_le_one

/-- **The coin coupling meets fast.** Started from walkers at `x` and `y`, at clockwise distance
`d = (y - x).val`, the probability that they have not met by time `t` is at most
`d (n - d) / t`. -/
theorem natCast_mul_measureReal_pow_cycleWalkCoupling_le (p : I) (t : ℕ) (z : ZMod n × ZMod n) :
    t * ((cycleWalkCoupling n p ^ t) z).real {w | w.1 ≠ w.2} ≤
      (z.2 - z.1).val * (n - (z.2 - z.1).val : ℝ) := by
  have h : (t : ℝ≥0∞) * (cycleWalkCoupling n p ^ t) z {w | w.1 ≠ w.2} ≤ gapPotential z := by
    calc (t : ℝ≥0∞) * (cycleWalkCoupling n p ^ t) z {w | w.1 ≠ w.2}
        = ∑ _s ∈ Finset.range t, (cycleWalkCoupling n p ^ t) z {w | w.1 ≠ w.2} := by simp
      _ ≤ ∑ s ∈ Finset.range t, (cycleWalkCoupling n p ^ s) z {w | w.1 ≠ w.2} :=
        Finset.sum_le_sum fun s hs ↦
          antitone_nat_of_succ_le (f := fun s ↦ (cycleWalkCoupling n p ^ s) z {w | w.1 ≠ w.2})
            (pow_succ_apply_ne_le p · z) (Finset.mem_range.1 hs).le
      _ ≤ gapPotential z := by
        rw [← lintegral_gapPotential_pow_add_sum p t z]
        exact le_add_self
  have h' := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, gapPotential,
    Nat.cast_mul, Nat.cast_sub (z.2 - z.1).val_lt.le] at h'
  exact h'

/-- **Coupling bound for the lazy walk on the cycle.** For every drift `p` and every time `t`,
the distance `d(t)` of the lazy walk on the `n`-cycle to its uniform stationary law satisfies
`4 t d(t) ≤ n²`. -/
theorem tvToStationary_cycleWalk_le (p : I) (t : ℕ) :
    4 * t * (cycleWalk n p).tvToStationary (uniformOn (Set.univ : Set (ZMod n))) t ≤
      (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have ht' : (0 : ℝ) < 4 * t := by positivity
  rw [← le_div_iff₀' ht']
  refine Kernel.tvToStationary_le_of_isMarkovCoupling (cycleWalk_invariant_uniformOn p)
    (isMarkovCoupling_cycleWalkCoupling p) fun x y ↦ ?_
  have h := natCast_mul_measureReal_pow_cycleWalkCoupling_le p t (x, y)
  dsimp only at h
  rw [le_div_iff₀' ht']
  -- `4 d (n - d) ≤ n²`, since `n² - 4 d (n - d) = (n - 2 d)²`.
  nlinarith [sq_nonneg ((n : ℝ) - 2 * (y - x).val)]

/-- **Mixing time of the lazy walk on the cycle.** For every drift `p`, `t_mix(1/4) ≤ n²`. -/
theorem mixingTime_cycleWalk_le (p : I) :
    (cycleWalk n p).mixingTime (uniformOn (Set.univ : Set (ZMod n))) (1 / 4) ≤ (n ^ 2 : ℕ) := by
  rw [Kernel.mixingTime_le_iff]
  have h := tvToStationary_cycleWalk_le (n := n) p (n ^ 2)
  have hn : (0 : ℝ) < n ^ 2 := by have := NeZero.pos n; positivity
  push_cast at h
  nlinarith

/-- **The cycle of at most two states.** For `n ≤ 2` the coin coupling brings two distinct walkers
together in one step, so the lazy walk is at its uniform stationary law after every positive
number of steps, for every drift `p`. -/
theorem tvToStationary_cycleWalk_eq_zero_of_le_two (hn : n ≤ 2) (p : I) {t : ℕ} (ht : 1 ≤ t) :
    (cycleWalk n p).tvToStationary (uniformOn (Set.univ : Set (ZMod n))) t = 0 := by
  have hD : MeasurableSet {w : ZMod n × ZMod n | w.1 ≠ w.2} := measurableSet_diagonal.compl
  -- On at most two states, every nonzero element is both `1` and `-1`.
  have hone {a : ZMod n} (ha : a ≠ 0) : a = 1 ∧ a = -1 := by
    obtain ⟨k, hk0, hk, rfl⟩ : ∃ k, 0 < k ∧ k < n ∧ (k : ZMod n) = a :=
      ⟨a.val, ZMod.val_pos.2 ha, a.val_lt, a.natCast_zmod_val⟩
    obtain rfl : k = 1 := by omega
    obtain rfl : n = 2 := by omega
    decide
  -- One step of the coupling never leaves the walkers apart.
  have hstep (w : ZMod n × ZMod n) : cycleWalkCoupling n p w {w | w.1 ≠ w.2} = 0 := by
    obtain ⟨x, y⟩ := w
    obtain rfl | hxy := eq_or_ne x y
    · simp [Measure.diagonalCoupling_apply _ hD]
    obtain ⟨h₁, h₂⟩ := hone (sub_ne_zero.2 hxy.symm)
    rw [cycleWalkCoupling_apply_of_ne p hxy]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [bernoulliMeasure_apply_of_notMem_of_notMem p hD,
      bernoulliMeasure_apply_of_notMem_of_notMem p hD]
    · simp
    all_goals simp only [Set.mem_ofPred_eq, not_not]
    all_goals first | linear_combination -h₁ | linear_combination -h₂
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine le_antisymm (Kernel.tvToStationary_le_of_isMarkovCoupling (cycleWalk_invariant_uniformOn p)
    (isMarkovCoupling_cycleWalkCoupling p) fun x y ↦ ?_) Kernel.tvToStationary_nonneg
  rw [pow_succ', Kernel.mul_def, measureReal_def, Kernel.comp_apply' _ _ _ hD]
  simp [hstep]

/-- The nearest-neighbour walk on the cycle reaches every state from every state, whatever the
probability `p` of a step to `x + 1`; for `p = 0` and `p = 1` it is a rotation. -/
theorem cycleStep_reaches (p : I) (x y : ZMod n) : (cycleStep n p).Reaches x y := by
  -- A step `s` that has positive probability at every state can be repeated.
  have key {s : ZMod n} (hs : ∀ z, cycleStep n p z {z + s} ≠ 0) (k : ℕ) :
      (cycleStep n p).Reaches x (x + k • s) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      exact ih.trans (Kernel.reaches_of_pos (pos_iff_ne_zero.2 (hs _)))
  rcases eq_or_ne p 0 with rfl | hp
  · have h (z : ZMod n) : cycleStep n 0 z {z + -1} ≠ 0 := by
      rw [cycleStep_apply, ← sub_eq_add_neg]
      exact bernoulliMeasure_singleton_right_ne_zero (by simp)
    simpa using key h (x - y).val
  · have h (z : ZMod n) : cycleStep n p z {z + 1} ≠ 0 := by
      rw [cycleStep_apply]
      exact bernoulliMeasure_singleton_left_ne_zero (unitInterval.pos_iff_ne_zero.2 hp)
    simpa using key h (y - x).val

/-- The nearest-neighbour walk on the cycle is irreducible, for every drift. -/
instance isIrreducible_cycleStep (p : I) :
    Kernel.IsIrreducible Measure.count (cycleStep n p) :=
  Kernel.isIrreducible_count_iff_forall_reaches.2 (cycleStep_reaches p)

/-- The lazy walk on the cycle is irreducible, for every drift. -/
instance isIrreducible_cycleWalk (p : I) :
    Kernel.IsIrreducible Measure.count (cycleWalk n p) := by
  rw [cycleWalk_eq_lazyKernel, Kernel.isIrreducible_lazyKernel_iff]
  infer_instance

/-- **Hitting times on the cycle.** The mean hitting time from `x` to `y` of the nearest-neighbour
walk on the cycle with uniform steps is `k (n - k)`, where `k` is the residue of `x - y`. -/
theorem meanHittingTime_dirac_cycleStep {p : I} (hp : (p : ℝ) = 1 / 2) (x y : ZMod n) :
    (cycleStep n p).meanHittingTime (Measure.dirac x) {y} =
      ((x - y).val * (n - (x - y).val) : ℕ) := by
  have hA (z : ZMod n) : ∃ k : ℕ, 0 < (cycleStep n p ^ k) z {y} :=
    (Kernel.reaches_def z y).1 (cycleStep_reaches p z y)
  have hsum (h : ZMod n → ℝ) (z : ZMod n) :
      ∑ w, (cycleStep n p z).real {w} * h w = 1 / 2 * h (z + 1) + 1 / 2 * h (z - 1) := by
    have hi := integral_bernoulliMeasure (z + 1) (z - 1) p h
    rw [← cycleStep_apply, integral_fintype Integrable.of_finite] at hi
    simpa [hp, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using hi
  have hsol := congrFun ((Kernel.eq_toReal_meanHittingTime_iff hA
    (h := fun z ↦ (gapPotential (y, z) : ℝ))).2 ⟨by simp, fun z hz ↦ ?_⟩) x
  · rw [← ENNReal.ofReal_toReal (Kernel.meanHittingTime_dirac_ne_top hA x), ← hsol,
      ENNReal.ofReal_natCast, gapPotential]
  · have h := congrArg (Nat.cast (R := ℝ))
      (gapPotential_add_one_add_gapPotential_sub_one (Ne.symm hz : y ≠ z))
    rw [hsum]
    push_cast at h
    linarith

/-- From the uniform law, the nearest-neighbour walk on the cycle with uniform steps has mean
hitting time `(n² - 1) / 6` to every state. -/
theorem meanHittingTime_uniformOn_cycleStep {p : I} (hp : (p : ℝ) = 1 / 2) (y : ZMod n) :
    (cycleStep n p).meanHittingTime (uniformOn Set.univ) {y} =
      ENNReal.ofReal (((n : ℝ) ^ 2 - 1) / 6) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsum : ((n : ℝ) ^ 2 - 1) / 6 =
      ((∑ x : ZMod n, (x - y).val * (n - (x - y).val) : ℕ) : ℝ) / n := by
    rw [ZMod.sum_val_sub_eq_sum_range (fun k ↦ k * (n - k)), Nat.cast_sum,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Nat.cast_mul, Nat.cast_sub (Finset.mem_range.1 hk).le]]
    simp only [mul_sub, ← sq, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_range_natCast, Finset.sum_range_natCast_sq, eq_div_iff hn.ne']
    ring
  rw [Kernel.meanHittingTime_uniformOn_univ, hsum, ENNReal.ofReal_div_of_pos hn,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, Nat.cast_sum, ZMod.card]
  simp only [meanHittingTime_dirac_cycleStep hp]

/-- From the uniform law, the lazy walk on the cycle with uniform steps has mean hitting time
`(n² - 1) / 3` to every state. -/
theorem meanHittingTime_uniformOn_cycleWalk {p : I} (hp : (p : ℝ) = 1 / 2) (y : ZMod n) :
    (cycleWalk n p).meanHittingTime (uniformOn Set.univ) {y} =
      ENNReal.ofReal (((n : ℝ) ^ 2 - 1) / 3) := by
  simp only [cycleWalk_eq_lazyKernel]
  rw [Kernel.meanHittingTime_lazyKernel _ (measurableSet_singleton y),
    meanHittingTime_uniformOn_cycleStep hp, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

end TauCeti.Probability
