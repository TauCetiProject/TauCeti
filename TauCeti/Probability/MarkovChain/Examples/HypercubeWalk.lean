/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.Logic.Equiv.BitFlip
public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.MarkovChain.Product.Coordinate.Refresh
import TauCeti.Algebra.BigOperators.Field
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import TauCeti.Probability.BallsIntoBins.Covering
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.MarkovChain.Separation.CouponCollector

/-!
# The lazy random walk on the hypercube

One step of the *lazy random walk on the hypercube* `Fin n → Bool` picks a coordinate `j` and a bit
`b`, independently and uniformly, and sets the coordinate `j` to `b`. With probability `1/2` the bit
agrees with the current value and the walk does not move; otherwise it moves to a uniform
neighbour. The uniform law on the hypercube is stationary for `n ≥ 1`.

Once every coordinate has been picked, all bits have been replaced by independent fair bits, so the
first time when this happens is a strong stationary time. It is the time a coupon collector needs
to see all `n` coupons, which gives the bound `n (1 - 1/n) ^ t` for the separation distance, and
the upper bound `⌈n log n + n log (1/ε)⌉₊` for the mixing time. At the vertex opposite to the
starting point every coordinate has been picked, so the separation distance is equal to the tail of
the coupon collector's time, which is computed by inclusion and exclusion.

## Main definitions

* `TauCeti.Probability.hypercubeWalk n`: the transition kernel of the walk.

## Main statements

* `TauCeti.Probability.hypercubeWalk_apply`: one step from `x` sets a uniform coordinate to a
  uniform bit.
* `TauCeti.Probability.refreshLaw_inv_uniformOn_bool`: the pairs of a coordinate and a bit that
  drive the walk are uniform, so `TauCeti.Probability.isStrongStationaryTime_coordinateRefresh`
  applies to independent uniform pairs.
* `TauCeti.Probability.invariant_hypercubeWalk`: the uniform law is stationary.
* `TauCeti.Probability.transitionMatrix_hypercubeWalk_mulVec`,
  `TauCeti.Probability.transitionMatrix_hypercubeWalk_apply`: one step of the walk on functions, and
  the transition probabilities.
* `TauCeti.Probability.isReversible_hypercubeWalk`: the walk is reversible for the uniform law.
* `TauCeti.Probability.sepDist_hypercubeWalk_eq`: the exact separation distance.
* `TauCeti.Probability.sepDist_hypercubeWalk_le`: `s_x(t) ≤ n (1 - 1/n) ^ t`.
* `TauCeti.Probability.tvToStationary_hypercubeWalk_le_exp_neg`: `d(t) ≤ exp (-c)` for
  `t ≥ n log n + c n`.
* `TauCeti.Probability.mixingTime_hypercubeWalk_le`: `t_mix(ε) ≤ ⌈n log n + n log (1/ε)⌉₊`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 2.3, Example 6.10 and (6.14).
-/

public section

open MeasureTheory ProbabilityTheory Function Matrix
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- The lazy random walk on the hypercube `Fin n → Bool`: at each step a uniform coordinate is set
to an independent uniform bit. -/
noncomputable def hypercubeWalk (n : ℕ) : Kernel (Fin n → Bool) (Fin n → Bool) :=
  Kernel.coordinateKernel (fun _ ↦ (n : ℝ≥0)⁻¹)
    fun _ ↦ Kernel.const Bool (uniformOn (Set.univ : Set Bool))

/-- The hypercube walk refreshes each coordinate with a fair bit at rate `1/n`. -/
theorem hypercubeWalk_eq_coordinateKernel (n : ℕ) :
    hypercubeWalk n = Kernel.coordinateKernel (fun _ ↦ (n : ℝ≥0)⁻¹)
      fun _ ↦ Kernel.const Bool (uniformOn (Set.univ : Set Bool)) := (rfl)

/-- The refresh law of the hypercube walk is the uniform law on the pairs of a coordinate and a
bit. -/
theorem refreshLaw_inv_uniformOn_bool (n : ℕ) :
    refreshLaw (fun _ : Fin n ↦ (n : ℝ≥0)⁻¹) (fun _ ↦ uniformOn (Set.univ : Set Bool)) =
      uniformOn (Set.univ : Set (Σ _ : Fin n, Bool)) := by
  refine Measure.ext_of_singleton fun ⟨i, b⟩ ↦ ?_
  have : NeZero n := ⟨(Fin.pos i).ne'⟩
  rw [refreshLaw_singleton, uniformOn_univ, uniformOn_univ]
  simp [ENNReal.coe_inv, NeZero.ne, ENNReal.mul_inv]

/-- One step of the hypercube walk from `x` sets the coordinate `j` to the bit `b`, for a uniform
pair `(j, b)`. -/
@[simp]
theorem hypercubeWalk_apply (n : ℕ) (x : Fin n → Bool) :
    hypercubeWalk n x =
      (uniformOn (Set.univ : Set (Fin n × Bool))).map fun jb ↦ update x jb.1 jb.2 := by
  rw [hypercubeWalk_eq_coordinateKernel, ← map_update_refreshLaw, refreshLaw_inv_uniformOn_bool,
    ← (Equiv.sigmaEquivProd (Fin n) Bool).symm.map_uniformOn_univ,
    Measure.map_map .of_discrete .of_discrete]
  simp only [comp_def, Equiv.sigmaEquivProd_symm_apply]

instance (n : ℕ) [NeZero n] : IsMarkovKernel (hypercubeWalk n) :=
  Kernel.isMarkovKernel_coordinateKernel _ _ (Fin.sum_inv_natCast_eq_one n)

/-- For `n ≥ 1`, the uniform law on the hypercube is stationary for the walk. -/
theorem invariant_hypercubeWalk (n : ℕ) [NeZero n] :
    (hypercubeWalk n).Invariant (uniformOn Set.univ) := by
  rw [uniformOn_univ_pi]
  exact Kernel.invariant_coordinateKernel (fun _ ↦ Kernel.invariant_const _)
    (Fin.sum_inv_natCast_eq_one n)

/-- One step of the hypercube walk averages a function between its value at the current vertex and
the mean of its values at the `n` neighbours. -/
theorem transitionMatrix_hypercubeWalk_mulVec {n : ℕ} [NeZero n] (f : (Fin n → Bool) → ℝ) :
    (hypercubeWalk n).transitionMatrix *ᵥ f =
      fun x ↦ (f x + (∑ i, f (bitFlip i x)) / n) / 2 := by
  have hn := NeZero.ne (n : ℝ)
  rw [Kernel.transitionMatrix_mulVec]
  ext x
  rw [hypercubeWalk_eq_coordinateKernel, Kernel.coordinateKernel_apply,
    integral_finsetSum_measure fun i _ ↦ Integrable.of_finite.smul_measure ENNReal.coe_ne_top]
  have hstep (i : Fin n) : ∫ y, f y ∂(uniformOn Set.univ).map (update x i) =
      (f x + f (bitFlip i x)) / 2 := by
    have hsum : ∑ b, f (update x i b) = f x + f (bitFlip i x) := by
      nth_rw 2 [← update_eq_self i x]
      rw [bitFlip_apply, Fintype.sum_bool]
      cases x i <;> simp [add_comm]
    rw [integral_map (measurable_of_countable _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, integral_uniformOn_univ, hsum]
    simp [div_eq_inv_mul]
  simp only [integral_smul_measure, Kernel.const_apply, hstep, ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, smul_eq_mul, nsmul_eq_mul]
  field_simp

/-- The transition probabilities of the hypercube walk: from `x` the walk stays put with
probability `1/2`, and moves with probability `1/2` to the vertex obtained by flipping a uniform
bit. -/
theorem transitionMatrix_hypercubeWalk_apply {n : ℕ} [NeZero n] (x y : Fin n → Bool) :
    (hypercubeWalk n).transitionMatrix x y =
      ((if x = y then 1 else 0) + (Finset.univ.filter fun i ↦ bitFlip i x = y).card / n) / 2 := by
  have h := congrFun (transitionMatrix_hypercubeWalk_mulVec (Pi.single y 1)) x
  rw [mulVec_single_one, col_apply] at h
  rw [h]
  simp only [Pi.single_apply, Finset.sum_boole]

/-- The hypercube walk is reversible for the uniform law. -/
theorem isReversible_hypercubeWalk (n : ℕ) :
    (hypercubeWalk n).IsReversible (uniformOn Set.univ) := by
  obtain rfl | hn := eq_or_ne n 0
  · -- The kernel is zero.
    rw [hypercubeWalk_eq_coordinateKernel]
    intro A B _ _
    simp [Kernel.coordinateKernel_apply]
  have : NeZero n := ⟨hn⟩
  refine (Kernel.isReversible_iff_measureReal_mul_transitionMatrix _ _).2 fun x y ↦ ?_
  have h (i : Fin n) : bitFlip i x = y ↔ bitFlip i y = x := by
    rw [← Equiv.eq_symm_apply, bitFlip_symm, eq_comm]
  rw [uniformOn_univ_real_singleton, uniformOn_univ_real_singleton,
    transitionMatrix_hypercubeWalk_apply, transitionMatrix_hypercubeWalk_apply]
  simp only [h, eq_comm (a := x)]

/-- **Separation distance of the hypercube walk.** For `n ≥ 1` and every starting point, the
separation distance to the uniform law after `t` steps is at most `n (1 - 1/n) ^ t`. -/
theorem sepDist_hypercubeWalk_le (n : ℕ) [NeZero n] (x : Fin n → Bool) (t : ℕ) :
    (hypercubeWalk n).sepDist (uniformOn Set.univ) x t ≤ n * (1 - 1 / (n : ℝ)) ^ t := by
  rw [uniformOn_univ_pi]
  refine (sepDist_coordinateKernel_const_le (Fin.sum_inv_natCast_eq_one n)
    (fun _ ↦ uniformOn_univ_singleton_ne_zero) x t).trans_eq ?_
  simp

/-- For `n ≥ 1` and `t ≥ n log n + c n`, the distance to stationarity of the hypercube walk at time
`t` is at most `exp (-c)`. -/
theorem tvToStationary_hypercubeWalk_le_exp_neg (n : ℕ) [NeZero n] {t : ℕ} {c : ℝ}
    (ht : n * Real.log n + c * n ≤ t) :
    (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ≤ Real.exp (-c) :=
  Kernel.tvToStationary_le_exp_neg_of_sepDist_le (sepDist_hypercubeWalk_le n · t) ht

/-- **Mixing time of the hypercube walk.** For `n ≥ 1` and `ε > 0`, the mixing time is at most
`⌈n log n + n log (1/ε)⌉₊`. -/
theorem mixingTime_hypercubeWalk_le (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    (hypercubeWalk n).mixingTime (uniformOn Set.univ) ε ≤
      ⌈n * Real.log n + n * Real.log (1 / ε)⌉₊ :=
  Kernel.mixingTime_le_ceil_mul_log_of_sepDist_le hε (sepDist_hypercubeWalk_le n)

/-- In a sequence of independent uniform refreshes, the coordinates picked at times `1, …, t` form
a uniform map from `Fin t` to the coordinates. -/
private theorem map_picks_eq_uniformOn (n : ℕ) [NeZero n] (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ refreshLaw (fun _ : Fin n ↦ (n : ℝ≥0)⁻¹)
      (fun _ ↦ uniformOn (Set.univ : Set Bool))).map
        (fun (ω : ℕ → Σ _ : Fin n, Bool) (s : Fin t) ↦ (ω (s + 1)).1) =
      uniformOn (Set.univ : Set (Fin t → Fin n)) := by
  set ρ := refreshLaw (fun _ : Fin n ↦ (n : ℝ≥0)⁻¹) (fun _ ↦ uniformOn (Set.univ : Set Bool))
  have : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_refreshLaw_iff.2 (Fin.sum_inv_natCast_eq_one n)
  -- One pick is uniform.
  have hfst : ρ.map Sigma.fst = uniformOn (Set.univ : Set (Fin n)) := by
    classical
    refine Measure.ext_of_singleton fun i ↦ ?_
    rw [Measure.map_apply .of_discrete (measurableSet_singleton i), Set.refreshLaw_preimage_fst,
      uniformOn_univ]
    simp [ENNReal.coe_inv, NeZero.ne]
  -- The picks at the times `1, …, t` are independent and identically distributed.
  have hpicks := ((Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ρ).precomp
    (g := fun s : Fin t ↦ (s : ℕ) + 1) ((add_left_injective 1).comp Fin.val_injective)).comp
    (f := Sigma.fst) .of_discrete
  rw [uniformOn_univ_pi, ← hfst]
  exact hpicks.map_pi

/-- **Exact separation distance of the hypercube walk.** For `n ≥ 1` and every starting point, the
separation distance to the uniform law after `t` steps is the probability that `t` uniform draws
from `n` coupons miss one of them. -/
theorem sepDist_hypercubeWalk_eq (n : ℕ) [NeZero n] (x : Fin n → Bool) (t : ℕ) :
    (hypercubeWalk n).sepDist (uniformOn Set.univ) x t =
      1 - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * n.choose k * (1 - k / n : ℝ) ^ t := by
  set ρ := refreshLaw (fun _ : Fin n ↦ (n : ℝ≥0)⁻¹) (fun _ ↦ uniformOn (Set.univ : Set Bool))
    with hρ
  have : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_refreshLaw_iff.2 (Fin.sum_inv_natCast_eq_one n)
  have hiid := Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ρ
  -- Realize the walk on the space of sequences of independent refreshes. The vertex opposite to
  -- `x` differs from `x` in every coordinate.
  rw [uniformOn_univ_pi, hypercubeWalk_eq_coordinateKernel, sepDist_coordinateKernel_const_eq
    (fun _ ↦ uniformOn_univ_singleton_ne_zero) hiid.measurable hiid.iIndepFun
    (fun k ↦ hiid.hasLaw (k + 1))
    (y := fun i ↦ !x i) (by simp)]
  have hset : {ω : ℕ → Σ _ : Fin n, Bool |
      (t : WithTop ℕ) < Finset.univ.coverTime (fun k ↦ (ω (k + 1)).1) + 1} =
      (fun ω (s : Fin t) ↦ (ω (s + 1)).1) ⁻¹' {j | Surjective j}ᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, Finset.natCast_lt_coverTime_add_one_iff Finset.univ_nonempty,
      Set.preimage_compl, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, Surjective]
    push Not
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, fun s ↦ hi s s.isLt⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, fun s hs ↦ hi ⟨s, hs⟩⟩⟩
  have hJ : Measurable fun (ω : ℕ → Σ _ : Fin n, Bool) (s : Fin t) ↦ (ω (s + 1)).1 :=
    .of_eval fun s ↦ Measurable.of_discrete.comp (measurable_pi_apply _)
  rw [hset, ← map_measureReal_apply hJ .of_discrete, hρ, map_picks_eq_uniformOn,
    probReal_compl_eq_one_sub .of_discrete, uniformOn_real_surjective]
  simp

end TauCeti.Probability
