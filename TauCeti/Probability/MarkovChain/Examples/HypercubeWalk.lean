/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.MarkovChain.Separation
public import TauCeti.Probability.MarkovChain.Product.CoordinateKernel
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import TauCeti.Probability.BallsIntoBins.Covering
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Product.CoordinateRefresh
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
the upper bound `n log n + n log (1/ε)` for the mixing time. At the vertex opposite to the starting
point every coordinate has been picked, so the separation distance is equal to the tail of the
coupon collector's time, which is computed by inclusion and exclusion.

## Main definitions

* `TauCeti.Probability.hypercubeWalk n`: the transition kernel of the walk.

## Main statements

* `TauCeti.Probability.hypercubeWalk_apply`: one step from `x` sets a uniform coordinate to a
  uniform bit.
* `TauCeti.Probability.invariant_hypercubeWalk`: the uniform law is stationary.
* `TauCeti.Probability.sepDist_hypercubeWalk_eq`: the exact separation distance.
* `TauCeti.Probability.sepDist_hypercubeWalk_le`: `s_x(t) ≤ n (1 - 1/n) ^ t`.
* `TauCeti.Probability.tvToStationary_hypercubeWalk_le_exp_neg`: `d(t) ≤ exp (-c)` for
  `t ≥ n log n + c n`.
* `TauCeti.Probability.mixingTime_hypercubeWalk_le`: `t_mix(ε) ≤ ⌈n log n + n log (1/ε)⌉`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 2.3, Example 6.10 and (6.14).
-/

public section

open MeasureTheory ProbabilityTheory Function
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

/-- The refresh law of the hypercube walk is uniform. -/
private theorem refreshLaw_eq_uniformOn (n : ℕ) :
    refreshLaw (fun _ : Fin n ↦ (n : ℝ≥0)⁻¹) (fun _ ↦ uniformOn (Set.univ : Set Bool)) =
      uniformOn (Set.univ : Set (Σ _ : Fin n, Bool)) := by
  refine Measure.ext_of_singleton fun ⟨i, b⟩ ↦ ?_
  have : NeZero n := ⟨(Fin.pos i).ne'⟩
  rw [refreshLaw_singleton, uniformOn_univ, uniformOn_univ]
  simp [ENNReal.coe_inv, NeZero.ne, ENNReal.mul_inv]

/-- One step of the hypercube walk from `x` sets the coordinate `j` to the bit `b`, for a uniform
pair `(j, b)`. -/
theorem hypercubeWalk_apply (n : ℕ) (x : Fin n → Bool) :
    hypercubeWalk n x =
      (uniformOn (Set.univ : Set (Fin n × Bool))).map fun jb ↦ update x jb.1 jb.2 := by
  rw [hypercubeWalk_eq_coordinateKernel, ← map_update_refreshLaw, refreshLaw_eq_uniformOn,
    ← (Equiv.sigmaEquivProd (Fin n) Bool).symm.map_uniformOn_univ,
    Measure.map_map .of_discrete .of_discrete]
  rfl

private theorem sum_inv_eq_one (n : ℕ) [NeZero n] : ∑ _ : Fin n, (n : ℝ≥0)⁻¹ = 1 := by
  simp [NeZero.ne]

instance (n : ℕ) [NeZero n] : IsMarkovKernel (hypercubeWalk n) :=
  Kernel.isMarkovKernel_coordinateKernel _ _ (sum_inv_eq_one n)

/-- For `n ≥ 1`, the uniform law on the hypercube is stationary for the walk. -/
theorem invariant_hypercubeWalk (n : ℕ) [NeZero n] :
    (hypercubeWalk n).Invariant (uniformOn Set.univ) := by
  rw [uniformOn_univ_pi]
  exact Kernel.invariant_coordinateKernel_const (sum_inv_eq_one n)

private theorem uniformOn_bool_singleton_ne_zero (b : Bool) :
    uniformOn (Set.univ : Set Bool) {b} ≠ 0 := by
  rw [uniformOn_univ]
  simp

/-- **Separation distance of the hypercube walk.** For `n ≥ 1` and every starting point, the
separation distance to the uniform law after `t` steps is at most `n (1 - 1/n) ^ t`. -/
theorem sepDist_hypercubeWalk_le (n : ℕ) [NeZero n] (x : Fin n → Bool) (t : ℕ) :
    (hypercubeWalk n).sepDist (uniformOn Set.univ) x t ≤ n * (1 - 1 / (n : ℝ)) ^ t := by
  rw [uniformOn_univ_pi]
  refine (sepDist_coordinateKernel_const_le (sum_inv_eq_one n)
    (fun _ ↦ uniformOn_bool_singleton_ne_zero) x t).trans_eq ?_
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
  classical
  set ρ := refreshLaw (fun _ : Fin n ↦ (n : ℝ≥0)⁻¹) (fun _ ↦ uniformOn (Set.univ : Set Bool))
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_refreshLaw (sum_inv_eq_one n)
  -- One pick is uniform.
  have hfst : HasLaw Sigma.fst (uniformOn (Set.univ : Set (Fin n))) ρ := by
    refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun i ↦ ?_⟩
    rw [Measure.map_apply .of_discrete (measurableSet_singleton i), refreshLaw_preimage_fst,
      uniformOn_univ]
    simp [ENNReal.coe_inv, NeZero.ne]
  have hlaw (s : Fin t) : HasLaw (Sigma.fst ∘ fun ω : ℕ → Σ _ : Fin n, Bool ↦ ω (s + 1))
      (uniformOn Set.univ) (Measure.infinitePi fun _ ↦ ρ) :=
    hfst.comp (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) _).hasLaw
  have hindep : iIndepFun (fun (s : Fin t) (ω : ℕ → Σ _ : Fin n, Bool) ↦ ω (s + 1))
      (Measure.infinitePi fun _ ↦ ρ) :=
    (iIndepFun_infinitePi (X := fun _ p ↦ p) fun _ ↦ measurable_id).precomp
      (g := fun s : Fin t ↦ (s : ℕ) + 1) ((add_left_injective 1).comp Fin.val_injective)
  rw [uniformOn_univ_pi]
  exact ((iIndepFun_iff_map_fun_eq_pi_map fun s ↦ (hlaw s).aemeasurable).1
    (hindep.comp (fun _ ↦ Sigma.fst) fun _ ↦ .of_discrete)).trans
    (congrArg Measure.pi (funext fun s ↦ (hlaw s).map_eq))

/-- **Exact separation distance of the hypercube walk.** For `n ≥ 1` and every starting point, the
separation distance to the uniform law after `t` steps is the probability that `t` uniform draws
from `n` coupons miss one of them. -/
theorem sepDist_hypercubeWalk_eq (n : ℕ) [NeZero n] (x : Fin n → Bool) (t : ℕ) :
    (hypercubeWalk n).sepDist (uniformOn Set.univ) x t =
      1 - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * n.choose k * (1 - k / n : ℝ) ^ t := by
  set ρ := refreshLaw (fun _ : Fin n ↦ (n : ℝ≥0)⁻¹) (fun _ ↦ uniformOn (Set.univ : Set Bool))
    with hρ
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_refreshLaw (sum_inv_eq_one n)
  -- Realize the walk on the space of sequences of independent refreshes. The vertex opposite to
  -- `x` differs from `x` in every coordinate.
  rw [uniformOn_univ_pi, hypercubeWalk_eq_coordinateKernel, sepDist_coordinateKernel_const_eq
    (P := Measure.infinitePi fun _ ↦ ρ) (sum_inv_eq_one n)
    (fun _ ↦ uniformOn_bool_singleton_ne_zero) measurable_pi_apply
    (iIndepFun_infinitePi (X := fun _ p ↦ p) fun _ ↦ measurable_id)
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) (k + 1)).hasLaw)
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
