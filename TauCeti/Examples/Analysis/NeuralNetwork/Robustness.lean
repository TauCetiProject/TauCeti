/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.IntervalBound

/-!
# Exact and interval-certified radii of a two-neuron ReLU network

The hidden neurons compute `relu (x 0)` and `relu (x 0 + x 1)`. The first output is their
difference and the second output is zero. At the input `(1, -1)` the margin is one. Prediction
of class zero is equivalent to `0 < x 0` and `x 1 < 0`, so the open ball of radius one is
certified for both the sup and Euclidean metrics, with a tie on its boundary.

The specification-layer interval certificate only sees the separate ranges of the hidden
neurons. On a box of radius `ε` its gap lower bound is `max 0 (1 - ε) - 2 * ε`, which
gives a certificate precisely for nonnegative radii below one third.
-/

public section

open Matrix Metric Set WithLp
open scoped ENNReal

namespace TauCeti.Examples.TwoNeuronReLU

open Neuromanifold

/-- The depth-two ReLU specification with two coordinates in every layer. -/
abbrev spec : MLPSpec ℝ 2 where
  width := fun _ ↦ 2
  activation := fun _ x ↦ max 0 x

/-- The weights producing the hidden pre-activations `x 0` and `x 0 + x 1`, followed by the
first hidden coordinate minus the second as the first logit and zero as the second logit. -/
def weights : spec.Weights :=
  ![!![1, 0; 1, 1], !![1, -1; 0, 0]]

/-- The first layer contains the two pre-activation rows. -/
@[simp]
theorem weights_zero : weights 0 = !![1, 0; 1, 1] := (rfl)

/-- The second layer subtracts the hidden activations in the first logit. -/
@[simp]
theorem weights_one : weights 1 = !![1, -1; 0, 0] := (rfl)

/-- The reference input, where the logits are `(1, 0)`. -/
def center : Fin 2 → ℝ := ![1, -1]

/-- The first coordinate of the reference input. -/
@[simp]
theorem center_zero : center 0 = 1 := (rfl)

/-- The second coordinate of the reference input. -/
@[simp]
theorem center_one : center 1 = -1 := (rfl)

private theorem layerActivation_zero : spec.layerActivation 0 = fun x ↦ max 0 x :=
  spec.layerActivation_of_lt 0 (by decide)

/-- The two logits of the zero-bias network. -/
theorem realize_eq (x : Fin 2 → ℝ) :
    spec.realize (spec.zeroBias weights) x = ![max 0 (x 0) - max 0 (x 0 + x 1), 0] := by
  have h := spec.evalPrefix_succ (spec.zeroBias weights) x (0 : Fin 2)
  rw [Fin.succ_zero_eq_one', Fin.castSucc_zero] at h
  have hlast : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
  have hone : Fin.last 1 = (1 : Fin 2) := rfl
  rw [MLPSpec.realize_succ, hlast, h, hone]
  ext i
  fin_cases i <;>
    simp [layerActivation_zero, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The reference input has margin one over class one. -/
theorem realize_center : spec.realize (spec.zeroBias weights) center = ![1, 0] := by
  norm_num [realize_eq]

/-- Class zero is certified on exactly the subsets of the open quadrant where the first input
coordinate is positive and the second is negative. -/
theorem certifiedOn_zero_iff {S : Set (Fin 2 → ℝ)} :
    CertifiedOn (spec.realize (spec.zeroBias weights)) S 0 ↔
      ∀ x ∈ S, 0 < x 0 ∧ x 1 < 0 := by
  rw [certifiedOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  simp [realize_eq, Fin.forall_fin_two, sub_pos]

private theorem certifiedOn_ball_one :
    CertifiedOn (spec.realize (spec.zeroBias weights)) (ball center 1) 0 := by
  rw [certifiedOn_zero_iff]
  intro x hx
  have h := (dist_pi_lt_iff zero_lt_one).1 (mem_ball.1 hx)
  have h₀ := h 0
  have h₁ := h 1
  simp only [Real.dist_eq, center_zero, center_one, abs_lt] at h₀ h₁
  constructor <;> linarith

private theorem not_certifiedOn_ball_of_one_lt {r : ℝ} (hr : 1 < r) :
    ¬ CertifiedOn (spec.realize (spec.zeroBias weights)) (ball center r) 0 := by
  rw [certifiedOn_zero_iff]
  intro h
  have hd : dist (![0, -1] : Fin 2 → ℝ) center < r := by
    rw [dist_pi_lt_iff (zero_lt_one.trans hr)]
    intro i
    fin_cases i
    · simpa [Real.dist_eq] using hr
    · simpa [Real.dist_eq] using zero_lt_one.trans hr
  simpa using (h ![0, -1] (mem_ball.2 hd)).1

/-- The exact open-ball certified radius at the reference input in the sup norm is one. -/
theorem certifiedRadius_realize :
    certifiedRadius (spec.realize (spec.zeroBias weights)) center 0 = 1 := by
  refine le_antisymm ?_ ((certifiedOn_ball_iff_le_certifiedRadius (r := 1)).1 certifiedOn_ball_one)
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  by_contra! h
  exact not_certifiedOn_ball_of_one_lt (by exact_mod_cast h)
    (certifiedOn_ball_iff_le_certifiedRadius.2 hr.le)

private theorem not_certifiedOn_ball_ofLp_of_one_lt {r : ℝ} (hr : 1 < r) :
    ¬ CertifiedOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ spec.realize (spec.zeroBias weights) (ofLp x))
      (ball (toLp 2 center) r) 0 := by
  rw [← Function.comp_def, certifiedOn_comp_iff, certifiedOn_zero_iff]
  intro h
  let y : EuclideanSpace ℝ (Fin 2) := toLp 2 center - PiLp.single 2 0 1
  have hy : y ∈ ball (toLp 2 center) r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, PiLp.norm_single, norm_one]
    exact hr
  have hbad : ofLp y 0 = 0 := by
    simp [y]
  simpa [hbad] using (h (ofLp y) ⟨y, hy, rfl⟩).1

/-- The exact open-ball certified radius at the reference input in the Euclidean norm is one. -/
theorem certifiedRadius_realize_ofLp :
    certifiedRadius
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ spec.realize (spec.zeroBias weights) (ofLp x))
      (toLp 2 center) 0 = 1 := by
  have h : CertifiedOn (spec.realize (spec.zeroBias weights))
      (ball (ofLp (toLp 2 center)) 1) 0 := by
    simpa only [ofLp_toLp] using certifiedOn_ball_one
  refine le_antisymm ?_ ((certifiedOn_ball_iff_le_certifiedRadius (r := 1)).1 h.comp_ofLp)
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  by_contra! h
  exact not_certifiedOn_ball_ofLp_of_one_lt (by exact_mod_cast h)
    (certifiedOn_ball_iff_le_certifiedRadius.2 hr.le)

private theorem ibpBounds_hidden (ε : ℝ) :
    spec.ibpBounds (spec.zeroBias weights) (center - Function.const _ ε)
      (center + Function.const _ ε) (1 : Fin 3) =
        (![max 0 (1 - ε), max 0 (-(2 * ε))], ![max 0 (1 + ε), max 0 (2 * ε)]) := by
  have h := spec.ibpBounds_succ (spec.zeroBias weights) (center - Function.const _ ε)
    (center + Function.const _ ε) (0 : Fin 2)
  rw [Fin.succ_zero_eq_one', Fin.castSucc_zero] at h
  rw [h]
  simp only [MLPSpec.ibpBounds_zero, MLPSpec.zeroBias_apply, weights_zero]
  ext p <;> fin_cases p <;>
    simp [layerActivation_zero, ibpAffine_fst, ibpAffine_snd,
      mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail] <;>
    congr 1 <;> ring

/-- The specification-layer lower bound on the gap for the radius-`ε` box about the reference
input. For `0 ≤ ε ≤ 1` this is `1 - 3 * ε`. -/
theorem ibpGapBounds_eq (ε : ℝ) :
    spec.ibpGapBounds (spec.zeroBias weights) (center - Function.const _ ε)
      (center + Function.const _ ε) 0 1 = max 0 (1 - ε) - max 0 (2 * ε) := by
  have hlast : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
  have hone : Fin.last 1 = (1 : Fin 2) := rfl
  rw [MLPSpec.ibpGapBounds_def, hlast, ibpBounds_hidden, hone]
  simp [ibpAffine_fst, MLPSpec.zeroBias_apply, mulVec, dotProduct, Fin.sum_univ_two,
    vecHead, vecTail]
  ring

/-- The interval gap bound is positive exactly when the box parameter is below one third. -/
theorem ibpGapBounds_pos_iff {ε : ℝ} :
    0 < spec.ibpGapBounds (spec.zeroBias weights) (center - Function.const _ ε)
      (center + Function.const _ ε) 0 1 ↔ ε < 1 / 3 := by
  rw [ibpGapBounds_eq, sub_pos, lt_max_iff, max_lt_iff, max_lt_iff]
  constructor
  · intro h
    linarith [h.resolve_left (by simp)]
  · intro h
    exact Or.inr ⟨by linarith, by linarith⟩

/-- For box radii below one third, the specification-layer interval bound certifies class zero. -/
theorem certifiedOn_Icc_of_ibp {ε : ℝ} (hε : ε < 1 / 3) :
    CertifiedOn (spec.realize (spec.zeroBias weights))
      (Icc (center - Function.const _ ε) (center + Function.const _ ε)) 0 := by
  refine spec.certifiedOn_Icc_of_ibpGapBounds _ (fun _ ↦ monotone_const.max monotone_id) ?_
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · exact ibpGapBounds_pos_iff.2 hε

end TauCeti.Examples.TwoNeuronReLU
