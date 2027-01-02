/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.Margin
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# The exact certified radius of a two-neuron ReLU network

Let `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` be the ReLU network with `W₁ = [[1, 0], [1, 1]]`,
`W₂ = [[1, -1], [0, 0]]` and zero biases, realized as a depth-two multilayer perceptron with all
widths two. Its logits are `(relu (x 0) - relu (x 0 + x 1), 0)`, so it
predicts the class `0` at `x` exactly when `0 < x 0` and `x 1 < 0`: the gap
`relu (x 0) - relu (x 0 + x 1)` is positive exactly on this open quadrant.

The certified radius of `f` with class `0` at `x` is therefore the distance from `x` to the
complement of the quadrant. In the sup norm and in the Euclidean norm alike it is
`max 0 (min (x 0) (-x 1))`. For `x` in the quadrant, the ball of radius `min (x 0) (-x 1)` stays in
the quadrant, and moving the coordinate of `x` of smaller absolute value to `0` gives a point of the
boundary at that distance. For `x` outside the quadrant no ball about `x` of positive radius lies in
the quadrant, and the radius is `0`. At `x₀ = (1, -1)`,
where the logits are `(1, 0)` and the margin is `1`, the certified radius is `1` in both norms.
These exact values are compared with the radii certified by the product bound, LipSDP, interval
bound propagation and CROWN in `TauCeti.Examples.Comparison`.

## Main declarations

* `TauCeti.Examples.ExactRadius.spec`, `TauCeti.Examples.ExactRadius.params`: the network.
* `TauCeti.Examples.ExactRadius.realize_params`: its logits, and
  `TauCeti.Examples.ExactRadius.realize_params_eq_mulVec`: the same as `W₂ *ᵥ relu (W₁ *ᵥ x)`.
* `TauCeti.Examples.ExactRadius.certifiedOn_zero_iff`: it is certified with class `0` exactly on
  the subsets of the open quadrant `0 < x 0`, `x 1 < 0`.
* `TauCeti.Examples.ExactRadius.certifiedRadius_eq`,
  `TauCeti.Examples.ExactRadius.certifiedRadius_ofLp_eq`: the certified radius at every point, in
  the sup norm and in the Euclidean norm.
* `TauCeti.Examples.ExactRadius.certifiedRadius_center`,
  `TauCeti.Examples.ExactRadius.certifiedRadius_ofLp_center`: the certified radius `1` at
  `(1, -1)`.
-/

public section

open Matrix Metric Set WithLp
open scoped NNReal ENNReal

namespace TauCeti.Examples.ExactRadius

open Neuromanifold

/-- The ReLU specification of depth two with all widths two. It is `TauCeti.reluSpec fun _ ↦ 2`,
spelled out as a reducible structure so that its widths reduce to `2` in the types of inputs,
parameters and logits. -/
abbrev spec : MLPSpec ℝ 2 where
  width _ := 2
  activation _ t := max 0 t

/-- The parameters `W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]`, with zero biases. -/
def params : spec.Parameters :=
  spec.zeroBias ![!![1, 0; 1, 1], !![1, -1; 0, 0]]

/-- The first layer computes the pre-activations `x 0` and `x 0 + x 1`. -/
@[simp]
theorem params_zero : params 0 = (!![1, 0; 1, 1], 0) := by
  simp [params]

/-- The second layer subtracts the second hidden unit from the first in the logit `0`, and
returns `0` as the logit `1`. -/
@[simp]
theorem params_one : params 1 = (!![1, -1; 0, 0], 0) := by
  simp [params]

/-- The reference input `x₀ = (1, -1)`. -/
def center : Fin 2 → ℝ :=
  ![1, -1]

/-- The first coordinate of the reference input. -/
@[simp]
theorem center_zero : center 0 = 1 :=
  (rfl)

/-- The second coordinate of the reference input. -/
@[simp]
theorem center_one : center 1 = -1 :=
  (rfl)

/-- The first layer, which produces the hidden layer, applies the rectifier. -/
@[simp]
theorem layerActivation_zero : spec.layerActivation 0 = fun t ↦ max 0 t := by
  rw [← Fin.castSucc_zero, spec.layerActivation_castSucc]

/-- The hidden layer of the network: the rectified pre-activations `x 0` and `x 0 + x 1`. -/
theorem evalPrefix_params_one (x : Fin 2 → ℝ) :
    spec.evalPrefix params x 1 = ![max 0 (x 0), max 0 (x 0 + x 1)] := by
  rw [← Fin.succ_zero_eq_one, MLPSpec.evalPrefix_succ]
  ext p
  fin_cases p <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The logits of the network are `(relu (x 0) - relu (x 0 + x 1), 0)`. -/
theorem realize_params (x : Fin 2 → ℝ) :
    spec.realize params x = ![max 0 (x 0) - max 0 (x 0 + x 1), 0] := by
  rw [MLPSpec.realize_succ]
  simp only [Fin.reduceLast, Fin.reduceCastSucc, evalPrefix_params_one, params_one]
  ext p
  fin_cases p <;> simp [sub_eq_add_neg]

/-- The logits of the network are `W₂ *ᵥ relu (W₁ *ᵥ x)`, with `W₁ = [[1, 0], [1, 1]]` and
`W₂ = [[1, -1], [0, 0]]`: the form in which the product-bound, LipSDP and CROWN certificates of
this network are stated. -/
theorem realize_params_eq_mulVec (x : Fin 2 → ℝ) :
    spec.realize params x =
      !![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q) := by
  rw [realize_params]
  ext p
  fin_cases p <;> simp [mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- At the reference input the logits are `(1, 0)`: the network predicts the class `0` with
margin `1`. -/
theorem realize_params_center : spec.realize params center = ![1, 0] := by
  norm_num [realize_params]

/-- The network is certified with class `0` on `S` exactly when `S` lies in the open quadrant
`0 < x 0`, `x 1 < 0`. -/
theorem certifiedOn_zero_iff {S : Set (Fin 2 → ℝ)} :
    CertifiedOn (spec.realize params) S 0 ↔ ∀ x ∈ S, 0 < x 0 ∧ x 1 < 0 := by
  rw [certifiedOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  simp [realize_params, Fin.forall_fin_two]

/-- The sup-norm ball of radius `min (x 0) (-x 1)` about `x` lies in the open quadrant. -/
private theorem certifiedOn_ball_min (x : Fin 2 → ℝ) :
    CertifiedOn (spec.realize params) (ball x (min (x 0) (-x 1))) 0 := by
  rw [certifiedOn_zero_iff]
  intro y hy
  have h₀ := (dist_le_pi_dist y x 0).trans_lt (mem_ball.1 hy)
  have h₁ := (dist_le_pi_dist y x 1).trans_lt (mem_ball.1 hy)
  simp only [Real.dist_eq, lt_min_iff, abs_lt] at h₀ h₁
  constructor <;> linarith [h₀.1.1, h₁.2.2]

/-- The certified radius in the sup norm is at least `min (x 0) (-x 1)`. -/
private theorem ofReal_min_le_certifiedRadius (x : Fin 2 → ℝ) :
    ENNReal.ofReal (min (x 0) (-x 1)) ≤ certifiedRadius (spec.realize params) x 0 := by
  refine certifiedOn_ball_iff_le_certifiedRadius.1 ((certifiedOn_ball_min x).mono fun y hy ↦ ?_)
  rw [mem_ball, Real.coe_toNNReal', lt_max_iff] at hy
  exact mem_ball.2 (hy.resolve_right dist_nonneg.not_gt)

/-- Moving the coordinate `k` of `x` to `0` leaves the open quadrant, at Euclidean distance
`|x k|`: no Euclidean ball about `x` of radius greater than `|x k|` is certified. -/
private theorem not_certifiedOn_ball_ofLp {x : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (k : Fin 2)
    (hk : |x k| < s) :
    ¬ CertifiedOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ spec.realize params (ofLp y))
      (ball x s) 0 := by
  intro h
  have hy : x - PiLp.single 2 k (x k) ∈ ball x s := by
    rwa [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, PiLp.norm_single,
      Real.norm_eq_abs]
  have hk₀ : ofLp (x - PiLp.single 2 k (x k) : EuclideanSpace ℝ (Fin 2)) k = 0 := by simp
  have := certifiedOn_zero_iff.1 (certifiedOn_comp_iff.1 h) _ (mem_image_of_mem ofLp hy)
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] at hk₀ <;> simp [hk₀] at this

/-- The certified radius in the Euclidean norm is at most `max 0 (min (x 0) (-x 1))`. -/
private theorem certifiedRadius_ofLp_le (x : EuclideanSpace ℝ (Fin 2)) :
    certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ spec.realize params (ofLp y)) x 0 ≤
      ENNReal.ofReal (min (x 0) (-x 1)) := by
  refine certifiedRadius_le_iff.2 fun s hs ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hs
  by_cases hx : 0 < x 0 ∧ x 1 < 0
  · rcases le_total (x 0) (-x 1) with h | h
    · exact not_certifiedOn_ball_ofLp 0 (by rw [abs_of_pos hx.1, ← min_eq_left h]; exact hs.1)
    · exact not_certifiedOn_ball_ofLp 1 (by rw [abs_of_neg hx.2, ← min_eq_right h]; exact hs.1)
  · exact fun h ↦ hx (certifiedOn_zero_iff.1 (certifiedOn_comp_iff.1 h) _
      (mem_image_of_mem ofLp (mem_ball_self hs.2)))

/-- **The exact certified radius, Euclidean norm.** The certified radius of the network with class
`0` at `x`, for the Euclidean norm on inputs, is `min (x 0) (-x 1)` when `x` lies in the open
quadrant `0 < x 0`, `x 1 < 0`, and `0` otherwise. -/
theorem certifiedRadius_ofLp_eq (x : EuclideanSpace ℝ (Fin 2)) :
    certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ spec.realize params (ofLp y)) x 0 =
      ENNReal.ofReal (min (x 0) (-x 1)) :=
  le_antisymm (certifiedRadius_ofLp_le x) <| (ofReal_min_le_certifiedRadius (ofLp x)).trans
    (certifiedRadius_le_certifiedRadius_ofLp _ x 0)

/-- **The exact certified radius, sup norm.** The certified radius of the network with class `0`
at `x`, for the sup norm on inputs, is `min (x 0) (-x 1)` when `x` lies in the open quadrant
`0 < x 0`, `x 1 < 0`, and `0` otherwise. -/
theorem certifiedRadius_eq (x : Fin 2 → ℝ) :
    certifiedRadius (spec.realize params) x 0 = ENNReal.ofReal (min (x 0) (-x 1)) := by
  refine le_antisymm ?_ (ofReal_min_le_certifiedRadius x)
  simpa using (certifiedRadius_le_certifiedRadius_ofLp (spec.realize params) (toLp 2 x) 0).trans
    (certifiedRadius_ofLp_le (toLp 2 x))

/-- At the reference input `(1, -1)` the certified radius in the sup norm is `1`. -/
theorem certifiedRadius_center : certifiedRadius (spec.realize params) center 0 = 1 := by
  norm_num [certifiedRadius_eq]

/-- At the reference input `(1, -1)` the certified radius in the Euclidean norm is `1`. -/
theorem certifiedRadius_ofLp_center :
    certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ spec.realize params (ofLp y))
      (toLp 2 center) 0 = 1 := by
  norm_num [certifiedRadius_ofLp_eq]

end TauCeti.Examples.ExactRadius
