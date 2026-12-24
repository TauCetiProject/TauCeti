/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import TauCeti.Topology.Circle.Normalize
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange

/-!
# Directions along the ends of the pair of pants

On the pair of pants `S = ℂ ∖ {0, 1}` the directions of `z` and of `1 - z`
(`Complex.circleDirection`) are continuous maps to the unit circle which wind once around the
puncture at `0`, respectively at `1`, and not around the other input puncture. This file computes
their limits along the three ends, in the end charts `φ_q = TauCeti.Floer.endChart q`, jointly
with the angular coordinate `t`:

| end | direction of `z` | direction of `1 - z` |
| --- | --- | --- |
| `0` | `e^(-2πit)` | `1` |
| `1` | `1` | `e^(-2πit)` |
| `∞` | `e^(-2πit)` | `-e^(-2πit)` |

The limits at the end `1` follow from those at the end `0` through the exchange `w ↦ 1 - w` of the
two input punctures, which carries one end chart to the other.

Composing the inverse of one of these directions with a loop of automorphisms of a vector space
gives an automorphism-valued map on `S` which realizes the loop at one input end (the inverse of
`e^(-2πit)` is `e^(2πit)`), is asymptotically constant at the other, and carries the loop, up to a
half turn, to the output end. This is how the asymptotic values of a frame along a pair of pants
are changed at the inputs at the price of the same change at the output.

## Main results

* `TauCeti.Floer.continuousOn_circleDirection_equivRealProdCLM_symm`,
  `TauCeti.Floer.continuousOn_circleDirection_one_sub_equivRealProdCLM_symm`: the two directions
  are continuous on `S`.
* `TauCeti.Floer.tendsto_circleDirection_endChart_zero`,
  `TauCeti.Floer.tendsto_circleDirection_endChart_one`,
  `TauCeti.Floer.tendsto_circleDirection_endChart_inf`: the limits of the direction of `z`.
* `TauCeti.Floer.tendsto_circleDirection_one_sub_endChart_zero`,
  `TauCeti.Floer.tendsto_circleDirection_one_sub_endChart_one`,
  `TauCeti.Floer.tendsto_circleDirection_one_sub_endChart_inf`: the limits of the direction of
  `1 - z`.
-/

public section

open Complex Filter Topology TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- The direction of `z` is continuous on the pair of pants. -/
theorem continuousOn_circleDirection_equivRealProdCLM_symm :
    ContinuousOn (fun z : ℝ × ℝ ↦ circleDirection (equivRealProdCLM.symm z))
      thricePuncturedSphereReal :=
  equivRealProdCLM.symm.continuous.continuousOn.circleDirection fun _ hz ↦
    (mem_thricePuncturedSphereReal_iff.1 hz).1

/-- The direction of `1 - z` is continuous on the pair of pants. -/
theorem continuousOn_circleDirection_one_sub_equivRealProdCLM_symm :
    ContinuousOn (fun z : ℝ × ℝ ↦ circleDirection (1 - equivRealProdCLM.symm z))
      thricePuncturedSphereReal :=
  (continuous_const.sub equivRealProdCLM.symm.continuous).continuousOn.circleDirection fun _ hz ↦
    sub_ne_zero.2 (mem_thricePuncturedSphereReal_iff.1 hz).2.symm

/-- The exponential of the end charts in polar form. -/
private theorem exp_neg_two_pi_mul (z : ℝ × ℝ) :
    Complex.exp (-(2 * (Real.pi : ℂ)) * equivRealProdCLM.symm z) =
      (Real.exp (-(2 * Real.pi * z.1)) : ℂ) * Circle.exp (-(2 * Real.pi * z.2)) := by
  rw [Circle.coe_exp, ofReal_exp, ← Complex.exp_add, equivRealProdCLM_symm_apply]
  congr 1
  push_cast
  ring

private theorem symm_endChart_zero (z : ℝ × ℝ) : equivRealProdCLM.symm (endChart .zero z) =
    ((Real.exp (-(2 * Real.pi * z.1)) / 2 : ℝ) : ℂ) * Circle.exp (-(2 * Real.pi * z.2)) := by
  rw [equivRealProdCLM_symm_endChart, Puncture.cylindricalEndLift_zero]
  beta_reduce
  rw [exp_neg_two_pi_mul]
  push_cast
  ring

/-- The exchange `w ↦ 1 - w` carries the end chart at `1` to the end chart at `0`. -/
private theorem one_sub_symm_endChart_one (z : ℝ × ℝ) :
    1 - equivRealProdCLM.symm (endChart .one z) = equivRealProdCLM.symm (endChart .zero z) := by
  rw [equivRealProdCLM_symm_endChart, equivRealProdCLM_symm_endChart,
    Puncture.one_sub_cylindricalEndLift_one]

private theorem symm_endChart_inf (z : ℝ × ℝ) : equivRealProdCLM.symm (endChart .inf z) =
    ((2 * Real.exp (-(2 * Real.pi * z.1)) : ℝ) : ℂ) * Circle.exp (-(2 * Real.pi * z.2)) := by
  rw [equivRealProdCLM_symm_endChart, Puncture.cylindricalEndLift_inf]
  beta_reduce
  rw [exp_neg_two_pi_mul]
  push_cast
  ring

private theorem tendsto_circle_exp (l : Filter ℝ) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦ Circle.exp (-(2 * Real.pi * z.2))) (l ×ˢ 𝓝 t)
      (𝓝 (Circle.exp (-(2 * Real.pi * t)))) :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Circle.exp (-(2 * Real.pi * t))).tendsto t).comp
    tendsto_snd

/-- Along the end at `0`, the direction of `z` converges to `e^(-2πit)`. -/
theorem tendsto_circleDirection_endChart_zero (t : ℝ) :
    Tendsto (fun z ↦ circleDirection (equivRealProdCLM.symm (endChart .zero z))) (atTop ×ˢ 𝓝 t)
      (𝓝 (Circle.exp (-(2 * Real.pi * t)))) :=
  (tendsto_circle_exp atTop t).congr fun z ↦ by
    rw [symm_endChart_zero, circleDirection_ofReal_mul_of_pos (by positivity), circleDirection_coe]

/-- Along the end at `∞`, the direction of `z` converges to `e^(-2πit)`. -/
theorem tendsto_circleDirection_endChart_inf (t : ℝ) :
    Tendsto (fun z ↦ circleDirection (equivRealProdCLM.symm (endChart .inf z))) (atBot ×ˢ 𝓝 t)
      (𝓝 (Circle.exp (-(2 * Real.pi * t)))) :=
  (tendsto_circle_exp atBot t).congr fun z ↦ by
    rw [symm_endChart_inf, circleDirection_ofReal_mul_of_pos (by positivity), circleDirection_coe]

/-- A direction factor times a radius tending to zero tends to zero. -/
private theorem tendsto_ofReal_mul_circle {l : Filter (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hr : Tendsto r l (𝓝 0)) (w : ℝ × ℝ → Circle) :
    Tendsto (fun z ↦ (r z : ℂ) * w z) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (tendsto_zero_iff_norm_tendsto_zero.1 hr).congr fun z ↦ by simp

private theorem tendsto_exp_div_two (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦ Real.exp (-(2 * Real.pi * z.1)) / 2) (atTop ×ˢ 𝓝 t) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * Real.pi * s)) / 2) atTop (𝓝 (0 / 2)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.two_pi_pos)).div_const 2
  rw [zero_div] at h
  exact h.comp tendsto_fst

private theorem tendsto_circleDirection_one_sub {l : Filter (ℝ × ℝ)} {g : ℝ × ℝ → ℂ}
    (hg : Tendsto g l (𝓝 0)) : Tendsto (fun z ↦ circleDirection (1 - g z)) l (𝓝 1) := by
  have h := (continuousAt_circleDirection one_ne_zero).tendsto.comp
    (by simpa using hg.const_sub 1 : Tendsto (fun z ↦ 1 - g z) l (𝓝 1))
  rwa [circleDirection_one] at h

/-- Along the end at `0`, the direction of `1 - z` converges to `1`. -/
theorem tendsto_circleDirection_one_sub_endChart_zero (t : ℝ) :
    Tendsto (fun z ↦ circleDirection (1 - equivRealProdCLM.symm (endChart .zero z)))
      (atTop ×ˢ 𝓝 t) (𝓝 1) :=
  tendsto_circleDirection_one_sub
    ((tendsto_ofReal_mul_circle (tendsto_exp_div_two t) _).congr fun z ↦
      (symm_endChart_zero z).symm)

/-- Along the end at `1`, the direction of `1 - z` converges to `e^(-2πit)`. -/
theorem tendsto_circleDirection_one_sub_endChart_one (t : ℝ) :
    Tendsto (fun z ↦ circleDirection (1 - equivRealProdCLM.symm (endChart .one z)))
      (atTop ×ˢ 𝓝 t) (𝓝 (Circle.exp (-(2 * Real.pi * t)))) :=
  (tendsto_circleDirection_endChart_zero t).congr fun z ↦ by rw [one_sub_symm_endChart_one]

/-- Along the end at `1`, the direction of `z` converges to `1`. -/
theorem tendsto_circleDirection_endChart_one (t : ℝ) :
    Tendsto (fun z ↦ circleDirection (equivRealProdCLM.symm (endChart .one z))) (atTop ×ˢ 𝓝 t)
      (𝓝 1) :=
  (tendsto_circleDirection_one_sub_endChart_zero t).congr fun z ↦ by
    rw [← one_sub_symm_endChart_one, sub_sub_cancel]

/-- Along the end at `∞`, the direction of `1 - z` converges to `-e^(-2πit)`, the direction of
`z` turned by a half turn. -/
theorem tendsto_circleDirection_one_sub_endChart_inf (t : ℝ) :
    Tendsto (fun z ↦ circleDirection (1 - equivRealProdCLM.symm (endChart .inf z)))
      (atBot ×ˢ 𝓝 t) (𝓝 (Circle.exp Real.pi * Circle.exp (-(2 * Real.pi * t)))) := by
  -- `1 - 2 r w = 2 r · w · (w⁻¹ / (2 r) - 1)`, where the last factor converges to `-1`.
  have hr : Tendsto (fun z : ℝ × ℝ ↦ (2 * Real.exp (-(2 * Real.pi * z.1)))⁻¹) (atBot ×ˢ 𝓝 t)
      (𝓝 0) := by
    have h : Tendsto (fun s : ℝ ↦ 2 * Real.exp (-(2 * Real.pi * s))) atBot atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp
        (tendsto_id.const_mul_atBot Real.two_pi_pos))).const_mul_atTop two_pos
    exact h.inv_tendsto_atTop.comp tendsto_fst
  have hg : Tendsto (fun z : ℝ × ℝ ↦ (((2 * Real.exp (-(2 * Real.pi * z.1)))⁻¹ : ℝ) : ℂ) *
      ((Circle.exp (-(2 * Real.pi * z.2)))⁻¹ : Circle) - 1) (atBot ×ˢ 𝓝 t) (𝓝 (-1)) := by
    have h := (tendsto_ofReal_mul_circle hr
      fun z ↦ (Circle.exp (-(2 * Real.pi * z.2)))⁻¹).sub_const 1
    rwa [zero_sub] at h
  have hd := (continuousAt_circleDirection (neg_ne_zero.2 one_ne_zero)).tendsto.comp hg
  have hπ : circleDirection (-1) = Circle.exp Real.pi := by
    rw [← circleDirection_coe (Circle.exp Real.pi), Circle.coe_exp, exp_pi_mul_I]
  rw [hπ] at hd
  rw [mul_comm]
  refine ((tendsto_circle_exp atBot t).mul hd).congr' ?_
  filter_upwards [hg.eventually_ne (neg_ne_zero.2 one_ne_zero)] with z hz
  rw [Function.comp_apply, ← circleDirection_smul _ hz,
    ← circleDirection_ofReal_mul_of_pos
      (by positivity : 0 < 2 * Real.exp (-(2 * Real.pi * z.1))) (_ • _), symm_endChart_inf]
  congr 1
  have h2 : ((2 * Real.exp (-(2 * Real.pi * z.1)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (by positivity)
  rw [Circle.smul_def, smul_eq_mul, ofReal_inv, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero]

end TauCeti.Floer
