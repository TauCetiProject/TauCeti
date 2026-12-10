/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
public import TauCeti.Analysis.PDE.MaximumPrinciple.IntervalHopf
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The maximum principle and Hopf's lemma on intervals

This file tests the classical maximum principle and Hopf's boundary-point lemma for the
non-divergence-form operator `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu`, and Hopf's lemma for weak
supersolutions on an interval, on explicit functions of one variable. The classical statements
live on `ℝⁿ = EuclideanSpace ℝ ι`, so here `ι = Fin 1` and an interval `[c - r, c + r]` is the
closed ball of radius `r` about the point with coordinate `c`. Throughout `a = 1` and `b = 0`, so
that `L u = u''`.

In the convention of `TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, a
subsolution satisfies `c u ≤ L u` and the zeroth-order coefficient is asked to be nonnegative,
`c ≥ 0`. In Gilbarg–Trudinger's notation the operator is `L' = L - c` and the sign condition is
`c' = -c ≤ 0`.

* **The sign condition is necessary.** On `[0, π]` the function `u = sin x` vanishes at both
  endpoints and solves `u'' + u = 0`, that is `c u ≤ L u` with `c = -1`
  (`sum_mul_fderiv_fderiv_add_fderiv_sin`). It equals `1` at the interior point `π / 2`. So the
  weak maximum principle fails for `c = -1`, with all its other hypotheses in force
  (`not_forall_le_zero_of_neg_mul_le_sum_mul_fderiv_fderiv_add_fderiv`).
* **The principle is for subsolutions only.** On `[0, 1]` the function `u = x (1 - x)` vanishes at
  both endpoints and has `u'' = -2 ≤ 0` (`sum_mul_fderiv_fderiv_add_fderiv_mul_one_sub`). It is a
  supersolution, so the weak minimum principle applies and gives `u ≥ 0`
  (`zero_le_mul_one_sub_of_mem_closedBall`), and its maximum `1 / 4` is attained at `1 / 2`,
  inside (`isMaxOn_mul_one_sub`, `apply_mul_one_sub_single_half`).
* **Classical Hopf.** On `(-1, 1)` the function `v = -(x + 1)` has `v'' = 0`, so it is a
  subsolution for `c = 0`, and its maximum `0` over the closed interval is attained only at
  `x₀ = -1`, where the outer normal is `-1`. Hopf's lemma applies
  (`exists_pos_mul_le_sub_neg_add_one`), and the inward difference quotient
  `(v(-1) - v(-1 + t)) / t` is exactly `1` (`sub_neg_add_one_single_neg_one`).
* **Weak Hopf.** With the roles reversed, `u = x + 1` is the instance the one-dimensional lemma
  for weak supersolutions must produce: as an element of `W^{1,2}(-1, 1)`
  (`intervalCoordAddOne`) it is a weak supersolution of `u'' ≤ 0`
  (`isIntervalWeakSupersolution_intervalCoordAddOne`), its continuous representative vanishes at
  `-1` and is positive on `(-1, 1)`, so Hopf's lemma applies
  (`exists_pos_mul_le_intervalRepresentativeL_intervalCoordAddOne`), and the representative is
  `x + 1`, with inward quotient `1` at `-1`
  (`intervalRepresentativeL_intervalCoordAddOne_projIcc_neg_one_add`). The weak lemma needs no
  regularity of the coefficients in one dimension; in dimension at least two the
  divergence-form Hopf lemma needs some.
* **The flux of a weak supersolution may jump.** The concave corner `min (x + 1) (1 + x / 3)`, as
  an element of `W^{1,2}(-1, 1)` (`intervalCorner`), is a weak supersolution of `u'' ≤ 0`
  (`isIntervalWeakSupersolution_intervalCorner`) that vanishes at `-1` and is positive on
  `(-1, 1)`, so it satisfies every hypothesis of the weak Hopf lemma. Its flux `u'` is `1` on
  `(-1, 0)` and `1 / 3` on `(0, 1)`, so it agrees almost everywhere with no continuous function
  (`not_exists_continuousOn_gradient_intervalCorner_ae_eq`), let alone an absolutely continuous
  one (`not_exists_absolutelyContinuousOnInterval_gradient_intervalCorner_ae_eq`). Locally bounded
  variation, which
  `TauCeti.PDE.IsIntervalWeakSupersolution.exists_locallyBoundedVariationOn_ae_eq` gives for
  every weak supersolution, is the right regularity for the flux.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 3.1 (the weak maximum principle and the role of the sign condition) and Lemma 3.4
  (Hopf's boundary-point lemma).
-/

public section

noncomputable section

namespace TauCeti.Examples.MaximumPrincipleInterval

open Metric Set Filter MeasureTheory
open scoped Real

/-! ### The sign condition: `sin x` on `[0, π]` -/

/-- `u = sin x` solves `u'' = -u`: with `a = 1` and `b = 0`, `L u = -sin x`. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_sin (x : EuclideanSpace ℝ (Fin 1)) :
    ∑ i, ∑ j, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
        fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0)) x 0 =
    -Real.sin (x 0) := by
  rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_fin_one]
  simp [Real.deriv_sin, Real.deriv_cos']

/-- **The sign condition of the weak maximum principle is necessary.** On `[0, π]`, the closed
ball of radius `π / 2` about the point `π / 2`, the weak maximum principle
`TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier` fails for the operator
`L u = u''` with the zeroth-order coefficient `c = -1`: the function `sin x` is continuous, `C²`,
satisfies `c u ≤ L u` and is `≤ 0` on the frontier, yet it is positive at `π / 2`. The coefficients
`a = 1` and `b = 0` satisfy the other hypotheses of the principle with `λ = 1` and `β = 0`, so only
`c ≥ 0` is violated. -/
theorem not_forall_le_zero_of_neg_mul_le_sum_mul_fderiv_fderiv_add_fderiv :
    ¬ ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContinuousOn f (closedBall (EuclideanSpace.single 0 (π / 2)) (π / 2)) →
      (∀ ⦃x⦄, x ∈ interior (closedBall (EuclideanSpace.single 0 (π / 2)) (π / 2)) →
        ContDiffAt ℝ 2 f x) →
      (∀ ⦃x⦄, x ∈ interior (closedBall (EuclideanSpace.single 0 (π / 2)) (π / 2)) →
        -1 * f x ≤ ∑ i, ∑ j, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
            fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ f x 0) →
      (∀ ⦃x⦄, x ∈ frontier (closedBall (EuclideanSpace.single 0 (π / 2)) (π / 2)) →
        f x ≤ 0) →
      ∀ ⦃x⦄, x ∈ closedBall (EuclideanSpace.single 0 (π / 2)) (π / 2) → f x ≤ 0 := by
  intro h
  have hle := h (fun y ↦ Real.sin (y 0))
    (by fun_prop) (fun x _ ↦ Real.contDiff_sin.contDiffAt.comp x (by fun_prop))
    (fun x _ ↦ by rw [sum_mul_fderiv_fderiv_add_fderiv_sin, neg_one_mul])
    (fun x hx ↦ ?_) (mem_closedBall_self (by positivity))
  · norm_num at hle
  · -- The frontier is the sphere: the two endpoints `0` and `π`, where `sin` vanishes.
    rw [frontier_closedBall _ (by positivity), EuclideanSpace.mem_sphere_fin_one (by positivity)]
      at hx
    simp only [PiLp.single_apply, ↓reduceIte, sub_self, add_halves] at hx
    rcases hx with hx | hx
    · rw [hx, Real.sin_zero]
    · rw [hx, Real.sin_pi]

/-! ### Supersolutions: `x (1 - x)` on `[0, 1]` -/

/-- `u = x (1 - x)` has `u'' = -2`: with `a = 1` and `b = 0`, `L u = -2`. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_mul_one_sub (x : EuclideanSpace ℝ (Fin 1)) :
    ∑ i, ∑ j, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
        fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * (1 - y 0)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * (1 - y 0)) x 0 = -2 := by
  have hD : deriv (fun t : ℝ ↦ t * (1 - t)) = fun t ↦ 1 - 2 * t := funext fun t ↦ by
    rw [((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)).deriv]
    ring
  rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_fin_one _ fun t ↦ t * (1 - t), hD,
    (((hasDerivAt_id' (x 0)).const_mul 2).const_sub 1).deriv, Matrix.one_apply_eq,
    PiLp.zero_apply]
  ring

/-- **The weak minimum principle for the supersolution `x (1 - x)`.** On `[0, 1]`, the closed ball
of radius `1 / 2` about the point `1 / 2`, the function `x (1 - x)` satisfies `L u ≤ 0 = c u` with
`c = 0` and vanishes on the frontier, so the weak minimum principle
`TauCeti.PDE.ge_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_ge_frontier` bounds it below by `0`. -/
theorem zero_le_mul_one_sub_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ closedBall (EuclideanSpace.single 0 (1 / 2)) (1 / 2)) :
    0 ≤ x 0 * (1 - x 0) := by
  refine TauCeti.PDE.ge_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_ge_frontier
    (isCompact_closedBall _ _) (a := fun _ ↦ 1) (b := fun _ ↦ 0) (c := fun _ ↦ 0)
    (f := fun y ↦ y 0 * (1 - y 0)) (β := 0) one_pos
    (fun _ _ ξ ↦ by rw [TauCeti.PDE.toQuadraticForm'_one, one_mul]) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) le_rfl (by fun_prop) (fun x _ ↦ by fun_prop)
    (fun x _ ↦ by rw [sum_mul_fderiv_fderiv_add_fderiv_mul_one_sub]; norm_num) (fun x hx ↦ ?_) hx
  -- The frontier is the sphere: the two endpoints `0` and `1`, where `x (1 - x)` vanishes.
  rw [frontier_closedBall _ (by norm_num), EuclideanSpace.mem_sphere_fin_one (by norm_num)] at hx
  simp only [PiLp.single_apply, ↓reduceIte] at hx
  rcases hx with hx | hx <;> rw [hx] <;> norm_num

/-- **A supersolution may have an interior maximum.** The supersolution `x (1 - x)` of
`zero_le_mul_one_sub_of_mem_closedBall` attains its maximum over `[0, 1]` at the interior point
`1 / 2`, although it vanishes on the frontier: the weak maximum principle is a statement about
subsolutions only. -/
theorem isMaxOn_mul_one_sub :
    IsMaxOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * (1 - y 0))
      (closedBall (EuclideanSpace.single 0 (1 / 2)) (1 / 2)) (EuclideanSpace.single 0 (1 / 2)) :=
  isMaxOn_iff.2 fun x _ ↦ by
    simp only [PiLp.single_apply, ↓reduceIte]
    nlinarith [sq_nonneg (x 0 - 1 / 2)]

/-- The maximum of `x (1 - x)` over `[0, 1]` is `1 / 4`. -/
theorem apply_mul_one_sub_single_half :
    (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 1)) 0 *
      (1 - (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 1)) 0) = 1 / 4 := by
  norm_num

/-! ### Classical Hopf: `-(x + 1)` on `(-1, 1)` -/

/-- `v = -(x + 1)` has `v'' = 0`: with `a = 1` and `b = 0`, `L v = 0`. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_neg_add_one (x : EuclideanSpace ℝ (Fin 1)) :
    ∑ i, ∑ j, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
        fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 1) ↦ -(y 0 + 1)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(y 0 + 1)) x 0 = 0 := by
  have hD : deriv (fun t : ℝ ↦ -(t + 1)) = fun _ ↦ -1 := funext fun t ↦ by
    rw [((hasDerivAt_id' t).add_const 1).fun_neg.deriv]
  rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_fin_one _ fun t ↦ -(t + 1), hD, deriv_const,
    PiLp.zero_apply]
  ring

/-- **Classical Hopf on `(-1, 1)`.** The function `v = -(x + 1)` is a subsolution of `L v = v''`
with `c = 0` on the ball `(-1, 1)` of radius `1` about `0`, and is strictly below its value `0` at
the boundary point `x₀ = -1`, where the outer normal `(x₀ - 0) / 1` is `-1`. So Hopf's lemma
`TauCeti.PDE.exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv` bounds its inward
difference quotient at `x₀` below by a positive constant. -/
theorem exists_pos_mul_le_sub_neg_add_one :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      ε * t ≤ -((EuclideanSpace.single 0 (-1) : EuclideanSpace ℝ (Fin 1)) 0 + 1) -
        -((EuclideanSpace.single 0 (-1) - t • ((1 : ℝ)⁻¹ •
          (EuclideanSpace.single 0 (-1) - 0)) : EuclideanSpace ℝ (Fin 1)) 0 + 1) := by
  refine TauCeti.PDE.exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := fun _ ↦ 1) (b := fun _ ↦ 0) (c := fun _ ↦ 0) (u := fun y ↦ -(y 0 + 1)) (Λ := 1)
    (β := 0) (γ := 0) one_pos ?_ one_pos
    (fun _ _ ξ ↦ by rw [TauCeti.PDE.toQuadraticForm'_one, one_mul]) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (fun x _ ↦ by fun_prop)
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ -(y 0 + 1)).continuousWithinAt
    (fun x _ ↦ by rw [sum_mul_fderiv_fderiv_add_fderiv_neg_add_one, zero_mul])
    (fun x hx ↦ ?_) (Or.inl fun _ _ ↦ rfl)
  · rw [EuclideanSpace.mem_sphere_fin_one zero_le_one]
    simp
  · rw [EuclideanSpace.mem_ball_fin_one, PiLp.zero_apply] at hx
    simp only [PiLp.single_apply, ↓reduceIte]
    linarith [hx.1]

/-- The inward difference quotient of `v = -(x + 1)` at `x₀ = -1` is exactly `1`:
`v (x₀) - v (x₀ - t ν) = t` for the outer normal `ν = -1`. -/
theorem sub_neg_add_one_single_neg_one (t : ℝ) :
    -((EuclideanSpace.single 0 (-1) : EuclideanSpace ℝ (Fin 1)) 0 + 1) -
        -((EuclideanSpace.single 0 (-1) - t • ((1 : ℝ)⁻¹ •
          (EuclideanSpace.single 0 (-1) - 0)) : EuclideanSpace ℝ (Fin 1)) 0 + 1) = t := by
  simp only [inv_one, one_smul, sub_zero, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
    ↓reduceIte, smul_eq_mul]
  ring

/-! ### Weak Hopf: `x + 1` in `W^{1,2}(-1, 1)` -/

local instance : IsFiniteMeasure (volume.restrict
    ((⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- The function `x + 1` as an element of `W^{1,2}(-1, 1)`. -/
def intervalCoordAddOne : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  W1p.intervalCoord + W1p.const 1

/-- The continuous representative of `intervalCoordAddOne` on `[-1, 1]` is `x + 1`. -/
theorem intervalRepresentativeL_intervalCoordAddOne (t : Icc (-1 : ℝ) 1) :
    W1p.intervalRepresentativeL (by norm_num) intervalCoordAddOne t = t.val + 1 := by
  rw [intervalCoordAddOne, map_add, ContinuousMap.add_apply,
    W1p.intervalRepresentativeL_intervalCoord, W1p.intervalRepresentativeL_const,
    ContinuousMap.const_apply]

/-- The weak derivative of `intervalCoordAddOne` is `1`. -/
theorem gradient_intervalCoordAddOne :
    W1p.gradient intervalCoordAddOne =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun _ ↦ 1 := by
  rw [intervalCoordAddOne, W1p.gradient_add_const]
  exact W1p.gradient_intervalCoord

/-- **`x + 1` is a weak supersolution of `u'' ≤ 0`** on `(-1, 1)`: with `a = 1` and
`b = c = d = 0`, the pairing `∫ u' w'` vanishes for every `w ∈ W^{1,2}_0(-1, 1)`, since `u' = 1`
and `w'` has integral zero. -/
theorem isIntervalWeakSupersolution_intervalCoordAddOne :
    TauCeti.PDE.IsIntervalWeakSupersolution (fun _ ↦ 1) 0 0 0 intervalCoordAddOne := by
  refine TauCeti.PDE.IsIntervalWeakSupersolution.of_integral_nonneg (memLp_top_const 1)
    MemLp.zero' MemLp.zero' integrableOn_zero fun w _ ↦ ?_
  have hw := W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule
    (by norm_num : (-1 : ℝ) ≤ 1) w.property
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at hw
  refine le_of_eq ?_
  rw [← hw]
  refine integral_congr_ae ?_
  filter_upwards [gradient_intervalCoordAddOne] with y hy
  simp [hy]

/-- **Weak Hopf on `(-1, 1)`.** The weak supersolution `x + 1` vanishes at `-1` and is positive on
`(-1, 1)`, so Hopf's lemma for weak supersolutions on an interval,
`TauCeti.PDE.IsIntervalWeakSupersolution.exists_pos_mul_le_intervalRepresentativeL`, bounds its
growth away from `-1` below by a positive linear rate. -/
theorem exists_pos_mul_le_intervalRepresentativeL_intervalCoordAddOne :
    ∃ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ε * h ≤ W1p.intervalRepresentativeL (by norm_num)
      intervalCoordAddOne (projIcc (-1 : ℝ) 1 (by norm_num) (-1 + h)) := by
  refine isIntervalWeakSupersolution_intervalCoordAddOne.exists_pos_mul_le_intervalRepresentativeL
    (by norm_num) (lam := 1) (Λ := 1) (β := 0) one_pos (ae_of_all _ fun _ ↦ le_rfl)
    (ae_of_all _ fun _ ↦ le_rfl) aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ abs_zero.le) aestronglyMeasurable_const
    integrableOn_zero integrableOn_zero
    (by rw [intervalRepresentativeL_intervalCoordAddOne]; norm_num) fun t ht ↦ ?_
  rw [intervalRepresentativeL_intervalCoordAddOne, projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩]
  linarith [ht.1]

/-- The inward difference quotient of `x + 1` at `-1` is exactly `1`: its continuous representative
at `-1 + h` is `h`, for `0 ≤ h ≤ 2`. -/
theorem intervalRepresentativeL_intervalCoordAddOne_projIcc_neg_one_add {h : ℝ} (h₀ : 0 ≤ h)
    (h₂ : h ≤ 2) :
    W1p.intervalRepresentativeL (by norm_num) intervalCoordAddOne
      (projIcc (-1 : ℝ) 1 (by norm_num) (-1 + h)) = h := by
  rw [intervalRepresentativeL_intervalCoordAddOne, projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  ring

/-! ### A corner: the flux of a weak supersolution may jump -/

/-- The slope `1` on `(-∞, 0]` and `1 / 3` on `(0, ∞)`. -/
def cornerSlope (y : ℝ) : ℝ := if y ≤ 0 then 1 else 1 / 3

/-- `cornerSlope` is square integrable on `(-1, 1)`. -/
theorem memLp_cornerSlope :
    MemLp cornerSlope 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  MemLp.of_bound (Measurable.ite measurableSet_Iic measurable_const
    measurable_const).aestronglyMeasurable 1
    (.of_forall fun y ↦ by unfold cornerSlope; split_ifs <;> norm_num)

/-- The concave function `min (x + 1) (1 + x / 3)` as an element of `W^{1,2}(-1, 1)`, built as the
primitive of `cornerSlope` vanishing at `-1` (`intervalRepresentativeL_intervalCorner`). -/
def intervalCorner : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  (W1p.exists_intervalRepresentativeL_eq_and_gradient_ae_eq (by norm_num)
    (left_mem_Icc.2 (by norm_num)) 0 memLp_cornerSlope).choose

/-- `cornerSlope` is antitone. -/
theorem antitone_cornerSlope : Antitone cornerSlope := fun x y hxy ↦ by
  unfold cornerSlope
  split_ifs <;> linarith

/-- The continuous representative of `intervalCorner` is `min (x + 1) (1 + x / 3)`. -/
theorem intervalRepresentativeL_intervalCorner (t : Icc (-1 : ℝ) 1) :
    W1p.intervalRepresentativeL (by norm_num) intervalCorner t =
      min (t.val + 1) (1 + t.val / 3) := by
  rw [intervalCorner, (W1p.exists_intervalRepresentativeL_eq_and_gradient_ae_eq (by norm_num)
    (left_mem_Icc.2 (by norm_num)) 0 memLp_cornerSlope).choose_spec.1 t, zero_add]
  have hi (s r : ℝ) : IntervalIntegrable cornerSlope volume s r :=
    antitone_cornerSlope.intervalIntegrable
  -- The slope is `1` up to `0` and `1 / 3` after it.
  have hone (r : ℝ) (hr : -1 ≤ r) (hr0 : r ≤ 0) : ∫ s in (-1 : ℝ)..r, cornerSlope s = r + 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun y hy ↦ ?_,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add]
    rw [uIcc_of_le hr] at hy
    simp [cornerSlope, hy.2.trans hr0]
  rcases le_or_gt t.val 0 with ht | ht
  · rw [hone t t.property.1 ht, min_eq_left (by linarith)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 t),
      hone 0 (by norm_num) le_rfl,
      intervalIntegral.integral_congr_ae (g := fun _ ↦ (1 / 3 : ℝ)) (.of_forall fun y hy ↦ ?_),
      intervalIntegral.integral_const, smul_eq_mul, min_eq_right (by linarith)]
    · ring
    · rw [uIoc_of_le ht.le] at hy
      simp [cornerSlope, not_le.2 hy.1]

/-- The weak derivative of `intervalCorner` is `cornerSlope`. -/
theorem gradient_intervalCorner :
    W1p.gradient intervalCorner =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] cornerSlope :=
  (W1p.exists_intervalRepresentativeL_eq_and_gradient_ae_eq (by norm_num)
    (left_mem_Icc.2 (by norm_num)) 0 memLp_cornerSlope).choose_spec.2

/-- The continuous representative of `intervalCorner` vanishes at `-1`. -/
theorem intervalRepresentativeL_intervalCorner_neg_one :
    W1p.intervalRepresentativeL (by norm_num) intervalCorner
      ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 := by
  rw [intervalRepresentativeL_intervalCorner]
  norm_num

/-- The continuous representative of `intervalCorner` is positive on `(-1, 1)`. -/
theorem intervalRepresentativeL_intervalCorner_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < W1p.intervalRepresentativeL (by norm_num) intervalCorner
      (projIcc (-1 : ℝ) 1 (by norm_num) t) := by
  rw [intervalRepresentativeL_intervalCorner, projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩]
  exact lt_min (by linarith [ht.1]) (by linarith [ht.1, ht.2])

/-- **The corner `min (x + 1) (1 + x / 3)` is a weak supersolution of `u'' ≤ 0`** on `(-1, 1)`:
with `a = 1` and `b = c = d = 0`, the pairing `∫ u' w'` equals `(2 / 3) w(0) ≥ 0` for every
`w ∈ W^{1,2}_0(-1, 1)` with `w ≥ 0`. -/
theorem isIntervalWeakSupersolution_intervalCorner :
    TauCeti.PDE.IsIntervalWeakSupersolution (fun _ ↦ 1) 0 0 0 intervalCorner := by
  refine TauCeti.PDE.IsIntervalWeakSupersolution.of_integral_nonneg (memLp_top_const 1)
    MemLp.zero' MemLp.zero' integrableOn_zero fun w hw ↦ ?_
  have hab : (-1 : ℝ) < 1 := by norm_num
  set v : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (w : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2)
  have htrace := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab w.property
  rw [W1p.intervalTraceL_apply, Prod.mk_eq_zero] at htrace
  -- The integrand is `cornerSlope y * w' y`, and `∫ w'` is `w(0)` on `(-1, 0)` and `-w(0)` on
  -- `(0, 1)`.
  have hint : ∫ y in Ioo (-1 : ℝ) 1, (((fun _ ↦ (1 : ℝ)) y * W1p.gradient intervalCorner y +
      (0 : ℝ → ℝ) y * W1p.value intervalCorner y) * W1p.gradient v y -
      ((0 : ℝ → ℝ) y * W1p.gradient intervalCorner y + (0 : ℝ → ℝ) y * W1p.value intervalCorner y) *
        W1p.value v y) = ∫ y in (-1 : ℝ)..1, cornerSlope y * W1p.gradient v y := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_intervalCorner] with y hy
    simp [hy]
  have h₁ : ∫ y in (-1 : ℝ)..0, cornerSlope y * W1p.gradient v y =
      ∫ y in (-1 : ℝ)..0, W1p.gradient v y :=
    intervalIntegral.integral_congr_ae (.of_forall fun y hy ↦ by
      rw [uIoc_of_le (by norm_num)] at hy
      simp [cornerSlope, hy.2])
  have h₂ : ∫ y in (0 : ℝ)..1, cornerSlope y * W1p.gradient v y =
      ∫ y in (0 : ℝ)..1, 1 / 3 * W1p.gradient v y :=
    intervalIntegral.integral_congr_ae (.of_forall fun y hy ↦ by
      rw [uIoc_of_le (by norm_num)] at hy
      simp [cornerSlope, not_le.2 hy.1])
  have hm : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hslope : IntervalIntegrable (fun y ↦ cornerSlope y * W1p.gradient v y) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (memLp_cornerSlope.integrable_mul (Lp.memLp (W1p.gradient v)))
  rw [hint, ← intervalIntegral.integral_add_adjacent_intervals (b := 0) ?_ ?_, h₁, h₂,
    intervalIntegral.integral_const_mul,
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hab v ⟨-1, left_mem_Icc.2 hab.le⟩ ⟨0, hm⟩,
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hab v ⟨0, hm⟩ ⟨1, right_mem_Icc.2 hab.le⟩,
    htrace.1, htrace.2]
  · linarith [W1p.intervalRepresentativeL_nonneg hab hw ⟨0, hm⟩]
  · refine hslope.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num)
  · refine hslope.mono_set ?_
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num)

/-- **The flux of a weak supersolution need not be continuous.** The weak supersolution
`intervalCorner` of `u'' ≤ 0` has flux `u'`, which is `1` on `(-1, 0)` and `1 / 3` on `(0, 1)`, so
it agrees almost everywhere with no function continuous on `(-1, 1)`. By
`TauCeti.PDE.IsIntervalWeakSupersolution.exists_locallyBoundedVariationOn_ae_eq` it does agree
almost everywhere with a function of locally bounded variation. -/
theorem not_exists_continuousOn_gradient_intervalCorner_ae_eq :
    ¬∃ g : ℝ → ℝ, ContinuousOn g (Ioo (-1 : ℝ) 1) ∧
      W1p.gradient intervalCorner =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g := by
  rintro ⟨g, hg, hgg⟩
  have hae : cornerSlope =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g :=
    gradient_intervalCorner.symm.trans hgg
  -- On each side of `0`, `g` is a continuous function agreeing almost everywhere with a constant.
  have hside (s t r : ℝ) (hs : -1 ≤ s) (ht : t ≤ 1) (hr : ∀ y ∈ Ioo s t, cornerSlope y = r) :
      EqOn (fun _ ↦ r) g (Ioo s t) := by
    refine Measure.eqOn_Ioo_of_ae_eq (μ := volume) ?_ continuousOn_const
      (hg.mono (Ioo_subset_Ioo hs ht))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) hae,
      ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [← hy, hr y hyI]
  have hneg := hside (-1) 0 1 le_rfl (by norm_num) fun y hy ↦ by simp [cornerSlope, hy.2.le]
  have hpos := hside 0 1 (1 / 3) (by norm_num) le_rfl fun y hy ↦ by
    simp [cornerSlope, not_le.2 hy.1]
  have hcont : ContinuousAt g 0 := hg.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hl : g 0 = 1 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with y hy using hneg hy))
  have hr : g 0 = 1 / 3 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy using hpos hy))
  norm_num [hl] at hr

/-- **The flux of a weak supersolution need not be absolutely continuous**: the flux `u'` of the
weak supersolution `intervalCorner` of `u'' ≤ 0` agrees almost everywhere with no function
absolutely continuous on `[-1, 1]`. -/
theorem not_exists_absolutelyContinuousOnInterval_gradient_intervalCorner_ae_eq :
    ¬∃ g : ℝ → ℝ, AbsolutelyContinuousOnInterval g (-1) 1 ∧
      W1p.gradient intervalCorner =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g := fun ⟨g, hg, hgg⟩ ↦
  not_exists_continuousOn_gradient_intervalCorner_ae_eq
    ⟨g, hg.continuousOn.mono (uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ Ioo_subset_Icc_self), hgg⟩

end TauCeti.Examples.MaximumPrincipleInterval
