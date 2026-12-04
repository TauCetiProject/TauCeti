/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Ball.LogarithmicPotential

/-!
# The Newtonian potential of a disc

Let `G = TauCeti.planarNewtonianKernel`, `G(z) = -(2π)⁻¹ log ‖z‖`, be the Newtonian kernel of the
plane. This file computes the Newtonian potential of a uniform disc,

`v(x) = ∫_{B(c, R)} G(x - y) dy`,

the potential `G ⋆ 1_{B(c, R)}` of the indicator of the disc. It is the planar case of the ball
potential of `TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential`, which covers
dimension one and dimensions at least three. Outside the disc it is the potential of a point mass
`|B(c, R)| = π R²` at the centre, `v(x) = |B(c, R)| G(x - c)`
(`TauCeti.setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub`). Inside it is the quadratic

`v(x) = (R² - ‖x - c‖²) / 4 - R² log R / 2`

(`TauCeti.setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le`): the constant
`-R² log R / 2 = π R² G(R)`, the value of the potential on the circle `‖x - c‖ = R`, plus the
torsion function `(R² - ‖x - c‖²) / 4` of the disc. So `-Δv = 1` in the disc
(`TauCeti.laplacian_setIntegral_ball_planarNewtonianKernel_sub`), and `v` is harmonic outside the
closed disc (`TauCeti.harmonicAt_setIntegral_ball_planarNewtonianKernel_sub`). Unlike in dimension
`n ≥ 3`, the potential does not vanish at infinity: it grows like `π R² G`.

These are **Newton's theorems** for circles in the plane. For a circle of radius `r` about `c`, the
circle average of `y ↦ G(x - y)` is `G(x - c)` when `x` lies outside the circle
(`TauCeti.circleAverage_planarNewtonianKernel_sub_of_abs_le_norm_sub`) and the constant `G(r)` when
`x` lies inside it (`TauCeti.circleAverage_planarNewtonianKernel_sub_of_norm_sub_le_abs`). Both are
the two cases of the circle average `log (max |r| ‖x - c‖)` of `log ‖· - x‖`
(`TauCeti.circleAverage_log_norm_sub_const_eq_log_max`).
The disc formulas are `-(2π)⁻¹ π R²` times the logarithmic potential of the uniform law on the disc,
computed outside and inside the disc by
`TauCeti.Probability.logarithmicPotential_uniformBallMeasure_of_le_norm_sub` and
`TauCeti.Probability.logarithmicPotential_uniformBallMeasure_of_norm_sub_lt`.

Across the circle the potential is `C^{1,1}` and no better. Its derivative is
`h ↦ -⟪x - c, h⟫ / 2` on the closed disc and `h ↦ -R² ⟪x - c, h⟫ / (2 ‖x - c‖²)` outside the open
disc (`TauCeti.hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le`,
`TauCeti.hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub`); the two agree on
the circle. Up to the factor `-1/2` this is `x - c` on the closed disc and its inversion in the
circle outside, and that map is `1`-Lipschitz (`TauCeti.lipschitzWith_one_ite_inversion`), so the
derivative is `1/2`-Lipschitz on the whole plane
(`TauCeti.lipschitzWith_fderiv_setIntegral_ball_planarNewtonianKernel_sub`). But it is not
differentiable at any point of the circle
(`TauCeti.not_differentiableAt_fderiv_setIntegral_ball_planarNewtonianKernel_sub`), so the potential
is not `C²` there (`TauCeti.not_contDiffAt_setIntegral_ball_planarNewtonianKernel_sub`): along the
radius through a point `x` of the circle, the derivative of `∂ᵤv`, `u = x - c`, is `-R² / 2` from
inside and `R² / 2` from outside. So for the bounded datum `f = 1_{B(c, R)}` of Poisson's equation
`-Δv = f` the second derivatives of the solution are bounded, as the gradient is Lipschitz, but
jump across the circle, where the datum does.

## Main declarations

* `TauCeti.circleAverage_planarNewtonianKernel_sub_of_abs_le_norm_sub`,
  `TauCeti.circleAverage_planarNewtonianKernel_sub_of_norm_sub_le_abs`: Newton's theorems for a
  circle, outside and inside.
* `TauCeti.setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub`: outside a disc its
  Newtonian potential is that of a point mass at the centre.
* `TauCeti.setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le`: the Newtonian potential of a
  disc on the closed disc.
* `TauCeti.laplacian_setIntegral_ball_planarNewtonianKernel_sub`: it solves `-Δv = 1` in the disc.
* `TauCeti.harmonicAt_setIntegral_ball_planarNewtonianKernel_sub`: it is harmonic outside the
  closed disc.
* `TauCeti.lipschitzWith_fderiv_setIntegral_ball_planarNewtonianKernel_sub`: its derivative is
  `1/2`-Lipschitz.
* `TauCeti.not_contDiffAt_setIntegral_ball_planarNewtonianKernel_sub`: it is not `C²` at any point
  of the circle.

## References

* I. Newton, *Philosophiæ Naturalis Principia Mathematica*, Book I, Section XII, Propositions 70
  and 71.
* E. H. Lieb, M. Loss, *Analysis*, 2nd ed., Theorem 9.7 (Newton's theorem).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.1.
-/

public section

open InnerProductSpace Laplacian MeasureTheory Metric Real Set

namespace TauCeti

/-! ### Newton's theorems for a circle -/

section Circle

/-- The circle average of the kernel `y ↦ G(x - y)` is `-(2π)⁻¹ log (max |r| ‖x - c‖)`. -/
private theorem circleAverage_planarNewtonianKernel_sub (x c : ℂ) (r : ℝ) :
    circleAverage (fun y ↦ planarNewtonianKernel (x - y)) c r =
      -(2 * π)⁻¹ * log (max |r| ‖x - c‖) := by
  simp_rw [planarNewtonianKernel_def, ← norm_neg (x - _), neg_sub, ← smul_eq_mul]
  rw [circleAverage_fun_smul (𝕜 := ℝ) (f := fun y ↦ log ‖y - x‖),
    circleAverage_log_norm_sub_const_eq_log_max, norm_sub_rev c x, smul_eq_mul]

/-- **Newton's theorem for a circle in the plane, outside.** For a point `x` outside the circle of
radius `r` about `c`, `|r| ≤ ‖x - c‖`, the circle average of the Newtonian kernel `y ↦ G(x - y)`
over the circle is its value `G(x - c)` at the centre. -/
theorem circleAverage_planarNewtonianKernel_sub_of_abs_le_norm_sub {x c : ℂ} {r : ℝ}
    (hr : |r| ≤ ‖x - c‖) :
    circleAverage (fun y ↦ planarNewtonianKernel (x - y)) c r =
      planarNewtonianKernel (x - c) := by
  rw [circleAverage_planarNewtonianKernel_sub, max_eq_right hr, planarNewtonianKernel_def]

/-- **Newton's theorem for a circle in the plane, inside.** For a point `x` inside the circle of
radius `r` about `c`, `‖x - c‖ ≤ |r|`, the circle average of the Newtonian kernel `y ↦ G(x - y)`
over the circle does not depend on `x`: it is the value `G(r)` of the kernel at the radius. -/
theorem circleAverage_planarNewtonianKernel_sub_of_norm_sub_le_abs {x c : ℂ} {r : ℝ}
    (hr : ‖x - c‖ ≤ |r|) :
    circleAverage (fun y ↦ planarNewtonianKernel (x - y)) c r = planarNewtonianKernel r := by
  rw [circleAverage_planarNewtonianKernel_sub, max_eq_left hr, planarNewtonianKernel_def,
    Complex.norm_real, Real.norm_eq_abs]

end Circle

/-! ### The Newtonian potential of a disc -/

section Disc

/-- The Newtonian potential of a disc of radius `R > 0` is `-(2π)⁻¹ |B(c, R)|` times the
logarithmic potential of the uniform law on the disc. -/
private theorem setIntegral_ball_planarNewtonianKernel_sub_eq_logarithmicPotential (x c : ℂ)
    {R : ℝ} (hR : 0 < R) :
    ∫ y in ball c R, planarNewtonianKernel (x - y) =
      -(2 * π)⁻¹ * (π * R ^ 2) * (Probability.uniformBallMeasure c R).logarithmicPotential x := by
  have hcond := volume.toNNReal_smul_integral_cond_eq_setIntegral (ball c R)
    (fun y ↦ log ‖x - y‖) measure_ball_lt_top.ne
  rw [NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def,
    Complex.volume_real_ball c hR.le, smul_eq_mul] at hcond
  simp_rw [planarNewtonianKernel_def]
  rw [integral_const_mul, ← hcond, Measure.logarithmicPotential_def,
    Probability.uniformBallMeasure_of_ne_zero hR.ne']
  ring

/-- **The Newtonian potential of a disc, outside the disc.** At a point `x` with `R ≤ ‖x - c‖`,
the Newtonian potential of the disc `B(c, R)` is that of its total mass placed at the centre:
`∫_{B(c, R)} G(x - y) dy = |B(c, R)| G(x - c)`. -/
theorem setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub {x c : ℂ} {R : ℝ}
    (hR : R ≤ ‖x - c‖) :
    ∫ y in ball c R, planarNewtonianKernel (x - y) =
      volume.real (ball c R) * planarNewtonianKernel (x - c) := by
  rcases le_or_gt R 0 with hR0 | hR0
  · simp [ball_eq_empty.2 hR0]
  rw [setIntegral_ball_planarNewtonianKernel_sub_eq_logarithmicPotential x c hR0,
    Probability.logarithmicPotential_uniformBallMeasure_of_le_norm_sub c hR0.le hR,
    Complex.volume_real_ball c hR0.le, planarNewtonianKernel_def]
  ring

/-- **The Newtonian potential of a disc, inside the disc.** For a point `x` of the closed disc
`‖x - c‖ ≤ R`, the Newtonian potential of the disc `B(c, R)` is

`∫_{B(c, R)} G(x - y) dy = (R² - ‖x - c‖²) / 4 - R² log R / 2`.

The second term `-R² log R / 2 = π R² G(R)` is the constant value of the potential on the circle
`‖x - c‖ = R`, the first is the torsion function of the disc, which solves `-Δu = 1` with zero
boundary values. For the unit disc the potential is `(1 - ‖x‖²) / 4`. -/
theorem setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le {x c : ℂ} {R : ℝ}
    (hx : ‖x - c‖ ≤ R) :
    ∫ y in ball c R, planarNewtonianKernel (x - y) =
      (R ^ 2 - ‖x - c‖ ^ 2) / 4 - R ^ 2 * log R / 2 := by
  rcases hx.lt_or_eq with hlt | heq
  · have hR : 0 < R := (norm_nonneg _).trans_lt hlt
    rw [setIntegral_ball_planarNewtonianKernel_sub_eq_logarithmicPotential x c hR,
      Probability.logarithmicPotential_uniformBallMeasure_of_norm_sub_lt c hlt]
    field_simp
    ring
  -- On the circle, use the formula outside the disc.
  rw [setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub heq.ge,
    Complex.volume_real_ball c (heq ▸ norm_nonneg _), planarNewtonianKernel_def, heq]
  field_simp
  ring

/-- Inside the disc, the Newtonian potential of the disc agrees near `x` with the quadratic
`(R² - ‖y - c‖²) / 4 - R² log R / 2`. -/
private theorem setIntegral_ball_planarNewtonianKernel_sub_eventuallyEq_of_norm_sub_lt {x c : ℂ}
    {R : ℝ} (hx : ‖x - c‖ < R) :
    (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) =ᶠ[nhds x]
      fun y ↦ (R ^ 2 - ‖y - c‖ ^ 2) / 4 - R ^ 2 * log R / 2 :=
  Filter.eventually_of_mem
    ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hx)
    fun _ hy ↦ setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le (le_of_lt hy)

/-- Outside the closed disc, the Newtonian potential of the disc agrees near `x` with the potential
`|B(c, R)| G(y - c)` of a point mass at the centre. -/
private theorem setIntegral_ball_planarNewtonianKernel_sub_eventuallyEq_of_lt_norm_sub {x c : ℂ}
    {R : ℝ} (hx : R < ‖x - c‖) :
    (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) =ᶠ[nhds x]
      fun y ↦ volume.real (ball c R) * planarNewtonianKernel (y - c) :=
  Filter.eventually_of_mem
    ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hx)
    fun _ hy ↦ setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub (le_of_lt hy)

/-- **The Newtonian potential of a disc solves Poisson's equation in the disc.** The Newtonian
potential `v(x) = ∫_{B(c, R)} G(x - y) dy` of the disc `B(c, R)` satisfies `-Δv = 1` at every point
of the disc. -/
theorem laplacian_setIntegral_ball_planarNewtonianKernel_sub {x c : ℂ} {R : ℝ}
    (hx : x ∈ ball c R) :
    Δ (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) x = -1 := by
  -- In the disc the potential is `a - q / 4` with `q y = ‖y - c‖²`, whose Laplacian is
  -- `2 dim ℂ = 4` by translation invariance.
  set q : ℂ → ℝ := fun y ↦ ‖y - c‖ ^ 2 with hq_def
  have hq : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hΔq : Δ q x = 4 := by
    have h := congrFun (laplacian_comp_add_right (fun y : ℂ ↦ ‖y‖ ^ 2) (-c)) x
    simp only [← sub_eq_add_neg] at h
    rw [hq_def, h, laplacian_norm_sq, Complex.finrank_real_complex]
    norm_num
  have heq : (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) =ᶠ[nhds x]
      (fun _ ↦ R ^ 2 / 4 - R ^ 2 * log R / 2) + (-4⁻¹ : ℝ) • q :=
    (setIntegral_ball_planarNewtonianKernel_sub_eventuallyEq_of_norm_sub_lt
      (mem_ball_iff_norm.1 hx)).trans <| .of_eq <| funext fun y ↦ by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq_def]
        ring
  have hq' : ContDiffAt ℝ 2 ((-4⁻¹ : ℝ) • q) x := (hq.const_smul (-4⁻¹ : ℝ)).contDiffAt
  rw [(laplacian_congr_nhds heq).eq_of_nhds, contDiffAt_const.laplacian_add hq',
    laplacian_smul _ hq.contDiffAt, laplacian_const, hΔq]
  norm_num

/-- **The Newtonian potential of a disc is harmonic outside the closed disc**, where it is the
potential `|B(c, R)| G(x - c)` of a point mass at the centre. -/
theorem harmonicAt_setIntegral_ball_planarNewtonianKernel_sub {x c : ℂ} {R : ℝ}
    (hx : R < ‖x - c‖) :
    HarmonicAt (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) x := by
  have heq := setIntegral_ball_planarNewtonianKernel_sub_eventuallyEq_of_lt_norm_sub hx
  rcases lt_or_ge R 0 with hR0 | hR0
  · simp [ball_eq_empty.2 hR0.le]
  have hxc : x ≠ c := sub_ne_zero.1 (norm_pos_iff.1 (hR0.trans_lt hx))
  exact (harmonicAt_congr_nhds heq).2 (harmonicAt_planarNewtonianKernel_sub hxc).const_smul

end Disc

/-! ### Regularity across the circle -/

section Gradient

/-- The derivative of the potential `|B(c, R)| G(y - c)` of a point mass at the centre, away from
the centre. -/
private theorem hasFDerivAt_measureReal_ball_mul_planarNewtonianKernel_sub {x c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hx : x ≠ c) :
    HasFDerivAt (fun y ↦ volume.real (ball c R) * planarNewtonianKernel (y - c))
      ((-(R ^ 2 / 2) * (‖x - c‖ ^ 2)⁻¹) • innerSL ℝ (x - c)) x := by
  convert (hasFDerivAt_planarNewtonianKernel_sub hx).const_mul (volume.real (ball c R)) using 1
  rw [smul_smul, Complex.volume_real_ball c hR]
  congr 1
  field_simp

/-- **The gradient of the Newtonian potential of a disc, on the closed disc.** At a point `x` with
`‖x - c‖ ≤ R`, including the points of the circle, the Newtonian potential
`v(x) = ∫_{B(c, R)} G(x - y) dy` of the disc has derivative `h ↦ -⟪x - c, h⟫ / 2`, the derivative
of the quadratic `(R² - ‖x - c‖²) / 4 - R² log R / 2`. -/
theorem hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le {x c : ℂ} {R : ℝ}
    (hx : ‖x - c‖ ≤ R) :
    HasFDerivAt (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y))
      ((-2⁻¹ : ℝ) • innerSL ℝ (x - c)) x := by
  have hq : HasFDerivAt (fun y : ℂ ↦ (R ^ 2 - ‖y - c‖ ^ 2) / 4 - R ^ 2 * log R / 2)
      ((-2⁻¹ : ℝ) • innerSL ℝ (x - c)) x := by
    convert (hasFDerivAt_one_sub_norm_sq_sub_div c x 2).const_add
      (R ^ 2 / 4 - R ^ 2 * log R / 2 - 1) using 1
    · ext y
      ring
    · norm_num
  rcases hx.lt_or_eq with hlt | heq
  · -- Inside the disc the potential is the quadratic near `x`.
    exact hq.congr_of_eventuallyEq
      (setIntegral_ball_planarNewtonianKernel_sub_eventuallyEq_of_norm_sub_lt hlt)
  -- On the circle, glue the derivatives from the closed disc and from the outside.
  rcases (norm_nonneg (x - c)).eq_or_lt with hx0 | hx0
  · -- A degenerate disc: the potential vanishes identically.
    have hR0 : R = 0 := heq ▸ hx0.symm
    have hxc : x - c = 0 := norm_eq_zero.1 hx0.symm
    simp only [hR0, ball_zero, Measure.restrict_empty, integral_zero_measure, hxc, map_zero,
      smul_zero]
    exact hasFDerivAt_const 0 x
  have hR : 0 < R := heq ▸ hx0
  have h₁ : HasFDerivWithinAt (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y))
      ((-2⁻¹ : ℝ) • innerSL ℝ (x - c)) (closedBall c R) x :=
    hq.hasFDerivWithinAt.congr
      (fun _ hy ↦ setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le
        (mem_closedBall_iff_norm.1 hy))
      (setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le hx)
  have h₂ : HasFDerivWithinAt (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y))
      ((-2⁻¹ : ℝ) • innerSL ℝ (x - c)) (ball c R)ᶜ x := by
    have ho := hasFDerivAt_measureReal_ball_mul_planarNewtonianKernel_sub hR.le
      (sub_ne_zero.1 (norm_pos_iff.1 hx0))
    rw [heq, show -(R ^ 2 / 2) * (R ^ 2)⁻¹ = (-2⁻¹ : ℝ) by field_simp] at ho
    refine ho.hasFDerivWithinAt.congr (fun y hy ↦ ?_)
      (setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub heq.ge)
    rw [mem_compl_iff, mem_ball_iff_norm, not_lt] at hy
    exact setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub hy
  rw [← hasFDerivWithinAt_univ, ← union_compl_self (closedBall c R)]
  exact h₁.union (h₂.mono (compl_subset_compl.2 ball_subset_closedBall))

/-- **The gradient of the Newtonian potential of a disc, outside the open disc.** For `R ≥ 0` and
`R ≤ ‖x - c‖`, the Newtonian potential `v(x) = ∫_{B(c, R)} G(x - y) dy` of the disc has derivative
`h ↦ -R² ⟪x - c, h⟫ / (2 ‖x - c‖²)`, the derivative of the potential `|B(c, R)| G(x - c)` of a point
mass at the centre. -/
theorem hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub {x c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hx : R ≤ ‖x - c‖) :
    HasFDerivAt (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y))
      ((-(R ^ 2 / 2) * (‖x - c‖ ^ 2)⁻¹) • innerSL ℝ (x - c)) x := by
  rcases hx.lt_or_eq with hlt | heq
  · exact (hasFDerivAt_measureReal_ball_mul_planarNewtonianKernel_sub hR
      (sub_ne_zero.1 (norm_pos_iff.1 (hR.trans_lt hlt)))).congr_of_eventuallyEq
      (setIntegral_ball_planarNewtonianKernel_sub_eventuallyEq_of_lt_norm_sub hlt)
  rcases hR.eq_or_lt with hR0 | hR0
  · -- A degenerate disc: `x = c`, and both derivatives vanish.
    have hxc : x - c = 0 := norm_eq_zero.1 (hR0.trans heq).symm
    simpa [hxc] using hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le heq.ge
  convert hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le heq.ge using 2
  rw [← heq]
  field_simp

/-- The derivative of the Newtonian potential of a disc of positive radius `R`, as a single
formula: `h ↦ -⟪F x - c, h⟫ / 2`, where `F` is the identity on the closed disc and the inversion
in the circle outside it. -/
private theorem fderiv_setIntegral_ball_planarNewtonianKernel_sub {c : ℂ} {R : ℝ} (hR : 0 < R)
    (x : ℂ) :
    fderiv ℝ (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) x =
      (-2⁻¹ : ℝ) • innerSL ℝ
        ((if dist x c ≤ R then x else EuclideanGeometry.inversion c R x) - c) := by
  rw [dist_eq_norm]
  split_ifs with hx
  · exact (hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le hx).fderiv
  rw [(hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub hR.le
    (le_of_not_ge hx)).fderiv, ← vsub_eq_sub (EuclideanGeometry.inversion c R x),
    EuclideanGeometry.inversion_vsub_center, vsub_eq_sub, map_smul, smul_smul, dist_eq_norm]
  congr 1
  field_simp

/-- **The Newtonian potential of a disc has a Lipschitz gradient.** The derivative of
`v(x) = ∫_{B(c, R)} G(x - y) dy` is `1/2`-Lipschitz on the whole plane, across the circle
`‖x - c‖ = R`: the potential is of class `C^{1,1}`. -/
theorem lipschitzWith_fderiv_setIntegral_ball_planarNewtonianKernel_sub (c : ℂ) (R : ℝ) :
    LipschitzWith 2⁻¹ (fderiv ℝ fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) := by
  rcases le_or_gt R 0 with hR | hR
  · have h0 : (fun x : ℂ ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) = fun _ ↦ 0 := by
      simp [ball_eq_empty.2 hR]
    rw [h0, fderiv_fun_const]
    exact LipschitzWith.const' 0
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [fderiv_setIntegral_ball_planarNewtonianKernel_sub hR,
    fderiv_setIntegral_ball_planarNewtonianKernel_sub hR,
    dist_eq_norm, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right, norm_smul, innerSL_apply_norm,
    ← dist_eq_norm, NNReal.coe_inv, NNReal.coe_ofNat, norm_neg, norm_inv, Real.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa using (lipschitzWith_one_ite_inversion c hR.le).dist_le_mul x y

/-- The point `x + t (x - c)` of the line through `c` and `x` is `(1 + t) (x - c)` from `c`. -/
private theorem add_smul_sub_sub (x c : ℂ) (t : ℝ) : x + t • (x - c) - c = (1 + t) • (x - c) := by
  rw [add_smul, one_smul]
  abel

/-- On the line through the centre and a point `x` of the circle, `x + t (x - c)` lies at distance
`|1 + t| R` from the centre. -/
private theorem norm_add_smul_sub_sub {x c : ℂ} {R : ℝ} (hx : ‖x - c‖ = R) (t : ℝ) :
    ‖x + t • (x - c) - c‖ = |1 + t| * R := by
  rw [add_smul_sub_sub, norm_smul, Real.norm_eq_abs, hx]

/-- Inside the circle, the derivative of the potential of a disc in the direction `x - c` of a point
`x` of the circle, along the radius through `x`. -/
private theorem fderiv_setIntegral_ball_planarNewtonianKernel_sub_add_smul_apply_of_nonpos
    {x c : ℂ} {R : ℝ} (hx : ‖x - c‖ = R) {t : ℝ} (ht₁ : -1 ≤ t) (ht : t ≤ 0) :
    fderiv ℝ (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) (x + t • (x - c)) (x - c) =
      -((1 + t) * R ^ 2) / 2 := by
  have hle : ‖x + t • (x - c) - c‖ ≤ R := by
    rw [norm_add_smul_sub_sub hx, abs_of_nonneg (by linarith)]
    nlinarith [hx ▸ norm_nonneg (x - c)]
  rw [(hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le hle).fderiv,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, add_smul_sub_sub,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hx, smul_eq_mul]
  ring

/-- Outside the circle, the derivative of the potential of a disc in the direction `x - c` of a
point `x` of the circle, along the radius through `x`. -/
private theorem fderiv_setIntegral_ball_planarNewtonianKernel_sub_add_smul_apply_of_nonneg
    {x c : ℂ} {R : ℝ} (hR : 0 < R) (hx : ‖x - c‖ = R) {t : ℝ} (ht : 0 ≤ t) :
    fderiv ℝ (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) (x + t • (x - c)) (x - c) =
      -(R ^ 2 / (2 * (1 + t))) := by
  have hge : R ≤ ‖x + t • (x - c) - c‖ := by
    rw [norm_add_smul_sub_sub hx, abs_of_nonneg (by linarith)]
    nlinarith
  rw [(hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub hR.le hge).fderiv,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, norm_add_smul_sub_sub hx,
    abs_of_nonneg (by linarith), add_smul_sub_sub, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hx, smul_eq_mul]
  field_simp

/-- **The Newtonian potential of a disc is not twice differentiable on the circle.** For `R > 0`
and a point `x` of the circle `‖x - c‖ = R`, the derivative of `v(x) = ∫_{B(c, R)} G(x - y) dy` is
not differentiable at `x`: along the radius through `x`, the derivative of `∂ᵤv`, `u = x - c`, is
`-R² / 2` from inside and `R² / 2` from outside. -/
theorem not_differentiableAt_fderiv_setIntegral_ball_planarNewtonianKernel_sub {x c : ℂ} {R : ℝ}
    (hR : 0 < R) (hx : ‖x - c‖ = R) :
    ¬DifferentiableAt ℝ (fderiv ℝ fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) x := by
  intro hd
  -- The radial derivative `φ t = ∂ᵤv (x + t u)` along the line through the centre and `x`.
  set φ : ℝ → ℝ := fun t ↦
    fderiv ℝ (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) (x + t • (x - c)) (x - c)
  have hφ : DifferentiableAt ℝ φ 0 := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ x + t • (x - c)) 0 := by fun_prop
    have h2 : DifferentiableAt ℝ (fderiv ℝ fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y))
        (x + (0 : ℝ) • (x - c)) := by
      rwa [zero_smul, add_zero]
    exact (h2.comp (0 : ℝ) h1).clm_apply (differentiableAt_const (x - c))
  -- From inside, `φ t = -(1 + t) R² / 2`, with derivative `-R² / 2` at `0`.
  have hd₁ : HasDerivWithinAt φ (-(R ^ 2) / 2) (Icc (-1) 0) 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ -((1 + t) * R ^ 2) / 2) (-(R ^ 2) / 2) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).const_mul (-(R ^ 2) / 2)).add_const (-(R ^ 2) / 2) using 1
      · ext t
        simp only [id]
        ring
      · ring
    exact h.hasDerivWithinAt.congr
      (fun t ht ↦ fderiv_setIntegral_ball_planarNewtonianKernel_sub_add_smul_apply_of_nonpos hx
        ht.1 ht.2)
      (fderiv_setIntegral_ball_planarNewtonianKernel_sub_add_smul_apply_of_nonpos hx (by norm_num)
        le_rfl)
  -- From outside, `φ t = -R² / (2 (1 + t))`, with derivative `R² / 2` at `0`.
  have hd₂ : HasDerivWithinAt φ (R ^ 2 / 2) (Ici 0) 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ -(R ^ 2 / (2 * (1 + t)))) (R ^ 2 / 2) 0 := by
      convert ((((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 2).inv (by norm_num)
        |>.const_mul (R ^ 2) |>.neg) using 1
      · ext t
        simp only [id, Pi.neg_apply, Pi.inv_apply]
        ring
      · norm_num
        ring
    exact h.hasDerivWithinAt.congr
      (fun t ht ↦ fderiv_setIntegral_ball_planarNewtonianKernel_sub_add_smul_apply_of_nonneg hR hx
        ht)
      (fderiv_setIntegral_ball_planarNewtonianKernel_sub_add_smul_apply_of_nonneg hR hx le_rfl)
  have e₁ := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩).eq_deriv _
    hφ.hasDerivAt.hasDerivWithinAt hd₁
  have e₂ := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hφ.hasDerivAt.hasDerivWithinAt hd₂
  nlinarith [sq_pos_of_pos hR]

/-- **The Newtonian potential of a disc is not `C²`.** For `R > 0`, the Newtonian potential
`v(x) = ∫_{B(c, R)} G(x - y) dy` of the disc is not `C²` at any point of the circle `‖x - c‖ = R`,
although its gradient is Lipschitz
(`TauCeti.lipschitzWith_fderiv_setIntegral_ball_planarNewtonianKernel_sub`). -/
theorem not_contDiffAt_setIntegral_ball_planarNewtonianKernel_sub {x c : ℂ} {R : ℝ}
    (hR : 0 < R) (hx : ‖x - c‖ = R) :
    ¬ContDiffAt ℝ 2 (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) x := fun h ↦
  not_differentiableAt_fderiv_setIntegral_ball_planarNewtonianKernel_sub hR hx
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

end Gradient

end TauCeti
