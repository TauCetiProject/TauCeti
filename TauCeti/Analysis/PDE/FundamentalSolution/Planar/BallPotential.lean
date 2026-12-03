/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Power
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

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
Mathlib's evaluation of the circle averages of `log ‖· - x‖`,
`circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`, which comes from Jensen's formula.
The disc formulas follow by integrating over the circles in polar coordinates
(`TauCeti.integral_annulus_eq_integral_circleMap`), with the antiderivative `r² log r / 2 - r² / 4`
of `r log r` (`TauCeti.integral_mul_log`) on the circles that enclose `x`.

Across the circle the potential is `C^{1,1}` and no better. Its derivative is
`h ↦ -⟪x - c, h⟫ / 2` on the closed disc and `h ↦ -R² ⟪x - c, h⟫ / (2 ‖x - c‖²)` outside the open
disc (`TauCeti.hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le`,
`TauCeti.hasFDerivAt_setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub`); the two agree on
the circle. Up to the factor `-1/2` this is `x - c` on the closed disc and its inversion in the
circle outside, and that map is `1`-Lipschitz (`TauCeti.dist_inversion_right_le_dist` for a pair of
points on either side), so the derivative is `1/2`-Lipschitz on the whole plane
(`TauCeti.lipschitzWith_fderiv_setIntegral_ball_planarNewtonianKernel_sub`). But it is not
differentiable at any point of the circle
(`TauCeti.not_differentiableAt_fderiv_setIntegral_ball_planarNewtonianKernel_sub`), so the potential
is not `C²` there (`TauCeti.not_contDiffAt_setIntegral_ball_planarNewtonianKernel_sub`): along the
radius through a point `x` of the circle, the derivative of `∂ᵥv`, `v = x - c`, is `-R² / 2` from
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

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Real Set

/-! ### Newton's theorems for a circle -/

section Circle

/-- The circle average of the kernel `y ↦ G(x - y)` is `-(2π)⁻¹` times that of `log ‖· - x‖`. -/
private theorem circleAverage_planarNewtonianKernel_sub (x c : ℂ) (r : ℝ) :
    circleAverage (fun y ↦ planarNewtonianKernel (x - y)) c r =
      -(2 * π)⁻¹ * circleAverage (fun y ↦ log ‖y - x‖) c r := by
  simp_rw [planarNewtonianKernel_def, ← norm_neg (x - _), neg_sub, ← smul_eq_mul]
  exact circleAverage_fun_smul (𝕜 := ℝ) (f := fun y ↦ log ‖y - x‖)

/-- **Newton's theorem for a circle in the plane, outside.** For a point `x` outside the circle of
radius `r` about `c`, `|r| ≤ ‖x - c‖`, the circle average of the Newtonian kernel `y ↦ G(x - y)`
over the circle is its value `G(x - c)` at the centre. -/
theorem circleAverage_planarNewtonianKernel_sub_of_abs_le_norm_sub {x c : ℂ} {r : ℝ}
    (hr : |r| ≤ ‖x - c‖) :
    circleAverage (fun y ↦ planarNewtonianKernel (x - y)) c r =
      planarNewtonianKernel (x - c) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [circleAverage, circleMap_zero_radius]
    field_simp
  have hxc : 0 < ‖x - c‖ := (abs_pos.2 hr0).trans_le hr
  rw [circleAverage_planarNewtonianKernel_sub,
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr0, planarNewtonianKernel_def,
    ← norm_neg (c - x), neg_sub]
  congr 1
  -- The point `x` lies outside the circle, so `log⁺ (‖x - c‖ / r) = log ‖x - c‖ - log r`.
  have h1 : 1 ≤ |r⁻¹ * ‖x - c‖| := by
    rw [abs_mul, abs_inv, abs_norm, le_inv_mul_iff₀ (abs_pos.2 hr0), mul_one]
    exact hr
  rw [posLog_eq_log h1, log_mul (inv_ne_zero hr0) hxc.ne', log_inv]
  ring

/-- **Newton's theorem for a circle in the plane, inside.** For a point `x` inside the circle of
radius `r` about `c`, `‖x - c‖ ≤ |r|`, the circle average of the Newtonian kernel `y ↦ G(x - y)`
over the circle does not depend on `x`: it is the value `G(r)` of the kernel at the radius. -/
theorem circleAverage_planarNewtonianKernel_sub_of_norm_sub_le_abs {x c : ℂ} {r : ℝ}
    (hr : ‖x - c‖ ≤ |r|) :
    circleAverage (fun y ↦ planarNewtonianKernel (x - y)) c r = planarNewtonianKernel r := by
  rw [circleAverage_planarNewtonianKernel_sub,
    circleAverage_log_norm_sub_const_of_mem_closedBall (by rwa [mem_closedBall, dist_eq_norm]),
    planarNewtonianKernel_def, Complex.norm_real, Real.norm_eq_abs, log_abs]

end Circle

/-! ### The Newtonian potential of a disc -/

section Disc

/-- The kernel `y ↦ G(x - y)` with pole `x` is integrable on every closed disc. -/
private theorem integrableOn_closedBall_planarNewtonianKernel_sub (x c : ℂ) (R : ℝ) :
    IntegrableOn (fun y ↦ planarNewtonianKernel (x - y)) (closedBall c R) := by
  have h := locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
    (isCompact_closedBall (x - c) R)
  refine (((volume.measurePreserving_sub_left x).integrableOn_comp_preimage
    (MeasurableEquiv.subLeft x).measurableEmbedding).2 h).mono_set fun y hy ↦ ?_
  rw [mem_preimage, mem_closedBall, dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm]
  exact mem_closedBall'.1 hy

/-- The Newtonian potential of a disc in polar coordinates about its centre: the integral over the
radii `r ∈ [0, R]` of `2π r` times the circle average of the kernel over the circle of radius
`r`. -/
private theorem setIntegral_ball_planarNewtonianKernel_sub_eq_intervalIntegral (x c : ℂ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ y in ball c R, planarNewtonianKernel (x - y) =
      ∫ r in 0..R, 2 * π * r * circleAverage (fun y ↦ planarNewtonianKernel (x - y)) c r := by
  have hset : {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} = closedBall c R := by
    ext z
    simp [dist_eq_norm]
  rw [setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball c R).symm, ← hset,
    integral_annulus_eq_integral_circleMap le_rfl hR
      (hset ▸ integrableOn_closedBall_planarNewtonianKernel_sub x c R)]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [circleAverage_eq_integral_neg_pi_pi, smul_eq_mul]
  field_simp

/-- **The Newtonian potential of a disc, outside the disc.** At a point `x` with `R ≤ ‖x - c‖`,
the Newtonian potential of the disc `B(c, R)` is that of its total mass placed at the centre:
`∫_{B(c, R)} G(x - y) dy = |B(c, R)| G(x - c)`. -/
theorem setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub {x c : ℂ} {R : ℝ}
    (hR : R ≤ ‖x - c‖) :
    ∫ y in ball c R, planarNewtonianKernel (x - y) =
      volume.real (ball c R) * planarNewtonianKernel (x - c) := by
  rcases lt_or_ge R 0 with hR0 | hR0
  · simp [ball_eq_empty.2 hR0.le]
  rw [setIntegral_ball_planarNewtonianKernel_sub_eq_intervalIntegral x c hR0,
    intervalIntegral.integral_congr (g := fun r ↦ 2 * π * planarNewtonianKernel (x - c) * r)
      fun r hr ↦ by
        rw [uIcc_of_le hR0] at hr
        rw [circleAverage_planarNewtonianKernel_sub_of_abs_le_norm_sub
          ((abs_of_nonneg hr.1).trans_le (hr.2.trans hR))]
        ring,
    intervalIntegral.integral_const_mul, integral_id, measureReal_def, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR0, ENNReal.coe_toReal,
    NNReal.coe_real_pi]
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
  set ρ := ‖x - c‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hR0 : 0 ≤ R := hρ0.trans hx
  set F := fun r ↦ 2 * π * r * circleAverage (fun y ↦ planarNewtonianKernel (x - y)) c r
  -- On the circles of radius `r ≤ ρ` the kernel averages to `G(x - c)`, on those of radius
  -- `r ≥ ρ` to `G(r)`.
  have hin : EqOn F (fun r ↦ 2 * π * planarNewtonianKernel (x - c) * r) (uIcc 0 ρ) := fun r hr ↦ by
    rw [uIcc_of_le hρ0] at hr
    simp only [F]
    rw [circleAverage_planarNewtonianKernel_sub_of_abs_le_norm_sub
      ((abs_of_nonneg hr.1).trans_le hr.2)]
    ring
  have hout : EqOn F (fun r ↦ -(r * log r)) (uIcc ρ R) := fun r hr ↦ by
    rw [uIcc_of_le hx] at hr
    simp only [F]
    rw [circleAverage_planarNewtonianKernel_sub_of_norm_sub_le_abs (hr.1.trans (le_abs_self r)),
      planarNewtonianKernel_def, Complex.norm_real, Real.norm_eq_abs, log_abs]
    field_simp
  have hint₁ : IntervalIntegrable F volume 0 ρ :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 ρ |>.congr fun r hr ↦
      (hin (uIoc_subset_uIcc hr)).symm
  have hint₂ : IntervalIntegrable F volume ρ R :=
    continuous_mul_log.neg.intervalIntegrable ρ R |>.congr fun r hr ↦
      (hout (uIoc_subset_uIcc hr)).symm
  rw [setIntegral_ball_planarNewtonianKernel_sub_eq_intervalIntegral x c hR0,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_congr hout]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_neg,
    integral_mul_log, planarNewtonianKernel_def, ← hρ]
  field_simp
  ring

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
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
      dsimp only
      rw [setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le (mem_ball_iff_norm.1 hy).le,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq_def]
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
  have heq : (fun x ↦ ∫ y in ball c R, planarNewtonianKernel (x - y)) =ᶠ[nhds x]
      volume.real (ball c R) • fun y ↦ planarNewtonianKernel (y - c) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub
      continuous_const).norm).mem_nhds hx) fun y hy ↦
      setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub (le_of_lt hy)
  rcases lt_or_ge R 0 with hR0 | hR0
  · simp [ball_eq_empty.2 hR0.le]
  have hxc : x ≠ c := sub_ne_zero.1 (norm_pos_iff.1 (hR0.trans_lt hx))
  exact (harmonicAt_congr_nhds heq).2 (harmonicAt_planarNewtonianKernel_sub hxc).const_smul

end Disc

/-! ### Regularity across the circle -/

section Gradient

/-- The derivative of the quadratic `a - ‖y - c‖² / 4` that the potential of a disc agrees with on
the closed disc. -/
private theorem hasFDerivAt_const_sub_norm_sub_sq_div_four (a : ℝ) (c x : ℂ) :
    HasFDerivAt (fun y : ℂ ↦ a - ‖y - c‖ ^ 2 / 4) ((-2⁻¹ : ℝ) • innerSL ℝ (x - c)) x := by
  convert (HasFDerivAt.const_mul (HasFDerivAt.norm_sq ((hasFDerivAt_id x).sub_const c))
    (4⁻¹ : ℝ)).const_sub a using 1
  · ext y
    simp only [id]
    ring
  · ext v
    simp only [innerSL_apply_apply, smul_eq_mul, neg_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat, FunLike.coe_smul, Pi.smul_apply,
      Pi.mul_apply, Pi.ofNat_apply, Function.comp_apply, id_eq]
    ring

/-- The derivative of the potential `|B(c, R)| G(y - c)` of a point mass at the centre, away from
the centre. -/
private theorem hasFDerivAt_measureReal_ball_mul_planarNewtonianKernel_sub {x c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hx : x ≠ c) :
    HasFDerivAt (fun y ↦ volume.real (ball c R) * planarNewtonianKernel (y - c))
      ((-(R ^ 2 / 2) * (‖x - c‖ ^ 2)⁻¹) • innerSL ℝ (x - c)) x := by
  convert (hasFDerivAt_planarNewtonianKernel_sub hx).const_mul (volume.real (ball c R)) using 1
  rw [smul_smul, measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.coe_toReal, NNReal.coe_real_pi]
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
  set a : ℝ := R ^ 2 / 4 - R ^ 2 * log R / 2
  have hq := hasFDerivAt_const_sub_norm_sub_sq_div_four a c x
  have hin : ∀ y : ℂ, ‖y - c‖ ≤ R →
      ∫ z in ball c R, planarNewtonianKernel (y - z) = a - ‖y - c‖ ^ 2 / 4 := fun y hy ↦ by
    rw [setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le hy]
    ring
  rcases hx.lt_or_eq with hlt | heq
  · -- Inside the disc the potential is the quadratic near `x`.
    exact hq.congr_of_eventuallyEq <| Filter.eventually_of_mem
      ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt)
      fun y hy ↦ hin y (le_of_lt hy)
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
    hq.hasFDerivWithinAt.congr (fun y hy ↦ hin y (mem_closedBall_iff_norm.1 hy)) (hin x hx)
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
      (sub_ne_zero.1 (norm_pos_iff.1 (hR.trans_lt hlt)))).congr_of_eventuallyEq <|
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hlt)
        fun y hy ↦ setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub (le_of_lt hy)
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
        ((if ‖x - c‖ ≤ R then x else EuclideanGeometry.inversion c R x) - c) := by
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
  set F : ℂ → ℂ := fun x ↦ if ‖x - c‖ ≤ R then x else EuclideanGeometry.inversion c R x
  -- The map `F` is `1`-Lipschitz.
  have hF : ∀ x y, dist (F x) (F y) ≤ dist x y := by
    have hmix : ∀ x y, ‖x - c‖ ≤ R → ¬‖y - c‖ ≤ R → dist (F x) (F y) ≤ dist x y :=
      fun x y hx hy ↦ by
        simp only [F, hx, hy, ↓reduceIte]
        exact dist_inversion_right_le_dist (by rwa [dist_eq_norm]) (by
          rw [dist_eq_norm]; exact (not_le.1 hy).le)
    intro x y
    by_cases hx : ‖x - c‖ ≤ R <;> by_cases hy : ‖y - c‖ ≤ R
    · simp only [F, hx, hy, ↓reduceIte, le_rfl]
    · exact hmix x y hx hy
    · rw [dist_comm, dist_comm x]
      exact hmix y x hy hx
    · simp only [F, hx, hy, ↓reduceIte]
      have hx' : R < dist x c := by rw [dist_eq_norm]; exact not_le.1 hx
      have hy' : R < dist y c := by rw [dist_eq_norm]; exact not_le.1 hy
      rw [EuclideanGeometry.dist_inversion_inversion (dist_pos.1 (hR.trans hx'))
        (dist_pos.1 (hR.trans hy'))]
      refine mul_le_of_le_one_left dist_nonneg
        ((div_le_one (mul_pos (hR.trans hx') (hR.trans hy'))).2 ?_)
      rw [sq]
      exact mul_le_mul hx'.le hy'.le hR.le (hR.trans hx').le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [fderiv_setIntegral_ball_planarNewtonianKernel_sub hR,
    fderiv_setIntegral_ball_planarNewtonianKernel_sub hR,
    dist_eq_norm, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right, norm_smul, innerSL_apply_norm,
    ← dist_eq_norm, NNReal.coe_inv, NNReal.coe_ofNat, norm_neg, norm_inv, Real.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (hF x y) (by norm_num)

/-- On the line through the centre and a point `x` of the circle, `x + t (x - c)` lies at distance
`|1 + t| R` from the centre. -/
private theorem norm_add_smul_sub_sub {x c : ℂ} {R : ℝ} (hx : ‖x - c‖ = R) (t : ℝ) :
    ‖x + t • (x - c) - c‖ = |1 + t| * R := by
  rw [show x + t • (x - c) - c = (1 + t) • (x - c) by rw [add_smul, one_smul]; abel, norm_smul,
    Real.norm_eq_abs, hx]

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
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    show x + t • (x - c) - c = (1 + t) • (x - c) by rw [add_smul, one_smul]; abel,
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
    abs_of_nonneg (by linarith),
    show x + t • (x - c) - c = (1 + t) • (x - c) by rw [add_smul, one_smul]; abel,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hx, smul_eq_mul]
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
