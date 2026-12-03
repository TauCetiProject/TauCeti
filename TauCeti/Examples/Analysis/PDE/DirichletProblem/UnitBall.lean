/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.TorsionFunction.Ball
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Poisson problem on the unit ball of `ℝ³` and its a priori bound

Let `B` be the unit ball of `ℝ³`. By Lax–Milgram, the weak Dirichlet problem `-Δu = f` in `B`,
`u ∈ H¹₀(B)`, has exactly one solution for every `f ∈ L²(B)`
(`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`), and every weak
solution obeys the a priori bound `‖u‖_{H¹} ≤ ‖f‖_{L²} / C`
(`TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet`), where `C` is a coercivity constant of the
energy form `∫ ∇u · ∇v` on `H¹₀(B)`. This file works out the instance `f = 1` explicitly.

* **The solution.** The weak solution is the torsion function `u(x) = (1 - ‖x‖²) / 6`
  (`value_ae_eq`), with gradient `∇u(x) = -x / 3` (`gradient_ae_eq`): it is the classical solution
  of `-Δu = 1` vanishing on the unit sphere.
* **Its norms.** In polar coordinates (`TauCeti.setIntegral_ball_fun_norm_addHaar`),
  `‖u‖²_{L²} = 8π / 945` (`norm_value_sq_eq`) and `‖∇u‖²_{L²} = 4π / 45` (`norm_gradient_sq_eq`),
  so `‖u‖²_{H¹} = 92π / 945` (`norm_sq_eq`), while `‖f‖²_{L²} = |B| = 4π / 3`
  (`norm_sq_eq_of_ae_eq_one`). Hence `‖u‖²_{H¹} = (23 / 315) ‖f‖²_{L²}`
  (`norm_sq_eq_mul_norm_sq`).
* **A coercivity constant.** The diameter Poincaré inequality on the ball of radius `1` gives
  the explicit, non-sharp coercivity constant `C = 1 / 10` on `H¹₀(Ω)` for every open `Ω ⊆ B`
  (`mul_norm_sq_le_energyFormH1_self`), and so the a priori bound `‖u‖_{H¹} ≤ 10 ‖f‖_{L²}` for
  every weak solution of `-Δu = f` in `H¹₀(Ω)` (`norm_le_mul_norm`). For `Ω = B` and `f = 1` the
  exact value `‖u‖_{H¹} = √(23 / 315) ‖f‖_{L²}` lies well within this bound.

The weak solution is identified with `(1 - ‖x‖²) / 6` here through its classical regularity
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_of_contDiffOn`); the identification through
Green's function of the ball is
`TauCeti.Examples.UnitBallThree.ae_setIntegral_ballGreenKernel_three_eq`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.2.2 (the Lax–Milgram solution of
  the Dirichlet problem and its energy estimate).
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE
open scoped Gradient Laplacian Real

namespace TauCeti.Examples.DirichletProblemUnitBall

/-- Polar coordinates on the unit ball of `ℝ³`: `∫_B g(‖x‖) dx = 4π ∫₀¹ r² g(r) dr`. -/
private theorem setIntegral_ball_fun_norm (g : ℝ → ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, g ‖x‖ = 4 * π * ∫ r in (0)..1, r ^ 2 * g r := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) = π * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [setIntegral_ball_fun_norm_addHaar, hvol, finrank_euclideanSpace_fin,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

variable {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
  {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
  {u : W1p0 volume Omega 2}

/-- The torsion function of the unit ball of `ℝ³` is `(1 - ‖x‖²) / 6`. -/
private theorem ballTorsionFunction_fin_three :
    ballTorsionFunction (Fin 3) = fun x ↦ (1 - ‖x‖ ^ 2) / 6 := by
  funext x
  rw [ballTorsionFunction_apply, Fintype.card_fin]
  norm_num

/-- **The weak solution of `-Δu = 1` on the unit ball of `ℝ³` is `(1 - ‖x‖²) / 6`.** -/
theorem value_ae_eq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ 1)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun x ↦ (1 - ‖x‖ ^ 2) / 6 := by
  have hw : ContDiff ℝ 2 (ballTorsionFunction (Fin 3)) := contDiff_ballTorsionFunction
  rw [← ballTorsionFunction_fin_three]
  refine hu.value_ae_eq_of_contDiffOn hΩ.le hw.contDiffOn hw.continuous.continuousOn
    (fun x hx ↦ ?_) ?_
  · rw [hΩ, frontier_ball 0 one_ne_zero] at hx
    exact ballTorsionFunction_eq_zero_of_mem_sphere hx
  · filter_upwards [hf] with x hx
    rw [hx, Pi.neg_apply, laplacian_ballTorsionFunction, neg_neg]

/-- **The gradient of the weak solution of `-Δu = 1` on the unit ball of `ℝ³` is `-x / 3`.** -/
theorem gradient_ae_eq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ 1)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    W1p.gradient (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun x ↦ -(1 / 3 : ℝ) • x := by
  have hw : ContDiff ℝ 2 (ballTorsionFunction (Fin 3)) := contDiff_ballTorsionFunction
  have hv := value_ae_eq hΩ hf hu
  rw [← ballTorsionFunction_fin_three] at hv
  filter_upwards [W1p.gradient_ae_eq_of_contDiffOn _ (hw.of_le (by norm_num)).contDiffOn hv]
    with x hx
  rw [hx, gradient_ballTorsionFunction, Fintype.card_fin]
  norm_num

/-- **The `L²` norm of the solution.** The weak solution `u = (1 - ‖x‖²) / 6` of `-Δu = 1` on the
unit ball of `ℝ³` has `‖u‖²_{L²} = 8π / 945`. -/
theorem norm_value_sq_eq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ 1)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 = 8 * π / 945 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    integral_congr_ae ((value_ae_eq hΩ hf hu).mono fun x hx ↦ by rw [hx]), hΩ,
    setIntegral_ball_fun_norm fun r ↦ ‖(1 - r ^ 2) / 6‖ ^ 2]
  have h : (fun r : ℝ ↦ r ^ 2 * |(1 - r ^ 2) / 6| ^ 2) =
      fun r ↦ (r ^ 2 - 2 * r ^ 4 + r ^ 6) / 36 := by
    funext r
    rw [sq_abs]
    ring
  simp only [Real.norm_eq_abs]
  rw [h, intervalIntegral.integral_div, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · simp only [integral_pow]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **The `L²` norm of the gradient of the solution.** The weak solution of `-Δu = 1` on the unit
ball of `ℝ³` has `‖∇u‖²_{L²} = 4π / 45`. -/
theorem norm_gradient_sq_eq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ 1)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2 = 4 * π / 45 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    integral_congr_ae ((gradient_ae_eq hΩ hf hu).mono fun x hx ↦ by
      rw [hx, norm_smul, mul_pow, norm_neg, Real.norm_eq_abs, sq_abs]), hΩ,
    setIntegral_ball_fun_norm fun r ↦ (1 / 3 : ℝ) ^ 2 * r ^ 2]
  have h : (fun r : ℝ ↦ r ^ 2 * ((1 / 3 : ℝ) ^ 2 * r ^ 2)) = fun r ↦ r ^ 4 / 9 := by
    funext r
    ring
  rw [h, intervalIntegral.integral_div, integral_pow]
  ring

/-- **The `H¹` norm of the solution.** The weak solution of `-Δu = 1` on the unit ball of `ℝ³` has
`‖u‖²_{H¹} = ‖u‖²_{L²} + ‖∇u‖²_{L²} = 92π / 945`. -/
theorem norm_sq_eq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ 1)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    ‖u‖ ^ 2 = 92 * π / 945 := by
  rw [← Submodule.norm_coe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    norm_value_sq_eq hΩ hf hu, norm_gradient_sq_eq hΩ hf hu]
  ring

/-- **The `L²` norm of the datum.** The constant datum `f = 1` on the unit ball of `ℝ³` has
`‖f‖²_{L²} = |B| = 4π / 3`. -/
theorem norm_sq_eq_of_ae_eq_one (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ 1) :
    ‖f‖ ^ 2 = 4 * π / 3 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    integral_congr_ae (hf.mono fun x hx ↦ by rw [hx, norm_one, one_pow]), hΩ,
    setIntegral_ball_fun_norm fun _ ↦ 1]
  simp only [mul_one, integral_pow]
  ring

/-- **The exact ratio of the norms.** The weak solution of `-Δu = 1` on the unit ball of `ℝ³`
satisfies `‖u‖²_{H¹} = (23 / 315) ‖f‖²_{L²}`. -/
theorem norm_sq_eq_mul_norm_sq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ 1)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    ‖u‖ ^ 2 = 23 / 315 * ‖f‖ ^ 2 := by
  rw [norm_sq_eq hΩ hf hu, norm_sq_eq_of_ae_eq_one hΩ hf]
  ring

/-- **A coercivity constant of the unit ball.** On every open subset `Ω` of the unit ball of
`ℝ³`, the energy form of `-Δ` satisfies `(1 / 10) ‖w‖²_{H¹} ≤ ∫_Ω ‖∇w‖²` for every `w ∈ H¹₀(Ω)`:
the diameter Poincaré inequality on the ball of radius `1` gives the explicit, non-sharp
coercivity constant `1 / 10`. -/
theorem mul_norm_sq_le_energyFormH1_self
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ball 0 1) (w : W1p0 volume Omega 2) :
    1 / 10 * ‖w‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Omega 2) (w : W1p volume Omega 2) := by
  have h := UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (b := 0) (c := 0) (beta := 0) (fun _ _ ↦ by simp) (gamma := 0)
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hΩ w.property
  rw [← Submodule.norm_coe]
  convert h using 2
  norm_num

/-- **The a priori bound on the unit ball.** On every open subset `Ω` of the unit ball of `ℝ³`,
every weak solution `u ∈ H¹₀(Ω)` of `-Δu = f` satisfies `‖u‖_{H¹} ≤ ‖f‖_{L²} / C = 10 ‖f‖_{L²}`,
with the explicit, non-sharp coercivity constant `C = 1 / 10` of
`mul_norm_sq_le_energyFormH1_self`. For `Ω` the
unit ball and `f = 1` the exact value is `‖u‖_{H¹} = √(23 / 315) ‖f‖_{L²}`
(`norm_sq_eq_mul_norm_sq`). -/
theorem norm_le_mul_norm (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ball 0 1)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    ‖u‖ ≤ 10 * ‖f‖ := by
  have h := norm_le_of_isWeakSolutionDirichlet (by norm_num) (mul_norm_sq_le_energyFormH1_self hΩ)
    hu
  rwa [div_eq_mul_inv, one_div, inv_inv, mul_comm] at h

end TauCeti.Examples.DirichletProblemUnitBall
