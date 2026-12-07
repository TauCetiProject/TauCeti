/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.TorsionFunction.WeakSolution
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Poisson problem `-Δu = 1` on the unit ball of `ℝ³`

Let `B` be the unit ball of `ℝ³`, of volume `4π / 3`. This file works out the weak Dirichlet
problem `-Δu = 1` in `B`, `u = 0` on `∂B`, together with its a priori bound.

* **The solution.** An element `u ∈ H¹₀(B)` is the weak solution exactly when it equals
  `(1 - ‖x‖²) / 6` almost everywhere (`isWeakSolutionDirichlet_iff_value_ae_eq`). This is the
  torsion function of the ball, and the Green potential of `1` in
  `TauCeti.Examples.UnitBallThree.ae_setIntegral_ballGreenKernel_three_eq`. Its gradient is
  `∇u(x) = -x / 3` (`gradient_ae_eq`).
* **Its norms.** For this `u`, `‖∇u‖²_{L²} = 4π / 45` (`norm_gradient_sq_eq`),
  `‖u‖²_{L²} = 8π / 945` (`norm_value_sq_eq`), and so `‖u‖²_{H¹} = 92π / 945` (`norm_sq_eq`),
  while the datum has `‖1‖²_{L²(B)} = |B| = 4π / 3` (`norm_sq_eq_of_ae_eq_one`). Hence
  `‖u‖²_{H¹} = (23 / 315) ‖1‖²_{L²(B)}` (`norm_sq_eq_mul_norm_sq`).
* **A coercivity constant for the ball.** On any `Ω ⊆ B` the energy form of `-Δ` satisfies
  `‖w‖²_{H¹} / 5 ≤ ∫_Ω |∇w|²` for every `w ∈ H¹₀(Ω)`
  (`one_div_five_mul_norm_sq_le_energyFormH1_self`): the slab Poincaré inequality
  `‖w‖_{L²} ≤ 2 ‖∇w‖_{L²}` with the diameter `2` of `B` gives the constant `1 / (2² + 1)`. This
  constant is not optimal: the sharp Poincaré constant `1 / π` of `B` would give `π² / (1 + π²)`.
* **The a priori bound.** The weak solution satisfies `‖u‖_{H¹} ≤ ‖1‖_{L²(B)} / (1 / 5)`, with
  `‖1‖_{L²(B)} = √(4π / 3)` (`norm_le_of_isWeakSolutionDirichlet`). By the exact norm above the
  left side is `√(92π / 945) ≈ 0.55`, the right side `5 √(4π / 3) ≈ 10.2`. More generally, on
  every open `Ω ⊆ B` every weak solution `u ∈ H¹₀(Ω)` of `-Δu = f` satisfies
  `‖u‖_{H¹} ≤ 5 ‖f‖_{L²}` (`norm_le_mul_norm`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.2.2 (the energy estimate of the
  Lax–Milgram solution).
-/

public section

open MeasureTheory Metric TopologicalSpace
open scoped Real

namespace TauCeti.Examples.UnitBallThree

variable {Omega : Opens (EuclideanSpace ℝ (Fin 3))}

/-- The torsion function of the unit ball of `ℝ³` is `(1 - ‖x‖²) / 6`. -/
private theorem ballTorsionFunction_fin_three :
    PDE.ballTorsionFunction (Fin 3) = fun x => (1 - ‖x‖ ^ 2) / 6 := by
  ext x
  rw [PDE.ballTorsionFunction_apply, Fintype.card_fin]
  norm_num

/-- **The weak solution of `-Δu = 1` on the unit ball of `ℝ³`.** An element `u ∈ H¹₀(B)` solves
`-Δu = 1` in `B`, `u = 0` on `∂B`, weakly exactly when `u = (1 - ‖x‖²) / 6` almost
everywhere. -/
theorem isWeakSolutionDirichlet_iff_value_ae_eq
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ => 1)
    (u : W1p0 volume Omega 2) :
    PDE.IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u ↔
      W1p.value (u : W1p volume Omega 2)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))]
          fun x => (1 - ‖x‖ ^ 2) / 6 := by
  rw [PDE.isWeakSolutionDirichlet_iff_value_ae_eq_ballTorsionFunction (n := 2) hΩ hf,
    ballTorsionFunction_fin_three]

/-- **The Dirichlet energy of `(1 - ‖x‖²) / 6` on the unit ball of `ℝ³`** is
`‖∇u‖²_{L²} = 4π / 45`. -/
theorem norm_gradient_sq_eq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x => (1 - ‖x‖ ^ 2) / 6) :
    ‖W1p.gradient u‖ ^ 2 = 4 * π / 45 := by
  rw [PDE.norm_gradient_sq_of_value_ae_eq_ballTorsionFunction (n := 2) hΩ
    (ballTorsionFunction_fin_three ▸ hu), EuclideanSpace.volume_real_ball_fin_three 0 zero_le_one]
  norm_num
  ring

/-- **The gradient of `(1 - ‖x‖²) / 6`.** If `u ∈ H¹(Ω)` equals `(1 - ‖x‖²) / 6` almost
everywhere, then its weak gradient is `∇u(x) = -x / 3` almost everywhere. -/
theorem gradient_ae_eq {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x => (1 - ‖x‖ ^ 2) / 6) :
    W1p.gradient u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x => -(1 / 3 : ℝ) • x := by
  rw [← ballTorsionFunction_fin_three] at hu
  filter_upwards [W1p.gradient_ae_eq_of_contDiffOn u PDE.contDiff_ballTorsionFunction.contDiffOn hu]
    with x hx
  rw [hx, PDE.gradient_ballTorsionFunction, Fintype.card_fin]
  norm_num

/-- **The `L²` norm of `(1 - ‖x‖²) / 6` on the unit ball of `ℝ³`** is given by
`‖u‖²_{L²} = 8π / 945`. -/
theorem norm_value_sq_eq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x => (1 - ‖x‖ ^ 2) / 6) :
    ‖W1p.value u‖ ^ 2 = 8 * π / 945 := by
  rw [PDE.norm_value_sq_of_value_ae_eq_ballTorsionFunction (n := 2) hΩ
    (ballTorsionFunction_fin_three ▸ hu), EuclideanSpace.volume_real_ball_fin_three 0 zero_le_one]
  norm_num
  ring

/-- **The `H¹` norm of `(1 - ‖x‖²) / 6` on the unit ball of `ℝ³`** is given by
`‖u‖²_{H¹} = 92π / 945`. -/
theorem norm_sq_eq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x => (1 - ‖x‖ ^ 2) / 6) :
    ‖u‖ ^ 2 = 92 * π / 945 := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, norm_value_sq_eq hΩ hu,
    norm_gradient_sq_eq hΩ hu]
  ring

/-- **The `L²` norm of the datum.** The constant datum `f = 1` on the unit ball of `ℝ³` has
`‖f‖²_{L²} = |B| = 4π / 3`. -/
theorem norm_sq_eq_of_ae_eq_one (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ => 1) :
    ‖f‖ ^ 2 = 4 * π / 3 := by
  rw [Lp.norm_sq_eq_integral_of_ae_eq hf]
  simp [hΩ, EuclideanSpace.volume_real_ball_fin_three, mul_comm]

/-- **The exact ratio of the norms.** If `u` equals `(1 - ‖x‖²) / 6` on the unit ball of `ℝ³`
and `f = 1` there, then `‖u‖²_{H¹} = (23 / 315) ‖f‖²_{L²}`. -/
theorem norm_sq_eq_mul_norm_sq (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ => 1)
    {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x => (1 - ‖x‖ ^ 2) / 6) :
    ‖u‖ ^ 2 = 23 / 315 * ‖f‖ ^ 2 := by
  rw [norm_sq_eq hΩ hu, norm_sq_eq_of_ae_eq_one hΩ hf]
  ring

/-- **A coercivity constant for the unit ball of `ℝ³`.** On every open `Ω ⊆ B` the energy form
of `-Δ` satisfies `‖w‖²_{H¹} / 5 ≤ ∫_Ω |∇w|²` for every `w ∈ H¹₀(Ω)`, by the slab Poincaré
inequality with the diameter `2` of the ball. The constant `1 / 5` is not sharp. -/
theorem one_div_five_mul_norm_sq_le_energyFormH1_self
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ball 0 1) (w : W1p0 volume Omega 2) :
    1 / 5 * ‖w‖ ^ 2 ≤ PDE.energyFormH1 (fun _ => 1) 0 0 (w : W1p volume Omega 2) w := by
  have h := PDE.UniformlyEllipticOn.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift
    (PDE.uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
    aestronglyMeasurable_const (b := 0) (fun _ _ => rfl) (gamma := 0) (fun _ _ => by simp)
    (fun _ _ => le_rfl) (W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ w.property)
  convert h using 2 <;> norm_num

/-- **The a priori bound for `-Δu = 1` on the unit ball of `ℝ³`.** The weak solution `u ∈ H¹₀(B)`
satisfies `‖u‖_{H¹} ≤ ‖f‖_{L²} / C`, where `‖f‖_{L²} = √(4π / 3)` is the norm of the datum `f = 1`
and `C = 1 / 5` is the coercivity constant of `one_div_five_mul_norm_sq_le_energyFormH1_self`. -/
theorem norm_le_of_isWeakSolutionDirichlet
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ => 1)
    {u : W1p0 volume Omega 2} (hu : PDE.IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u) :
    ‖u‖ ≤ √(4 * π / 3) / (1 / 5) := by
  have hf2 : ‖f‖ = √(4 * π / 3) := by
    rw [← norm_sq_eq_of_ae_eq_one hΩ hf, Real.sqrt_sq (norm_nonneg f)]
  exact hf2 ▸ PDE.norm_le_of_isWeakSolutionDirichlet (by norm_num)
    (one_div_five_mul_norm_sq_le_energyFormH1_self hΩ.le) hu

/-- **The a priori bound on subsets of the unit ball.** On every open `Ω` inside the unit ball of
`ℝ³`, every weak solution `u ∈ H¹₀(Ω)` of `-Δu = f` satisfies
`‖u‖_{H¹} ≤ ‖f‖_{L²} / C = 5 ‖f‖_{L²}`, with the coercivity constant `C = 1 / 5` of
`one_div_five_mul_norm_sq_le_energyFormH1_self`. For `Ω` the unit ball and `f = 1` the exact
value is `‖u‖_{H¹} = √(23 / 315) ‖f‖_{L²}` (`norm_sq_eq_mul_norm_sq`). -/
theorem norm_le_mul_norm (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    {u : W1p0 volume Omega 2} (hu : PDE.IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u) :
    ‖u‖ ≤ 5 * ‖f‖ := by
  have h := PDE.norm_le_of_isWeakSolutionDirichlet (by norm_num)
    (one_div_five_mul_norm_sq_le_energyFormH1_self hΩ) hu
  rwa [div_eq_mul_inv, one_div, inv_inv, mul_comm] at h

end TauCeti.Examples.UnitBallThree
