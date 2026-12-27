/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Elasticity.Kolosov
public import TauCeti.Analysis.PDE.Stokes.Stress

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The two-dimensional Lamé stress and Kolosov gauge invariance

For a displacement `u : ℂ → ℂ`, the isotropic stress `TauCeti.planeLameStress λ μ u` uses
the supplied two-dimensional Lamé constants. Its matrix formula is the Newtonian stress
with pressure `−λ div u` and the real derivative in the basis `(1, i)`. No three-dimensional
plane-stress reduction of the coefficients is performed.

* `TauCeti.planeLameStress_add_rigid` shows that adding an infinitesimal rotation and
  translation preserves the stress.
* `TauCeti.planeLameStress_kolosov_gauge` applies this to the gauge change of the Kolosov
  potentials when the first potential is complex differentiable near the point.

## References

* N. I. Muskhelishvili, *Some Basic Problems of the Mathematical Theory of Elasticity*,
  Noordhoff, 1953, Chapter 5, §§ 32–33.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Topology

namespace TauCeti

/-- The two-dimensional Lamé stress `λ div(u) Id + μ (Du + Duᵀ)`. -/
def planeLameStress (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Stokes.newtonianStress mu (-(lam * planeDiv u z))
    (LinearMap.toMatrix basisOneI basisOneI (fderiv ℝ u z : ℂ →ₗ[ℝ] ℂ))

/-- The Lamé law is the Newtonian matrix law with the pressure set to `−λ div u`. -/
theorem planeLameStress_eq_newtonianStress (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    planeLameStress lam mu u z =
      Stokes.newtonianStress mu (-(lam * planeDiv u z))
        (LinearMap.toMatrix basisOneI basisOneI (fderiv ℝ u z : ℂ →ₗ[ℝ] ℂ)) :=
  (rfl)

/-- The Cartesian entries of the two-dimensional Lamé stress. -/
theorem planeLameStress_eq_cartesian (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    planeLameStress lam mu u z =
      !![lam * planeDiv u z + 2 * mu * (fderiv ℝ u z 1).re,
         mu * ((fderiv ℝ u z 1).im + (fderiv ℝ u z I).re);
         mu * ((fderiv ℝ u z 1).im + (fderiv ℝ u z I).re),
         lam * planeDiv u z + 2 * mu * (fderiv ℝ u z I).im] := by
  rw [planeLameStress_eq_newtonianStress]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, add_comm] <;> ring

/-- The two-dimensional Lamé stress is symmetric. -/
@[simp]
theorem transpose_planeLameStress (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    (planeLameStress lam mu u z).transpose = planeLameStress lam mu u z := by
  rw [planeLameStress_eq_newtonianStress, Stokes.transpose_newtonianStress]

/-- Infinitesimal rotation and translation preserve the two-dimensional Lamé stress.
At a point of nondifferentiability both total derivatives vanish. -/
theorem planeLameStress_add_rigid (lam mu t : ℝ) (u : ℂ → ℂ) (b z : ℂ) :
    planeLameStress lam mu (fun w ↦ u w + (I * t * w + b)) z = planeLameStress lam mu u z := by
  have hr := ((hasDerivAt_id' z).const_mul (I * t) |>.add_const b).complexToReal_fderiv
  rw [planeLameStress_eq_newtonianStress, planeLameStress_eq_newtonianStress]
  by_cases hu : DifferentiableAt ℝ u z
  · have hd := hu.hasFDerivAt.fun_add hr
    have hdv : planeDiv (fun w ↦ u w + (I * t * w + b)) z = planeDiv u z := by
      simp [planeDiv_def, hd.fderiv]
    let B := LinearMap.toMatrix basisOneI basisOneI
      ((I * t * 1) • (1 : ℂ →L[ℝ] ℂ)).toLinearMap
    have hB : B.transpose = -B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr]
    rw [hdv, hd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
    simpa only [add_zero, Stokes.newtonianStress_of_transpose_eq_neg mu 0 hB, zero_smul,
      neg_zero] using Stokes.newtonianStress_add mu (-(lam * planeDiv u z)) 0
        (LinearMap.toMatrix basisOneI basisOneI (fderiv ℝ u z : ℂ →ₗ[ℝ] ℂ)) B
  · have hn : ¬ DifferentiableAt ℝ (fun w ↦ u w + (I * t * w + b)) z :=
      hr.differentiableAt.fun_add_iff_left.not.mpr hu
    simp only [planeDiv_def, fderiv_zero_of_not_differentiableAt hu,
      fderiv_zero_of_not_differentiableAt hn]

/-- **Gauge invariance of Kolosov stresses.** The gauge acts on the displacement by a rigid
motion. This does not require any regularity of the second potential. -/
theorem planeLameStress_kolosov_gauge (lam mu ε : ℝ) (a b : ℂ) {φ : ℂ → ℂ} (ψ : ℂ → ℂ)
    {z : ℂ} (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w) :
    planeLameStress lam mu
      (kolosovDisplacement lam mu (fun w ↦ φ w + I * ε * w + a) (fun w ↦ ψ w + b)) z =
    planeLameStress lam mu (kolosovDisplacement lam mu φ ψ) z := by
  have hu := hφ.mono fun _ hw ↦ kolosovDisplacement_gauge lam mu ε a b ψ hw
  have hd := EventuallyEq.fderiv_eq (𝕜 := ℝ) hu
  rw [← planeLameStress_add_rigid lam mu (((lam + 3 * mu) / (lam + mu) + 1) * ε / (2 * mu))
    (kolosovDisplacement lam mu φ ψ)
    ((((lam + 3 * mu) / (lam + mu) : ℝ) * a - conj b) / (2 * (mu : ℂ))) z]
  simp only [planeLameStress_eq_newtonianStress, planeDiv_def, hd]

end TauCeti
