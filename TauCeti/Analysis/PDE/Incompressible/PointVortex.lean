/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Symmetries and first moment of planar point vortices

A complex affine change of positions and a common rescaling of the circulations
act on the equations by a change of time.

Each pair contributes equal and opposite terms to the velocity of the first moment.
Consequently the circulation-weighted sum of positions is constant on any interval
of motion, even when the total circulation vanishes.
-/

public section

attribute [local instance] Complex.finrank_real_complex_fact

namespace TauCeti.PointVortex

variable {ι : Type*} [Fintype ι]

/-- Velocity of vortex `j` in the planar point-vortex system with circulations `Γ`.
The diagonal term vanishes by division by zero in Lean. The physical system uses
injective configurations `z`, where only this self-interaction is omitted. -/
noncomputable def velocity (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) : ℂ :=
  ∑ k, (Γ k : ℂ) * Complex.orientation.biotSavartKernel (z j - z k)

/-- Each vortex moves with the sum of the Biot–Savart velocities induced by the others. -/
theorem velocity_def (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    velocity Γ z j = ∑ k, (Γ k : ℂ) * Complex.orientation.biotSavartKernel (z j - z k) :=
  (rfl)

open scoped ComplexConjugate

/-- Under a direct similarity the velocity rotates with the configuration and scales
inversely with distance. The identity extends to the constant map and to collisions. -/
theorem velocity_affine (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) (a b : ℂ) (c : ℝ) :
    velocity (fun k => c * Γ k) (fun k => a * z k + b) j =
      a * ((c / ‖a‖ ^ 2) • velocity Γ z j) := by
  rw [velocity_def, velocity_def, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_sub_add_right_eq_sub, ← mul_sub, Complex.biotSavartKernel_eq_mul_conj_inv,
    Complex.biotSavartKernel_eq_mul_conj_inv, mul_inv_rev, map_mul, map_inv₀,
    map_inv₀, Complex.inv_def (conj a), Complex.conj_conj, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq, Complex.real_smul, div_eq_mul_inv]
  push_cast
  ring

/-- Transport the point-vortex equations under similarities and changes of circulation.
Taking unit circulation factor gives translations, rotations and parabolic scaling.
Taking spatial factor one and circulation factor minus one gives time reversal. -/
theorem hasDerivWithinAt_affine {Γ : ι → ℝ} {z : ℝ → ι → ℂ} {s : Set ℝ}
    (a b : ℂ) (c t : ℝ) (j : ι)
    (hz : HasDerivWithinAt (fun r => z r j) (velocity Γ (z (c / ‖a‖ ^ 2 * t)) j)
      s (c / ‖a‖ ^ 2 * t)) :
    HasDerivWithinAt (fun r => a * z (c / ‖a‖ ^ 2 * r) j + b)
      (velocity (fun k => c * Γ k) (fun k => a * z (c / ‖a‖ ^ 2 * t) k + b) j)
      ((fun r => c / ‖a‖ ^ 2 * r) ⁻¹' s) t := by
  rw [velocity_affine]
  have ht := (hasDerivAt_id' t).const_mul (c / ‖a‖ ^ 2)
  rw [mul_one] at ht
  exact ((hz.scomp t ht.hasDerivWithinAt (fun _ h => h)).const_mul a).add_const b

/-- Pairwise cancellation of the circulation-weighted velocities. -/
@[simp]
theorem sum_mul_velocity_eq_zero (Γ : ι → ℝ) (z : ι → ℂ) :
    ∑ j, (Γ j : ℂ) * velocity Γ z j = 0 := by
  simp only [velocity_def, Finset.mul_sum]
  refine Finset.sum_sum_eq_zero_of_diag Finset.univ (fun j _ ↦ by simp) fun j _ k _ _ ↦ ?_
  rw [← neg_sub (z k) (z j), Orientation.biotSavartKernel_neg]
  ring

/-- The first moment is conserved between any two times in an interval on which
the positions satisfy the point-vortex equations, including at its endpoints. -/
theorem firstMoment_eq (Γ : ι → ℝ) (z : ℝ → ι → ℂ) {s : Set ℝ} (hs : Convex ℝ s)
    (hz : ∀ t ∈ s, ∀ j, HasDerivWithinAt (fun r => z r j) (velocity Γ (z t) j) s t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ∑ j, (Γ j : ℂ) * z a j = ∑ j, (Γ j : ℂ) * z b j := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun r => ∑ j, (Γ j : ℂ) * z r j) (0 : ℂ) s t := by
    intro t ht
    rw [← sum_mul_velocity_eq_zero Γ (z t)]
    exact HasDerivWithinAt.fun_sum fun j _ => (hz t ht j).const_mul (Γ j : ℂ)
  exact hs.isPreconnected.eq_of_hasDerivWithinAt_zero hd ha hb

end TauCeti.PointVortex
