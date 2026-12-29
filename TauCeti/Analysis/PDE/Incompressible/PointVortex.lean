/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# First moment of planar point vortices

Each pair contributes equal and opposite terms to the velocity of the first moment.
Consequently the circulation-weighted sum of positions is constant on any interval
of motion, even when the total circulation vanishes.
-/

public section

open scoped ComplexConjugate Real

namespace TauCeti.PointVortex

variable {ι : Type*} [Fintype ι]

/-- Velocity of vortex `j` in the planar point-vortex system with circulations `Γ`.
The diagonal term vanishes by division by zero in Lean. The physical system uses
injective configurations `z`, where only this self-interaction is omitted. -/
noncomputable def velocity (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) : ℂ :=
  Complex.I / (2 * π) * ∑ k, (Γ k : ℂ) / conj (z j - z k)

/-- Pairwise cancellation of the circulation-weighted velocities. -/
theorem sum_mul_velocity_eq_zero (Γ : ι → ℝ) (z : ι → ℂ) :
    ∑ j, (Γ j : ℂ) * velocity Γ z j = 0 := by
  let a (j k : ι) := (Γ j : ℂ) * (Complex.I / (2 * π) * (Γ k / conj (z j - z k)))
  have h : (∑ j, ∑ k, a j k) = -(∑ j, ∑ k, a j k) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold a
    rw [← neg_sub (z k) (z j), map_neg, div_neg]
    ring
  simp only [velocity, Finset.mul_sum]
  exact CharZero.neg_eq_self_iff.mp h.symm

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
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℂ))
      hd (C := 0) (by simp) hb ha

end TauCeti.PointVortex
