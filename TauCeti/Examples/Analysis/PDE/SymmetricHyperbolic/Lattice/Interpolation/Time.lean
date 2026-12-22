/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Time
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Checks for the space-time interpolant

On a time step `[m k, (m + 1) k]`, `m < N`:
* a sequence of grid functions constant in time has the interpolant `interp h v`
  (`timeInterp_const`);
* the samples `v m = (m k) • w` of a function linear in time are interpolated exactly:
  `U(t, x) = t • interp h w x` (`timeInterp_natCast_mul_smul`);
* at the midpoint `(m + 1/2) k` the interpolant is the mean of the interpolants of `v m` and
  `v (m + 1)` (`timeInterp_midpoint`).
-/

public section

open Set

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {h k t : ℝ} {N m : ℕ}

/-- A sequence constant in time has the interpolant `interp h v`. -/
theorem timeInterp_const (hk : 0 < k) (hm : m < N) (v : (Fin n → ℤ) → E)
    (ht : t ∈ Icc (m * k) ((m + 1) * k)) (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N (fun _ ↦ v) t x = interp h v x := by
  simp [timeInterp_eq_of_mem_Icc h hk hm _ ht]

/-- The samples of a function linear in time are interpolated exactly. -/
theorem timeInterp_natCast_mul_smul (hk : 0 < k) (hm : m < N) (w : (Fin n → ℤ) → E)
    (ht : t ∈ Icc (m * k) ((m + 1) * k)) (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N (fun m ↦ ((m : ℝ) * k) • w) t x = t • interp h w x := by
  rw [timeInterp_eq_of_mem_Icc h hk hm _ ht]
  simp only [interp_smul, ← sub_smul, smul_smul, ← add_smul]
  congr 1
  push_cast
  field_simp
  ring

/-- At the midpoint of a time step the interpolant is the mean of the two neighbouring
interpolants. -/
theorem timeInterp_midpoint (hk : 0 < k) (hm : m < N) (v : ℕ → (Fin n → ℤ) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N v ((m + 1 / 2) * k) x =
      (1 / 2 : ℝ) • (interp h (v m) x + interp h (v (m + 1)) x) := by
  have hθ : ((m + 1 / 2) * k - m * k) / k = 1 / 2 := by field_simp; ring
  rw [timeInterp_eq_of_mem_Icc h hk hm _ ⟨by nlinarith, by nlinarith⟩, hθ]
  module

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
