/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Grid

/-!
# The unit state at the origin

The unit state `δ₀ = unitAtOrigin n` of the `n`-dimensional lattice, with one component, shared
by the checks of multilinear interpolation and of the discrete Sobolev inequality.
-/

public section

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

/-- The unit state `δ₀` at the origin, with one component. -/
noncomputable def unitAtOrigin (n : ℕ) : State n 1 := Finsupp.single 0 fun _ ↦ 1

/-- `unitAtOrigin n` is the single state with value `1` at the origin. -/
theorem unitAtOrigin_def (n : ℕ) : unitAtOrigin n = Finsupp.single 0 fun _ ↦ 1 := (rfl)

/-- `unitAtOrigin n` is `1` at the origin and `0` elsewhere. -/
@[simp] theorem unitAtOrigin_apply (n : ℕ) (j : Fin n → ℤ) :
    unitAtOrigin n j = if j = 0 then (fun _ ↦ 1 : Fin 1 → ℝ) else 0 := by
  simp [unitAtOrigin_def, Finsupp.single_apply, eq_comm]

/-- The unit state `unitAtOrigin n` is supported at the origin. -/
@[simp] theorem support_unitAtOrigin (n : ℕ) : (unitAtOrigin n).support = {0} := by
  rw [unitAtOrigin_def]
  exact Finsupp.support_single _ (Function.ne_iff.2 ⟨0, one_ne_zero⟩)

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
