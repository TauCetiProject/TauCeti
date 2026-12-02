/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Linear
public import Mathlib.Analysis.Complex.Isometry

/-!
# Rotations of the plane are not hyperbolic

For a rotation `R` of the plane `ℂ`, every vector has a bounded orbit, `‖Rⁿ v‖ = ‖v‖`
(`TauCeti.Examples.norm_iterate_rotation`), and no nonzero vector decays
(`TauCeti.Examples.tendsto_norm_iterate_rotation_iff`). So the bounded vectors and the decaying
vectors, which agree on the stable subspace of a hyperbolic set, differ here, and no nonempty set
is a hyperbolic set of `R` (`TauCeti.Examples.not_isHyperbolicSet_rotation`): the
characterisation of the stable subspace by bounded orbits needs hyperbolicity.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.Examples

/-- The orbit of a vector under a rotation of the plane has constant norm. -/
theorem norm_iterate_rotation (a : Circle) (n : ℕ) (v : ℂ) : ‖(⇑(rotation a))^[n] v‖ = ‖v‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]

/-- **Check.** Under a rotation of the plane, the norms `‖Rⁿ v‖` tend to zero only for `v = 0`,
although they are bounded for every `v`. -/
theorem tendsto_norm_iterate_rotation_iff (a : Circle) (v : ℂ) :
    Tendsto (fun n ↦ ‖(⇑(rotation a))^[n] v‖) atTop (𝓝 0) ↔ v = 0 := by
  simp_rw [norm_iterate_rotation, tendsto_const_nhds_iff, norm_eq_zero]

/-- **Check.** No nonempty set is a hyperbolic set of a rotation of the plane. -/
theorem not_isHyperbolicSet_rotation (a : Circle) {Λ : Set ℂ} (hΛ : Λ.Nonempty) :
    ¬ IsHyperbolicSet 𝓘(ℝ, ℂ) ((rotation a).toContinuousLinearEquiv.toContDiffDiffeomorph 1) Λ :=
  (rotation a).toContinuousLinearEquiv.not_isHyperbolicSet_toContDiffDiffeomorph_of_norm_map
    (rotation a).norm_map hΛ

end TauCeti.Examples
