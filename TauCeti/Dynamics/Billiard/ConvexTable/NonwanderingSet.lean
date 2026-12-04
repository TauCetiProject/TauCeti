/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ClosedCylinder
public import TauCeti.Dynamics.Billiard.ConvexTable.Comparison
public import TauCeti.Dynamics.NonwanderingSet
import TauCeti.Dynamics.Billiard.NonwanderingSet

/-!
# The billiard ball map of a convex table has no wandering points

Let `γ` be a convex table of perimeter `ℓ`, of class `C^k` with `k ≥ 2`. Every state of the phase
cylinder `AddCircle ℓ × (0, π)` is non-wandering for the billiard ball map `T`
(`TauCeti.ConvexTable.nonwanderingSet_billiardHomeomorph`), and every point of the closed cylinder
`AddCircle ℓ × [0, π]` is non-wandering for its extension `T'`
(`TauCeti.ConvexTable.nonwanderingSet_closedBilliardHomeomorph`).

The map `Ψ(s, δ) = (s, cos δ)` (`TauCeti.cosPhaseHomeomorph`) conjugates `T` to the billiard map
of the underlying strictly convex billiard table
(`TauCeti.ConvexTable.billiardHomeomorph_eq_trans`), which has no wandering points by
Poincaré recurrence for its invariant area of full support
(`TauCeti.StrictConvexBilliardTable.nonwanderingSet_billiardMap`); so `Ψ⁻¹` carries this to `T`.
The phase cylinder is dense in the closed cylinder and `T'` restricts to `T` there
(`TauCeti.ConvexTable.semiconj_cylinderInclusion`), so the non-wandering set of `T'` is closed
and contains a dense set; the points of the two boundary circles are moreover fixed by `T'`.
This is the first Check of the non-wandering set for billiard tables (Herman, *Sur les courbes
invariantes par les difféomorphismes de l'anneau*, Chapitre I, 3.4.4, draws the same conclusion
from Poincaré recurrence for an invariant probability measure of full support).
-/

public section

open Function Set

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- A conjugate `e⁻¹ ∘ g ∘ e` of a map without wandering points has no wandering points. -/
private theorem nonwanderingSet_trans_trans_symm {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (g : Y ≃ₜ Y) (hg : nonwanderingSet g = univ) :
    nonwanderingSet (e.trans (g.trans e.symm)) = univ :=
  Semiconj.nonwanderingSet_eq_univ (φ := e.symm) (fun y => by simp) e.symm.continuous
    e.symm.surjective.denseRange hg

/-- **Every state of a convex billiard is non-wandering.** For a table of class `C²`, the
non-wandering set of the billiard ball map of the phase cylinder `AddCircle ℓ × (0, π)` is the
whole cylinder. -/
theorem nonwanderingSet_billiardHomeomorph (hk : 2 ≤ k) :
    nonwanderingSet T.billiardHomeomorph = univ := by
  have hβ : nonwanderingSet T.toStrictConvexBilliardTable.billiardHomeomorph = univ := by
    rw [StrictConvexBilliardTable.coe_billiardHomeomorph]
    exact StrictConvexBilliardTable.nonwanderingSet_billiardMap
      (χ := T.toStrictConvexBilliardTable) (by simpa using T.differentiable_deriv hk)
  rw [T.billiardHomeomorph_eq_trans]
  exact nonwanderingSet_trans_trans_symm _ _ hβ

/-- **Every point of the closed cylinder is non-wandering.** For a table of class `C²`, the
non-wandering set of the billiard ball map extended to the closed cylinder
`AddCircle ℓ × [0, π]` is the whole closed cylinder. -/
theorem nonwanderingSet_closedBilliardHomeomorph (hk : 2 ≤ k) :
    nonwanderingSet T.closedBilliardHomeomorph = univ :=
  T.semiconj_cylinderInclusion.nonwanderingSet_eq_univ continuous_cylinderInclusion
    (denseRange_cylinderInclusion Real.pi_pos.ne) (T.nonwanderingSet_billiardHomeomorph hk)

end ConvexTable

end TauCeti
