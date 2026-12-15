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
(`TauCeti.StrictConvexBilliardTable.nonwanderingSet_billiardMap`); so `Ψ⁻¹` carries this to `T`
(`Homeomorph.nonwanderingSet_symm_comp_comp`).
The phase cylinder is dense in the closed cylinder and `T'` restricts to `T` there
(`TauCeti.ConvexTable.semiconj_cylinderInclusion`), so the non-wandering set of `T'` is closed
and contains a dense set; the points of the two boundary circles are moreover fixed by `T'`.
Herman (*Sur les courbes invariantes par les difféomorphismes de l'anneau*, Chapitre I, 3.4.4)
draws the same conclusion from Poincaré recurrence for an invariant probability measure of full
support.
-/

public section

open Function Set

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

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
  -- The coercion of `Ψ.trans (β.trans Ψ.symm)` is `Ψ.symm ∘ β ∘ Ψ` by definition of
  -- `Homeomorph.trans`. No lemma can rewrite it, nor `hβ` below: `β` acts on
  -- `AddCircle T.toStrictConvexBilliardTable.period × (-1, 1)`, whose period is `ℓ` only by
  -- definition (`toStrictConvexBilliardTable_period`), so the goal is not type-correct at the
  -- transparency of `rw` and `simp`. The remaining steps are therefore terms.
  change nonwanderingSet ((cosPhaseHomeomorph ℓ).symm ∘
    T.toStrictConvexBilliardTable.billiardHomeomorph ∘ cosPhaseHomeomorph ℓ) = univ
  exact ((cosPhaseHomeomorph ℓ).nonwanderingSet_symm_comp_comp _).trans
    ((congrArg (cosPhaseHomeomorph ℓ ⁻¹' ·) hβ).trans preimage_univ)

/-- **Every point of the closed cylinder is non-wandering.** For a table of class `C²`, the
non-wandering set of the billiard ball map extended to the closed cylinder
`AddCircle ℓ × [0, π]` is the whole closed cylinder. -/
theorem nonwanderingSet_closedBilliardHomeomorph (hk : 2 ≤ k) :
    nonwanderingSet T.closedBilliardHomeomorph = univ :=
  T.semiconj_cylinderInclusion.nonwanderingSet_eq_univ continuous_cylinderInclusion
    (denseRange_cylinderInclusion Real.pi_pos.ne) (T.nonwanderingSet_billiardHomeomorph hk)

end ConvexTable

end TauCeti
