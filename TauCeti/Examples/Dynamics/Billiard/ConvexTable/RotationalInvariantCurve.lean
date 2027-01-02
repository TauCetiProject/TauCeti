/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.Sides
public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
import TauCeti.Dynamics.Billiard.ConvexTable.RotationalInvariantCurve

/-!
# Rotational invariant curves of the circular billiard

Checks for `TauCeti.ConvexTable.exists_lipschitzWith_of_isRotationalInvariantCurve` on the circle of
radius `R`: every circle `δ = c` with `0 < c < π` is a rotational invariant curve of the billiard
ball map in the phase cylinder, so the hypotheses of the theorem are met, and the function whose
graph it is must be the constant `c`, which is `0`-Lipschitz. The bound `1/(2R)` that the slopes of
the images of the verticals give for these curves is computed in
`TauCeti.Examples.Dynamics.Billiard.ConvexTable.InvariantGraph`.
-/

public section

open Set TauCeti ConvexTable
open scoped NNReal

namespace TauCeti.Examples.ConvexTableRotationalInvariantCurve

variable {R : ℝ} [Fact (0 < 2 * Real.pi * R)] {c : ℝ}

/-- The circles `δ = c` are rotational invariant curves of the circular billiard. -/
theorem isRotationalInvariantCurve_circle (hc : c ∈ Ioo 0 Real.pi) :
    IsRotationalInvariantCurve (circle R).billiardMap
      {z : AddCircle (2 * Real.pi * R) × ℝ | z.2 = c} := by
  refine isRotationalInvariantCurve_horizontal (Fact.out : 0 < 2 * Real.pi * R).ne' ?_
  have h (s : ℝ) : (circle R).billiardMap ((s : AddCircle (2 * Real.pi * R)), c) =
      (((s + 2 * R * c : ℝ) : AddCircle (2 * Real.pi * R)), c) := by
    rw [billiardMap_mk _ s hc, billiardLift_circle R s hc]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨θ, δ⟩, hδ, rfl⟩
    obtain rfl : δ = c := hδ
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact congrArg Prod.snd (h s)
  · rintro ⟨θ, δ⟩ rfl
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨(((s - 2 * R * δ : ℝ) : AddCircle (2 * Real.pi * R)), δ), rfl,
      (h _).trans (by rw [sub_add_cancel])⟩

/-- The theorem applies to the circles `δ = c`, and the function that it gives is the constant
`c`. -/
example (hc : c ∈ Ioo 0 Real.pi) :
    ∃ (K : ℝ≥0) (ψ : AddCircle (2 * Real.pi * R) → Ioo 0 Real.pi), LipschitzWith K ψ ∧
      ∀ θ, (ψ θ : ℝ) = c := by
  obtain ⟨K, ψ, hK, hψ⟩ := (circle R).exists_lipschitzWith_of_isRotationalInvariantCurve le_top
    (by rintro ⟨θ, δ⟩ rfl; exact ⟨mem_univ _, hc⟩) (isRotationalInvariantCurve_circle hc)
  exact ⟨K, ψ, hK, fun θ ↦ (Set.ext_iff.1 hψ (θ, ψ θ)).2 rfl⟩

end TauCeti.Examples.ConvexTableRotationalInvariantCurve
