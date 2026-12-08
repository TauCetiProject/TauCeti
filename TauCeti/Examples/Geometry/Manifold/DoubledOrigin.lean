/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Gluing.Double
import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel

/-!
# The regular fibre at the doubled origin

Glue two real lines along the complement of zero. The fold map back to the real line is
the identity in each chart, so zero is a regular value even though the source is non-Hausdorff.
The regular-fibre theorem gives the two origins an embedded zero-dimensional manifold structure.
The two chart inclusions identify this fibre diffeomorphically with the discrete space `Bool`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 1 (the line with two origins)
  and Corollary 5.14 (regular level sets).
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.RegularFiberExamples

example : ¬ T2Space (doubleGlueData ℝ ⟨{0}ᶜ, isOpen_compl_singleton⟩).toGlueData.glued := by
  simpa [t2Space_doubleGlueData_iff] using fun _ ↦ not_isOpen_singleton (0 : ℝ)

/-- The regular fibre over zero in the line with two origins is an embedded zero-manifold.
The diffeomorphism from the discrete pair sends each label to its own copy of the origin. -/
theorem exists_diffeomorph_doubleFold_fiber_zero :
    let U : Opens ℝ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    let D := doubleGlueData ℝ U
    letI := D.chartedSpace ℝ
    letI : ChartedSpace (Fin 0 → ℝ) Bool := ChartedSpace.ofDiscreteTopology
    ∃ a : ChartedSpace (Fin 0 → ℝ) {p // doubleFold U p = 0},
      letI := a
      IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ {p // doubleFold U p = 0} ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ) ∞
        (Subtype.val : {p // doubleFold U p = 0} → D.toGlueData.glued) ∧
      ∃ e : Bool ≃ₘ⟮𝓘(ℝ, Fin 0 → ℝ), 𝓘(ℝ, Fin 0 → ℝ)⟯ {p // doubleFold U p = 0},
        ∀ b, (e b).val = D.toGlueData.ι ⟨b⟩ (0 : ℝ) := by
  intro U D
  let := D.chartedSpace ℝ
  let : ChartedSpace (Fin 0 → ℝ) Bool := ChartedSpace.ofDiscreteTopology
  let : IsManifold 𝓘(ℝ) ∞ D.toGlueData.glued := (isCompatible_doubleGlueData U).isManifold
  have h := isLocalDiffeomorph_doubleFold (I := 𝓘(ℝ)) (n := ∞) U
  have hf := exists_regularFiber_smoothEmbedding (by simp : (1 : ℕ∞ω) ≤ ∞) h.contMDiff
    BoundarylessManifold.isInteriorPoint (h.isRegularValue (by simp) 0)
  -- The regular-fibre model has dimension dim ℝ − dim ℝ.
  erw [Nat.sub_self (Module.finrank ℝ ℝ)] at hf
  obtain ⟨a, ha, hemb, _⟩ := hf
  refine ⟨a, ha, hemb, ?_⟩
  let := a
  let : DiscreteTopology {p // doubleFold U p = 0} := ChartedSpace.discreteTopology (Fin 0 → ℝ) _
  let e := doubleFoldFiberEquiv (U := U) (x := 0) (by simp [U])
  exact ⟨⟨e, contMDiff_of_discreteTopology, contMDiff_of_discreteTopology⟩,
    doubleFoldFiberEquiv_apply _⟩

end TauCeti.RegularFiberExamples
