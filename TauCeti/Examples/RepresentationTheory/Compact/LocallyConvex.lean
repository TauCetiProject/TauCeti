/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.LocallyConvex.IsotypicProjector.Basic
import TauCeti.RepresentationTheory.Compact.Invariants

/-!
# Locally convex representations of compact groups: checks

Checks for `ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace` and
`ContRepresentation.locallyConvexIsotypicProjector` on the space `ℕ → ℂ` with its product
topology. This space is complete, Hausdorff and locally convex but has no compatible norm, so
neither the Banach density theorem nor the Bochner integral formula for the projector applies to it.

* The density theorem applies to the trivial representation of any compact group on `ℕ → ℂ`.
* On the trivial representation, the projector of the trivial one-dimensional representation is
  the identity.
* On the trivial representation, the projector of a representation without nonzero invariant
  vectors, for instance a nontrivial irreducible one, is zero.
-/

public section

noncomputable section

open MeasureTheory ContRepresentation

namespace TauCeti.LocallyConvexIsotypicChecks

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The trivial representation of a compact group on the non-normable space `ℕ → ℂ` satisfies the
hypotheses of the locally convex density theorem. -/
example : Dense ((trivial ℂ G (ℕ → ℂ)).toRepresentation.gFiniteSubmodule : Set (ℕ → ℂ)) :=
  dense_gFiniteSubmodule_of_locallyConvexSpace _ fun v ↦ by
    simpa only [trivial_apply] using continuous_const

variable [MeasurableSpace G] [BorelSpace G]

/-- On the trivial representation, `e_σ v = (∫ g, dim(σ) conj(χ_σ g)) • v`. -/
theorem locallyConvexIsotypicProjector_trivial_apply {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] (σ : ContRepresentation ℂ G W) (hσ : Continuous σ)
    (v : ℕ → ℂ) :
    locallyConvexIsotypicProjector (trivial ℂ G (ℕ → ℂ)) (continuous_apply_prod_trivial ℂ G _)
      σ hσ v =
      (∫ g, isotypicKernel σ hσ g ∂haarProb G) • v := by
  rw [locallyConvexIsotypicProjector_apply, locallyConvexIntegratedOperator_apply,
    ← ContinuousMap.compactIntegral_smul_const]
  exact congrArg (ContinuousMap.compactIntegral _)
    (ContinuousMap.ext fun g ↦ by simp [trivial_apply])

/-- **The trivial isotypic projector of the trivial representation is the identity.** -/
example (v : ℕ → ℂ) :
    locallyConvexIsotypicProjector (trivial ℂ G (ℕ → ℂ)) (continuous_apply_prod_trivial ℂ G _)
      (trivial ℂ G ℂ) (continuous_trivial ℂ G ℂ) v = v := by
  rw [locallyConvexIsotypicProjector_trivial_apply]
  have hk : ∀ g, isotypicKernel (trivial ℂ G ℂ) (continuous_trivial ℂ G ℂ) g = 1 := by
    intro g
    simp [isotypicKernel_apply]
  simp [hk]

/-- **Isotypic projectors of representations without invariants vanish on the trivial
representation**: for `σ` with no nonzero invariant vector, such as a nontrivial irreducible
representation, `∫ χ_σ = dim σ^G = 0`. -/
example {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (σ : ContRepresentation ℂ G W) (hσ : Continuous σ) (h : σ.invariants = ⊥) (v : ℕ → ℂ) :
    locallyConvexIsotypicProjector (trivial ℂ G (ℕ → ℂ)) (continuous_apply_prod_trivial ℂ G _)
      σ hσ v = 0 := by
  rw [locallyConvexIsotypicProjector_trivial_apply]
  have hχ := (integral_character_eq_zero_iff σ hσ).2 h
  simp only [isotypicKernel_apply]
  rw [integral_const_mul]
  simp only [character_apply] at hχ
  simp [integral_conj, hχ]

end TauCeti.LocallyConvexIsotypicChecks
