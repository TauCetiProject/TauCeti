/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.SmoothVectors.HilbertCompletion
import TauCeti.RepresentationTheory.Continuous.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hilbert completions: checks

Checks for `Representation.IsInvariantSesqForm.hilbertCompletion` and
`ContRepresentation.completion`.

* A finite-dimensional representation with an invariant positive definite form is its own Hilbert
  completion.
* For the trivial action of a profinite group on an incomplete inner product space `V`, for instance
  an infinite direct sum of lines, every vector of the completion is smooth, so the smooth vectors
  are more than `V`. The action on `V` is smooth but not admissible. So admissibility cannot be
  dropped in `ContRepresentation.equivCompletionSmoothVectors`.
-/

public section

open UniformSpace

namespace TauCeti.HilbertCompletionChecks

open LinearMap (PairingSpace)

section FiniteDimensional

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [AddCommGroup V] [Module 𝕜 V]
  [FiniteDimensional 𝕜 V] {ρ : Representation 𝕜 G V} {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜} [B.IsPosDef]

/-- A finite-dimensional representation with an invariant positive definite form is its own Hilbert
completion: the embedding into the completion is the inverse of an equivariant isometric
isomorphism. -/
example (hB : ρ.IsInvariantSesqForm B) :
    ∃ e : Completion (PairingSpace B) ≃ₗᵢ[𝕜] PairingSpace B,
      (∀ v : V, e (PairingSpace.equiv B v) = PairingSpace.equiv B v) ∧
        ∀ g x, e (hB.hilbertCompletion g x) = hB.contRepresentation g (e x) := by
  have : FiniteDimensional 𝕜 (PairingSpace B) := (PairingSpace.equiv B).finiteDimensional
  have : CompleteSpace (PairingSpace B) := FiniteDimensional.completeSpace 𝕜 _
  exact (hB.existsUnique_hilbertCompletion_equiv (PairingSpace.equiv B).toLinearMap
    (PairingSpace.equiv B).surjective.denseRange (fun v w ↦ PairingSpace.inner_def B v w)
    fun g v ↦ (hB.contRepresentation_apply_equiv g v).symm).exists

end FiniteDimensional

section Trivial

variable {G V : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [CompactSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The trivial representation on an incomplete space is not admissible. -/
example (hV : ¬ CompleteSpace V) :
    ¬ (ContRepresentation.trivial ℂ G V).toRepresentation.IsAdmissible := fun h ↦ by
  have : (ContRepresentation.trivial ℂ G V).toRepresentation.IsTrivial :=
    ⟨fun g ↦ LinearMap.ext fun v ↦ by simp [ContRepresentation.toRepresentation_apply]⟩
  have := (Representation.isAdmissible_iff_finite_of_isTrivial
    ⟨(⊤ : OpenSubgroup G), isCompact_univ⟩).1 h
  exact hV (FiniteDimensional.completeSpace ℂ V)

/-- Every vector of the completion of the trivial representation is smooth. -/
example : (ContRepresentation.trivial ℂ G V).completion.toRepresentation.smoothVectors = ⊤ := by
  rw [← ContRepresentation.eq_completion_of_apply_coe
    (σ := ContRepresentation.trivial ℂ G (Completion V)) fun _ v ↦ by simp]
  exact Representation.smoothVectors_eq_top_iff.2
    (Representation.isSmooth_of_isOpen_of_forall_apply_eq (N := ⊤) isOpen_univ fun _ _ _ ↦ by
      simp [ContRepresentation.toRepresentation_apply])

/-- The embedding of an incomplete space into its completion is not surjective. -/
example (hV : ¬ CompleteSpace V) :
    ¬ Function.Surjective (ContRepresentation.trivial ℂ G V).toCompletion := fun h ↦
  hV <| (Completion.isUniformInducing_coe V).completeSpace_congr
    (by simpa [Function.Surjective] using h) |>.2 inferInstance

end Trivial

end TauCeti.HilbertCompletionChecks
