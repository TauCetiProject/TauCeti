/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Finite-dimensional models of `G`-finite vectors

Let `π` be a representation of a topological monoid `G` on a Hausdorff topological vector space `E`
over a complete nontrivially normed field `k`, with continuous orbits `g ↦ π g v`. A `G`-finite
vector `v` of `π` lies in a finite-dimensional invariant subspace `S`. Choosing a basis identifies
`S` with `Fin n → k`, with the sup norm, and transports the restriction of `π` to a representation
`ρ` of `G` on `Fin n → k`, continuous in the operator norm since its orbits are continuous and the
space is finite-dimensional. The inclusion of `S` then becomes a continuous linear map
`T : (Fin n → k) →L[k] E` intertwining `ρ` with `π` that hits `v`
(`ContRepresentation.exists_model_of_isGFinite`).

This reduces statements about `G`-finite vectors of a representation on a general space, for
instance on a locally convex space with no norm, to statements about finite-dimensional normed
continuous representations, along an intertwiner.

## Main statements

* `ContRepresentation.exists_model_of_isGFinite`: every `G`-finite vector is the image `T x` of a
  vector of a continuous representation on `Fin n → k` along a continuous intertwiner `T`.
-/

public section

namespace ContRepresentation

variable {k G E : Type*} [NontriviallyNormedField k] [CompleteSpace k] [Monoid G]
  [TopologicalSpace G] [AddCommGroup E] [Module k E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul k E] [T2Space E]

/-- **A `G`-finite vector comes from a finite-dimensional normed model.** For a representation `π`
with continuous orbits and a `G`-finite vector `v`, there is a continuous representation `ρ` on
`Fin n → k`, with the sup norm, and a continuous linear map `T` intertwining `ρ` with `π` such that
`v = T x` for some `x`. -/
theorem exists_model_of_isGFinite (π : ContRepresentation k G E)
    (hπ : ∀ v, Continuous fun g ↦ π g v) {v : E} (hv : π.toRepresentation.IsGFinite v) :
    ∃ (n : ℕ) (ρ : ContRepresentation k G (Fin n → k)) (_ : Continuous ρ)
      (T : (Fin n → k) →L[k] E), (∀ g x, T (ρ g x) = π g (T x)) ∧ ∃ x, T x = v := by
  obtain ⟨W, _, hvW⟩ := (π.toRepresentation.isGFinite_iff_exists_subrepresentation v).1 hv
  set S := W.toSubmodule
  have hS : ∀ g, ∀ u ∈ S, π g u ∈ S := fun g _ hu ↦ W.apply_mem_toSubmodule g hu
  let e : S ≃L[k] (Fin (Module.finrank k S) → k) :=
    (Module.finBasis k S).equivFun.toContinuousLinearEquiv
  -- The restriction of `π` to `S`, transported along `e`.
  let ρ : ContRepresentation k G (Fin (Module.finrank k S) → k) :=
    .ofMonoidHom ((e.conjContinuousAlgEquiv.toAlgEquiv.toRingEquiv.toMonoidHom).comp
      (π.subrepresentation S hS).toMonoidHom)
  have hρ : ∀ g x, ρ g x = e (π.subrepresentation S hS g (e.symm x)) := fun _ _ ↦ by
    simp [ρ, ← ContRepresentation.toMonoidHom_apply]
  let T : (Fin (Module.finrank k S) → k) →L[k] E := S.subtypeL.comp (e.symm : _ →L[k] S)
  have hT : ∀ g x, T (ρ g x) = π g (T x) := fun g x ↦ by
    simp [T, hρ]
  refine ⟨_, ρ, continuous_clm_apply.2 fun x ↦ ?_, T, hT, e ⟨v, hvW⟩, by simp [T]⟩
  simp only [hρ]
  exact e.continuous.comp (continuous_subrepresentation_apply hπ _)

end ContRepresentation
