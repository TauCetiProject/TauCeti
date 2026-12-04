/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.LocallyConvex.IsotypicProjector.Basic
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Banach

/-!
# Isotypic projectors on Banach representations of compact groups

Let `π` be a representation of a compact group `G` on a Banach space `V` over `ℝ` or `ℂ` whose
action `(g, v) ↦ π g v` is jointly continuous; a strongly continuous representation has this
property (`ContRepresentation.continuous_apply_prod`). For a finite-dimensional
continuous representation `σ`, the isotypic projector
`e_σ = ContRepresentation.locallyConvexIsotypicProjector π hπ σ hσ` and its algebraic properties
(idempotence, orthogonality, `G`-finiteness of its outputs, and the decomposition of the
`G`-finite vectors into isotypic parts) are proved in the locally convex setting. This file records
the facts that use the norm: the Bochner integral formula for `e_σ`, its agreement with the
isotypic projector `ContRepresentation.isotypicProjector` of an operator-norm continuous
representation, and its restriction to finite-dimensional subrepresentations.

## Main results

* `ContRepresentation.locallyConvexIsotypicProjector_apply_eq_integral`: `e_σ v` is the Bochner
  integral `∫ g, dim(σ) conj(χ_σ g) • π g v`.
* `ContRepresentation.locallyConvexIsotypicProjector_eq_isotypicProjector`: on an operator-norm
  continuous representation, for instance a finite-dimensional one, `e_σ` is `isotypicProjector`.
* `ContRepresentation.locallyConvexIsotypicProjector_apply_of_mem`: on a finite-dimensional
  subrepresentation `e_σ` is the isotypic projector of the restricted representation.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter III.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §4.1.
-/

public section

noncomputable section

open MeasureTheory TauCeti

namespace ContRepresentation

variable {k G V : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace k V] [NormedSpace ℝ V] [CompleteSpace V]
  (π : ContRepresentation k G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace k W] [FiniteDimensional k W]

/-- On a Banach space, `e_σ v` is the Bochner integral `∫ g, dim(σ) conj(χ_σ g) • π g v`. -/
theorem locallyConvexIsotypicProjector_apply_eq_integral (σ : ContRepresentation k G W)
    (hσ : Continuous σ) (v : V) :
    locallyConvexIsotypicProjector π hπ σ hσ v =
      ∫ g, isotypicKernel σ hσ g • π g v ∂haarProb G := by
  rw [locallyConvexIsotypicProjector_apply, locallyConvexIntegratedOperator_apply_eq_integral]

/-- On a representation continuous in the operator norm, for instance a finite-dimensional
continuous one, `e_σ` is the isotypic projector `isotypicProjector`. -/
theorem locallyConvexIsotypicProjector_eq_isotypicProjector (hπ' : Continuous π)
    (σ : ContRepresentation k G W) (hσ : Continuous σ) :
    locallyConvexIsotypicProjector π hπ σ hσ = isotypicProjector π hπ' σ hσ := by
  ext v
  exact (locallyConvexIsotypicProjector_apply_eq_integral π hπ σ hσ v).trans
    (isotypicProjector_apply π hπ' σ hσ v).symm

/-- On a finite-dimensional subrepresentation, for instance the span of the orbit of a `G`-finite
vector, `e_σ` is the finite-dimensional isotypic projector of the restricted representation. -/
theorem locallyConvexIsotypicProjector_apply_of_mem (σ : ContRepresentation k G W)
    (hσ : Continuous σ) (S : Subrepresentation π.toRepresentation)
    [FiniteDimensional k S.toSubmodule] {v : V} (hv : v ∈ S.toSubmodule) :
    locallyConvexIsotypicProjector π hπ σ hσ v =
      (isotypicProjector (π.subrepresentation S.toSubmodule
          fun g _ hu ↦ S.apply_mem_toSubmodule g hu)
        (continuous_subrepresentation_of_finiteDimensional
          (continuous_apply_of_continuous_apply_prod hπ)) σ hσ ⟨v, hv⟩ : V) :=
  locallyConvexIsotypicProjector_apply_eq_apply_isotypicProjector π hπ _
    (continuous_subrepresentation_of_finiteDimensional
      (continuous_apply_of_continuous_apply_prod hπ))
    S.toSubmodule.subtypeL (fun g x ↦ coe_subrepresentation_apply g x) σ hσ ⟨v, hv⟩

end ContRepresentation
