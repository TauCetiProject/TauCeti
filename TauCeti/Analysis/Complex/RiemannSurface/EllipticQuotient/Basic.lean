/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Fiber
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Quotient geometry of the multiplicative elliptic curve

The quotient of the complex units by a discrete cyclic subgroup is covered by the complex units.
Inverting the generator gives a canonical biholomorphism of the two quotients.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.RiemannSurface.EllipticQuotient

variable (q : ℂˣ) [DiscreteTopology (Subgroup.zpowers q)]

/-- The quotient projection `ℂˣ → ℂˣ ⧸ Subgroup.zpowers q` is a quotient covering map. -/
theorem isQuotientCoveringMap_quotientMk :
    IsQuotientCoveringMap (QuotientGroup.mk (s := Subgroup.zpowers q)) (Subgroup.zpowers q) :=
  Subgroup.isQuotientCoveringMap_of_comm _ (isDiscrete_iff_discreteTopology.mpr inferInstance)

/-- Canonical biholomorphism `ℂˣ ⧸ Subgroup.zpowers q⁻¹ ≃ₘ^ω ℂˣ ⧸ Subgroup.zpowers q`. -/
noncomputable def quotientZPowersInvDiffeomorph :
    (ℂˣ ⧸ Subgroup.zpowers q⁻¹) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (ℂˣ ⧸ Subgroup.zpowers q) :=
  IsLocalDiffeomorph.diffeomorphOfSameFibers QuotientGroup.mk_surjective
    (fun a b ↦ by rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.zpowers_inv])
    QuotientGroup.mk_surjective (Subgroup.zpowers q⁻¹).isLocalDiffeomorph_quotientMk
    (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk

@[simp] theorem quotientZPowersInvDiffeomorph_mk (z : ℂˣ) :
    quotientZPowersInvDiffeomorph q (QuotientGroup.mk z) = QuotientGroup.mk z := by
  rw [quotientZPowersInvDiffeomorph, IsLocalDiffeomorph.diffeomorphOfSameFibers_apply]

end TauCeti.RiemannSurface.EllipticQuotient
