/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tangent spaces of closed subgroups in a linear representation

Use the algebra of the representation as the common ambient space.
Tangent vectors are exactly the generators of exponential lines in the
subgroup.
-/

@[expose] public section

open Set Module Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R]

/-- The tangent space at the identity of a subgroup in a linear representation. -/
noncomputable abbrev linearTangent (ρ : G →* Rˣ) (H : Subgroup G) : Submodule ℝ R :=
  (H.map ρ).linearLieSubalgebra.toSubmodule

variable {ρ : G →* Rˣ} {H K : Subgroup G} {z : R}

/-- Inclusion of subgroups gives inclusion of tangent spaces. -/
theorem linearTangent_mono (ρ : G →* Rˣ) (h : H ≤ K) :
    linearTangent ρ H ≤ linearTangent ρ K :=
  Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono h)

variable [TopologicalSpace G] (hρ : IsClosedEmbedding ρ)

include hρ

/-- A vector is tangent to a closed subgroup if and only if the whole
exponential line belongs to the image of the subgroup. -/
theorem mem_linearTangent_iff (hH : IsClosed (H : Set G)) :
    z ∈ linearTangent ρ H ↔ ∀ t : ℝ, TauCeti.expUnit (t • z) ∈ H.map ρ :=
  (Subgroup.mem_linearLieSubalgebra_iff (hρ.isClosedMap _ hH)).trans
    Subgroup.mem_linearLieAlgebra_iff

end Subgroup
