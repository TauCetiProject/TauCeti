/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tangent spaces of closed subgroups in a linear representation

Use the algebra of the representation as the common ambient space.
For a closed subgroup and a closed embedding, tangent vectors are exactly
the generators of exponential lines in the image of the subgroup.
-/

public section

open Set Module Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R]

/-- The tangent space at the identity of a subgroup in a linear representation. -/
noncomputable def linearTangent (ρ : G →* Rˣ) (H : Subgroup G) : Submodule ℝ R :=
  (H.map ρ).linearLieSubalgebra.toSubmodule

variable {ρ : G →* Rˣ} {H K : Subgroup G} {z : R}

theorem linearTangent_def (ρ : G →* Rˣ) (H : Subgroup G) :
    linearTangent ρ H = (H.map ρ).linearLieSubalgebra.toSubmodule := (rfl)

/-- Tangent vectors are the elements of the linear Lie subalgebra of the image. -/
theorem mem_linearTangent_iff_mem_linearLieSubalgebra :
    z ∈ linearTangent ρ H ↔ z ∈ (H.map ρ).linearLieSubalgebra := by
  rw [linearTangent_def, LieSubalgebra.mem_toSubmodule]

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

open Filter NormedSpace

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

/-- Logarithms of subgroup elements near one belong to the tangent space
in the chosen representation. -/
theorem eventually_log_mem_linearTangent {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∀ᶠ u : H in 𝓝 1, log (ρ u.val).val ∈ linearTangent ρ H := by
  let f (u : H) : H.map ρ := ⟨ρ u.val, u.val, u.property, rfl⟩
  have hc : Continuous f := (hρ.continuous.comp continuous_subtypeVal).subtype_mk _
  have ht := hc.tendsto 1
  rw [show f 1 = 1 by apply Subtype.ext; simp [f]] at ht
  have hk : IsClosed (H.map ρ : Set Rˣ) := hρ.isClosedMap _ hH
  filter_upwards [ht.eventually (eventually_log_mem_linearLieAlgebra_of_isClosed hk)] with u hu
  exact mem_linearTangent_iff_mem_linearLieSubalgebra.mpr
    ((Subgroup.mem_linearLieSubalgebra_iff hk).mpr hu)

end Subgroup
