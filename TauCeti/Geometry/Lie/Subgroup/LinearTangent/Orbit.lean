/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Basic
public import TauCeti.Topology.Algebra.MulAction.Orbit.Inclusion
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Subgroup equality from orbit inclusion and tangent dimension

Under a countability condition on the point stabilizer, orbit inclusion gives
subgroup inclusion. Equal dimensions then imply equality of connected closed subgroups.
-/

public section

open Module Subgroup Topology

variable {G R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] {ρ : G →* Rˣ}
  {H K : Subgroup G} (hρ : IsClosedEmbedding ρ)

include hρ in
/-- Suppose the stabilizer of `x` is countable and `H` and `K` are closed connected
subgroups. If the `H`-orbit of `x` lies in its `K`-orbit and the tangent space of `K`
has dimension at most that of `H`, then `H = K`. -/
theorem Topology.IsClosedEmbedding.eq_of_orbit_subset_of_finrank_le
    {X : Type*} [MulAction G X] {x : X}
    [Countable (MulAction.stabilizer G x)]
    (hH : IsClosed (H : Set G)) [ConnectedSpace H]
    (hK : IsClosed (K : Set G)) [ConnectedSpace K]
    (h : MulAction.orbit H x ⊆ MulAction.orbit K x)
    (hd : finrank ℝ (linearTangent ρ K) ≤ finrank ℝ (linearTangent ρ H)) : H = K := by
  have : ProperSpace R := FiniteDimensional.proper_real R
  have : LocallyCompactSpace G := hρ.locallyCompactSpace
  have : T2Space G := hρ.isEmbedding.t2Space
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact hρ.eq_of_le_of_finrank_linearTangent_le hK (le_of_orbit_subset H hK h) hd
