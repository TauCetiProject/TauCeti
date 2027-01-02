/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer

/-!
# Stabilizers of subspaces and base-valued points

Let `S` be a subgroup of the base-valued points of an affine group over a field. The closure of `S`
is the smallest closed subgroup containing it, and its defining ideal is
`TauCeti.HopfIdeal.vanishingIdeal S`. This closure stabilizes a subspace `W` of a representation if
and only if the points in `S` preserve `W`.

This applies to a closed subgroup `N` which is the closure of its base-valued points. If the field
is algebraically closed, the affine group is of finite type and `N` is reduced, then this holds by
`TauCeti.HopfIdeal.vanishingIdeal_quotientPointsSubgroup`.

## Main declarations

* `Submodule.stabilizerHopfIdeal_le_vanishingIdeal_iff`: the closure of `S` lies in the stabilizer
  of `W` if and only if the points in `S` preserve `W`.
* `Submodule.stabilizerHopfIdeal_span_singleton_le_vanishingIdeal_iff`: the same for the line
  through a vector.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 4.5.
-/

public section

open TauCeti

namespace Submodule

variable {k H M : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

/-- The closure of a subgroup `S` of the base-valued points of an affine group over a field lies in
the stabilizer of a subspace `W` of a representation if and only if the points in `S` preserve `W`.
The first inequality is reversed because it compares defining ideals. -/
theorem stabilizerHopfIdeal_le_vanishingIdeal_iff (W : Submodule k M)
    (S : Subgroup (WithConv (H →ₐ[k] k))) :
    W.stabilizerHopfIdeal H ≤ HopfIdeal.vanishingIdeal S ↔
      ∀ g ∈ S, ∀ w ∈ W, Comodule.basePointsRepresentation M g w ∈ W := by
  refine (HopfIdeal.le_vanishingIdeal_iff S _).trans ⟨fun h g hg w hw ↦ ?_, fun h g hg ↦
    (mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff W g).mpr ?_⟩
  · rw [← (mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff W g).mp (h hg)]
    exact mem_map_of_mem hw
  · refine le_antisymm (map_le_iff_le_comap.mpr fun w hw ↦ mem_comap.mpr (h g hg w hw)) fun w hw ↦
      ⟨_, h g⁻¹ (inv_mem hg) w hw, Representation.self_inv_apply _ g w⟩

/-- The closure of a subgroup `S` of the base-valued points of an affine group over a field lies in
the stabilizer of the line through a vector `m` of a representation if and only if the points in `S`
move `m` to multiples of `m`. The first inequality is reversed because it compares defining
ideals. -/
theorem stabilizerHopfIdeal_span_singleton_le_vanishingIdeal_iff (m : M)
    (S : Subgroup (WithConv (H →ₐ[k] k))) :
    (k ∙ m).stabilizerHopfIdeal H ≤ HopfIdeal.vanishingIdeal S ↔
      ∀ g ∈ S, Comodule.basePointsRepresentation M g m ∈ k ∙ m := by
  rw [stabilizerHopfIdeal_le_vanishingIdeal_iff]
  -- By definition `W ≤ W.comap f` says that `f` maps every element of `W` to an element of `W`, and
  -- `m ∈ W.comap f` says that `f m ∈ W`.
  exact forall₂_congr fun g _ ↦ span_singleton_le_iff_mem m
    ((k ∙ m).comap (Comodule.basePointsRepresentation M g))

end Submodule
