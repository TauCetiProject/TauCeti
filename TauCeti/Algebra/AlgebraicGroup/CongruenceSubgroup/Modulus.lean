/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.ProP
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# The modulus of conjugation on the rational points of a closed subgroup

Let `G` be an affine group of finite type over a nonarchimedean local field `F` of residue
characteristic `p`, and let `N` be a closed subgroup, for instance the unipotent radical of a
parabolic subgroup `P`. The group `N(F)` has a compact open pro-`p` subgroup. Hence the modulus of
conjugation on `N(F)` by an element of `G(F)` that normalizes `N(F)` is an integral power of `p`.
In particular the modulus character of `P(F)` takes values in the powers of `p`. No hypothesis on
the characteristic of `F` or on the smoothness of `N` is needed.

## Main results

* `TauCeti.HopfIdeal.exists_conjModulus_quotientPointsSubgroup_apply_eq_zpow`: the conjugation
  modulus on `N(F)` takes values in the powers of `p`.
* `TauCeti.HopfIdeal.exists_conjModulus_unipotentRadicalPoints_apply_eq_zpow`: the special case of
  the unipotent radical of a closed subgroup `P` and an element of `P(F)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open CategoryTheory
open scoped ValuativeRel TauCeti.PointTopology

namespace TauCeti.HopfIdeal

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (p : ℕ) [CharP 𝓀[F] p]

/-- **The modulus of conjugation is a power of the residue characteristic.** Let `N` be a closed
subgroup of an affine group `G` of finite type over a nonarchimedean local field `F` of residue
characteristic `p`. For every element of `G(F)` that normalizes `N(F)`, the modulus of conjugation
on `N(F)` is an integral power of `p`. -/
theorem exists_conjModulus_quotientPointsSubgroup_apply_eq_zpow
    {H : _root_.CommHopfAlgCat.{v} F} [Algebra.FiniteType F H] (I : HopfIdeal F H)
    (m : Subgroup.normalizer (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of F F) :
      Set (WithConv (H →ₐ[F] F)))) :
    ∃ k : ℤ, (CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of F F)).conjModulus m =
      (p : ℚ≥0) ^ k := by
  obtain ⟨J, hJc, hJ⟩ := HopfAlgebra.exists_openSubgroup_isCompact_isProP_of_field (E := F) H p
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[F] p⟩
  have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.mp hJc
  refine Subgroup.exists_conjModulus_apply_eq_zpow_of_isProP m
    (U := J.toSubgroup ⊓ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of F F))
    inf_le_right ?_ (hJc.inter_right (PointTopology.isClosed_quotientPointsSubgroup F H I)) ?_
  · rw [Subgroup.inf_subgroupOf_right]
    exact J.isOpen.preimage continuous_subtypeVal
  · exact (Subgroup.isProP_subgroupOf_iff inf_le_left).mp (IsProP.subgroup (G := J.toSubgroup) hJ _)

/-- **The modulus character of a closed subgroup takes values in the powers of the residue
characteristic.** Let `P` be a closed subgroup of an affine group of finite type over a
nonarchimedean local field `F` of residue characteristic `p`, for instance a parabolic subgroup. The
modulus of conjugation by an element of `P(F)` on the rational points of the unipotent radical of
`P` is an integral power of `p`. -/
theorem exists_conjModulus_unipotentRadicalPoints_apply_eq_zpow
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} (P : HopfIdeal F G)
    (g : CommHopfAlgCat.quotientPointsSubgroup G.obj P (CommAlgCat.of F F)) :
    ∃ k : ℤ, P.unipotentRadicalPoints.conjModulus (Subgroup.inclusion
      P.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints g) = (p : ℚ≥0) ^ k :=
  exists_conjModulus_quotientPointsSubgroup_apply_eq_zpow p P.unipotentRadical _

end TauCeti.HopfIdeal
