/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Closed points on regular curves as effective Cartier divisors

On a locally Noetherian scheme with factorial local domains, the reduced closure of a point of
codimension one is effective Cartier. In particular a closed point of any ambient scheme
pulls back to an effective Cartier divisor on an embedded regular irreducible curve. It is
the empty divisor if the curve misses the point.

Adapted from [QPainleve, EffectiveCartierDivisor/ClosedImmersion](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/ClosedImmersion.lean)
(Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

/-- The residue-field ideal of a codimension-one point on a locally Noetherian scheme
with factorial local domains is effective Cartier. -/
theorem isEffectiveCartier_ker_fromSpecResidueField_of_coheight_eq_one
    {X : Scheme.{u}} [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] {p : X}
    (hp : Order.coheight p = 1) : (X.fromSpecResidueField p).ker.IsEffectiveCartier := by
  rw [ker_fromSpecResidueField_eq_vanishingIdeal]
  exact IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton hp

/-- A closed point on a one-dimensional regular irreducible scheme is an effective
Cartier divisor with its reduced structure. -/
theorem isEffectiveCartier_ker_fromSpecResidueField_of_topologicalKrullDim_eq_one
    {X : Scheme.{u}} [IrreducibleSpace X] [IsRegular X]
    (hX : topologicalKrullDim X = 1) {p : X} (hp : IsClosed ({p} : Set X)) :
    (X.fromSpecResidueField p).ker.IsEffectiveCartier := by
  have hp' : p ≠ genericPoint X := by
    intro he
    have hset : ({p} : Set X) = Set.univ :=
      hp.closure_eq.symm.trans (he ▸ genericPoint_closure X)
    have hsub : Subsingleton X := Set.subsingleton_univ_iff.mp
      (hset ▸ Set.subsingleton_singleton)
    exact zero_ne_one
      ((topologicalKrullDim_eq_zero_iff_subsingleton.mpr hsub).symm.trans hX)
  exact isEffectiveCartier_ker_fromSpecResidueField_of_coheight_eq_one
    ((TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hX.le).mpr hp')

/-- The reduced ideal of an ambient closed point restricts to an effective Cartier divisor
on an embedded one-dimensional regular irreducible scheme. -/
theorem Hom.isEffectiveCartier_comap_ker_fromSpecResidueField
    {C X : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IrreducibleSpace C] [IsRegular C]
    (hC : topologicalKrullDim C = 1) {p : X} (hp : IsClosed ({p} : Set X)) :
    ((X.fromSpecResidueField p).ker.comap i).IsEffectiveCartier := by
  by_cases h : p ∈ Set.range i
  · obtain ⟨q, rfl⟩ := h
    rw [i.comap_ker_fromSpecResidueField_apply]
    exact C.isEffectiveCartier_ker_fromSpecResidueField_of_topologicalKrullDim_eq_one hC
      (preimage_closedPoints_subset i.isClosedEmbedding.injective i.continuous hp)
  · rw [(i.comap_ker_fromSpecResidueField_eq_top_iff hp).mpr h]
    exact IdealSheafData.isEffectiveCartier_top C

end AlgebraicGeometry.Scheme
