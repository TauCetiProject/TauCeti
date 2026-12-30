/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.QuasiFiniteSubscheme
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Closed points on curves as effective Cartier divisors

On a locally Noetherian scheme with factorial local domains, the reduced closure of a point of
codimension one is effective Cartier. In particular a closed point of any ambient scheme
pulls back to an effective Cartier divisor on an embedded regular irreducible curve. It is
the empty divisor if the curve misses the point.

On a scheme locally of finite presentation over a field, possibly singular, reducible, not proper or
of mixed dimension, a closed point at which it is smooth of dimension one is effective Cartier
(`AlgebraicGeometry.Scheme.isEffectiveCartier_ker_fromSpecResidueField_of_mem_smoothLocusOfDim`).
Conversely, on any scheme of dimension at most one, a point whose ideal is invertible is closed
(`AlgebraicGeometry.Scheme.isClosed_singleton_of_isEffectiveCartier_ker_fromSpecResidueField`).

Adapted from [QPainleve, EffectiveCartierDivisor/ClosedImmersion](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/ClosedImmersion.lean)
(Apache-2.0), except for these last two results.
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

/-- On a scheme of dimension at most one, a point whose ideal is invertible is closed. -/
theorem isClosed_singleton_of_isEffectiveCartier_ker_fromSpecResidueField {X : Scheme.{u}}
    (hX : topologicalKrullDim X ≤ 1) {x : X}
    (hI : (X.fromSpecResidueField x).ker.IsEffectiveCartier) : IsClosed ({x} : Set X) :=
  hI.isClosed_singleton_of_mem_support hX ((X.fromSpecResidueField x).range_subset_ker_support
    (by rw [range_fromSpecResidueField]; exact Set.mem_singleton x))

/-- **A smooth closed point of dimension one is an effective Cartier divisor**, with its reduced
structure, on a scheme locally of finite presentation over a field. -/
theorem isEffectiveCartier_ker_fromSpecResidueField_of_mem_smoothLocusOfDim
    {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of K))] {x : X}
    (hx : IsClosed ({x} : Set X)) (hxs : x ∈ smoothLocusOfDim K X 1) :
    (X.fromSpecResidueField x).ker.IsEffectiveCartier := by
  have hsupp := support_ker_fromSpecResidueField_of_isClosed hx
  exact IdealSheafData.isEffectiveCartier_of_finite_support_of_subset_smoothLocusOfDim (k := K)
    (hsupp ▸ Set.finite_singleton x) (hsupp ▸ Set.singleton_subset_iff.mpr hxs)

/-- The same on a scheme of pure relative dimension one, at a closed point of the smooth locus. -/
theorem isEffectiveCartier_ker_fromSpecResidueField_of_mem_smoothLocus
    {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of K))]
    [PureRelativeDimension 1 (X ↘ Spec (.of K))] {x : X}
    (hx : IsClosed ({x} : Set X)) (hxs : x ∈ (X ↘ Spec (.of K)).smoothLocus) :
    (X.fromSpecResidueField x).ker.IsEffectiveCartier :=
  X.isEffectiveCartier_ker_fromSpecResidueField_of_mem_smoothLocusOfDim hx
    ((smoothOfRelativeDimension_iff_le_smoothLocusOfDim (R := K)).mp (inferInstanceAs
      (SmoothOfRelativeDimension 1 ((X ↘ Spec (.of K)).smoothLocus.ι ≫ X ↘ Spec (.of K)))) hxs)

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
