/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.Node.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.SpecialFiber.Normal
import TauCeti.RingTheory.Node.BaseChange
import TauCeti.RingTheory.Node.Reduced
import TauCeti.RingTheory.Smooth.Regular

/-!
# Normality of the smoothings of a node

Let `R` be a discrete valuation ring and `a ∈ R` nonzero. The surface `xy = a` over `R`, the
spectrum of `TauCeti.NodeAlgebra R a`, is normal, by the criterion
`TauCeti.isNormalScheme_of_isNormalScheme_genericFiber_of_isReduced_specialFiber`: it is flat over
`R`, its generic fibre `xy = a` over the fraction field is smooth, and its special fibre `xy = ā`
over the residue field is reduced. When `a` is not a unit the special fibre is the node `xy = 0`,
which is not normal.

For a uniformizer `π` the ring `R[x, y] ⧸ (xy - πⁿ)` is thus normal for every `n`, although for
`n ≥ 2` it is not regular at the origin. Such rings arise from the case `n = 1` by base change to a
ramified extension of discrete valuation rings, which turns `π` into a power of a uniformizer times
a unit.

## Main results

* `TauCeti.NodeAlgebra.isNormalScheme_spec`: over a discrete valuation ring, the surface `xy = a` is
  normal for `a ≠ 0`.

## References

* [Stacks Project, Example 55.14.1](https://stacks.math.columbia.edu/tag/0CDC), the local model
  `xy = πⁿ` of a node over a discrete valuation ring.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace TauCeti.NodeAlgebra

/-- The base change to `S` of the surface `xy = a` over `R` is the surface `xy = a` over `S`. -/
private noncomputable def genericFiberIso {R : Type u} (S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (a : R) :
    (genericFiber R S (Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a))))).left ≅
      Spec (.of (NodeAlgebra S (algebraMap R S a))) :=
  pullbackSpecIso R (NodeAlgebra R a) S ≪≫
    Scheme.Spec.mapIso ((Algebra.TensorProduct.comm R (NodeAlgebra R a) S).toRingEquiv.trans
      (baseChange a).toRingEquiv).toCommRingCatIso.symm.op

/-- **The smoothings of a node are normal.** Over a discrete valuation ring `R`, the surface
`xy = a` is normal for every nonzero `a ∈ R`. -/
theorem isNormalScheme_spec {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {a : R} (ha : a ≠ 0) : IsNormalScheme (Spec (.of (NodeAlgebra R a))) := by
  let K := FractionRing R
  let k := IsLocalRing.ResidueField R
  let f := Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)))
  have : IsNoetherianRing (NodeAlgebra R a) := Algebra.FiniteType.isNoetherianRing R _
  -- The generic fibre `xy = a` over `K` is smooth, hence regular.
  have : Algebra.IsStandardSmooth K (NodeAlgebra K (algebraMap R K a)) :=
    (isStandardSmoothOfRelativeDimension_of_isUnit _
      (isUnit_iff_ne_zero.mpr (by simpa using ha))).isStandardSmooth
  have : IsRegularRing (NodeAlgebra K (algebraMap R K a)) :=
    TauCeti.IsRegularRing.of_smooth (R := K)
  have : IsRegular (Spec (.of (NodeAlgebra K (algebraMap R K a)))) :=
    (isRegular_Spec_iff _).mpr this
  have : IsNormalScheme (genericFiber R K f).left := .of_isOpenImmersion (genericFiberIso K a).hom
  -- The special fibre `xy = a` over the residue field is reduced.
  have : IsReduced (specialFiber R f).left :=
    isReduced_of_isOpenImmersion (genericFiberIso k a).hom
  exact isNormalScheme_of_isNormalScheme_genericFiber_of_isReduced_specialFiber f K

end TauCeti.NodeAlgebra
