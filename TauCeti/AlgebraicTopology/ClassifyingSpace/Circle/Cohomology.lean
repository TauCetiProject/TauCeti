/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Aspherical.Pairing
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane

/-!
# The sign of the cohomology comparison on the circle

On the circle of positive period `p`, the integral angular class evaluates to one on the
positive circuit. Under the comparison with group cohomology using winding number, the
corresponding character of the integers takes one to minus one. This holds for any CW
structure on the circle, for instance `TauCeti.addCircleCWComplex p`.
-/

public section

namespace AddCircle

-- Use the same linear structure as in the definition of the integral angular class.
attribute [local instance 1100] ModuleCat.instLinear

/-- The angular class corresponds to the character `n ↦ -n` under the comparison with
group cohomology for the winding number identification of the fundamental group. -/
@[simp]
theorem H1IsoOfIsTrivial_singularCohomologyIsoGroupCohomology_hom_angularClass
    (p : ℝ) [Fact (0 < p)] [Topology.CWComplex (Set.univ : Set (AddCircle p))] (n : ℤ) :
    (groupCohomology.H1IsoOfIsTrivial (Rep.trivial ℤ (Multiplicative ℤ) ℤ)).hom
        (((isAspherical p 0).singularCohomologyIsoGroupCohomology
          (fundamentalGroupMulEquivZero p (Fact.out : 0 < p).ne') ℤ ℤ 1).hom (angularClass p))
        (Additive.ofMul (Multiplicative.ofAdd n)) = -n := by
  have h := (isAspherical p 0).H1IsoOfIsTrivial_singularCohomologyIsoGroupCohomology_hom
    (fundamentalGroupMulEquivZero p (Fact.out : 0 < p).ne') ℤ ℤ (angularClass p) (zsmulLoop p 0 n)
  rw [fundamentalGroupMulEquivZero_fromPath_zsmulLoop,
    H₁AddEquivHomology_loopClass_zsmulLoop] at h
  refine h.trans (congrArg Neg.neg ?_)
  exact (singularKronecker_angularClass p _).trans (by
    rw [map_zsmul, firstHomologyAddEquiv_fundamentalClass, smul_eq_mul, mul_one])

end AddCircle
