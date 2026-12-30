/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AntilinearAverage
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# The antilinear average for an almost complex structure

For an almost complex structure `J` on a real topological vector space, the average
`(B + J B J) / 2` of a continuous endomorphism `B` (`ContinuousLinearMap.antilinearAverage`) is a
variation of `J`, that is, it anticommutes with `J`. If `B` is moreover skew for a symplectic form
`ω` that `J` preserves, the average is a compatible variation. The results apply to a normed space
and to a tangent space of a manifold.

## Main results

* `ContinuousLinearMap.antilinearAverage_mem_tangentSpace` and
  `ContinuousLinearMap.antilinearAverage_eq_self`: the average for `J` is a projection onto the
  endomorphisms that anticommute with `J`.
* `TauCeti.SymplecticForm.Invariant.antilinearAverage_mem_compatibleTangentSpace`: the average of a
  skew endomorphism is a compatible variation.
-/

public section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℝ V] {J : TauCeti.AlmostComplexStructure V} {A : V →L[ℝ] V}

namespace ContinuousLinearMap

open TauCeti

/-- The average of an endomorphism with respect to a complex structure anticommutes with this
structure. -/
theorem antilinearAverage_mem_tangentSpace (hA : A.toLinearMap = J.toLinearMap) (B : V →L[ℝ] V) :
    (antilinearAverage A B).toLinearMap ∈ J.tangentSpace := by
  rw [J.tangentSpace_eq_complexAntilinearMaps, mem_complexAntilinearMaps,
    toLinearMap_antilinearAverage, hA]
  exact isComplexAntilinear_complexAntilinearPart J.square_neg J.square_neg _

/-- An endomorphism that anticommutes with a complex structure is its own average. -/
theorem antilinearAverage_eq_self (hA : A.toLinearMap = J.toLinearMap) {B : V →L[ℝ] V}
    (hB : B.toLinearMap ∈ J.tangentSpace) :
    antilinearAverage A B = B := by
  rw [J.tangentSpace_eq_complexAntilinearMaps, mem_complexAntilinearMaps] at hB
  refine coe_injective ?_
  rw [toLinearMap_antilinearAverage, hA]
  exact hB.complexAntilinearPart_eq J.square_neg

end ContinuousLinearMap

namespace TauCeti.SymplecticForm

/-- The average of a skew endomorphism with respect to a structure preserving `ω` is a compatible
variation of this structure. -/
theorem Invariant.antilinearAverage_mem_compatibleTangentSpace {ω : SymplecticForm V}
    (h : ω.Invariant J) (hA : A.toLinearMap = J.toLinearMap) {B : V →L[ℝ] V}
    (hB : ∀ v w, ω (B v) w + ω v (B w) = 0) :
    (A.antilinearAverage B).toLinearMap ∈ ω.compatibleTangentSpace J := by
  have := Submodule.smul_mem _ (2⁻¹ : ℝ) (h.add_mul_mul_mem_compatibleTangentSpace_of_skew
    (Y := B.toLinearMap) hB)
  simpa only [ContinuousLinearMap.antilinearAverage_def, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_mul, hA] using this

end TauCeti.SymplecticForm
