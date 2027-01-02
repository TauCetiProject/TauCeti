/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AntilinearPart
public import TauCeti.Geometry.Symplectic.SkewEndomorphism

/-!
# The antilinear part for an almost complex structure

For an almost complex structure `J` on a real topological vector space, the antilinear part
`(B + J B J) / 2` of a continuous endomorphism `B` (`ContinuousLinearMap.antilinearPart`) is a
variation of `J`, that is, it anticommutes with `J`. If `B` is moreover skew for a symplectic form
`ω` that `J` preserves, the antilinear part is a compatible variation. The results apply to a normed
space and to a tangent space of a manifold.

## Main results

* `ContinuousLinearMap.antilinearPart_mem_tangentSpace` and
  `ContinuousLinearMap.antilinearPart_eq_self`: the antilinear part for `J` is a projection onto the
  endomorphisms that anticommute with `J`.
* `TauCeti.SymplecticForm.Invariant.antilinearPart_mem_compatibleTangentSpace`: the antilinear part
  of a skew endomorphism is a compatible variation.
-/

public section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℝ V] {J : TauCeti.AlmostComplexStructure V} {A : V →L[ℝ] V}

namespace ContinuousLinearMap

open TauCeti

/-- The antilinear part of an endomorphism with respect to a complex structure anticommutes with
this structure. -/
theorem antilinearPart_mem_tangentSpace (hA : A.toLinearMap = J.toLinearMap) (B : V →L[ℝ] V) :
    (antilinearPart A A B).toLinearMap ∈ J.tangentSpace := by
  rw [J.tangentSpace_eq_complexAntilinearMaps, mem_complexAntilinearMaps,
    toLinearMap_antilinearPart, hA]
  exact isComplexAntilinear_complexAntilinearPart J.square_neg J.square_neg _

/-- An endomorphism that anticommutes with a complex structure is its own antilinear part. -/
theorem antilinearPart_eq_self (hA : A.toLinearMap = J.toLinearMap) {B : V →L[ℝ] V}
    (hB : B.toLinearMap ∈ J.tangentSpace) :
    antilinearPart A A B = B := by
  rw [J.tangentSpace_eq_complexAntilinearMaps, mem_complexAntilinearMaps] at hB
  refine coe_injective ?_
  rw [toLinearMap_antilinearPart, hA]
  exact hB.complexAntilinearPart_eq J.square_neg

end ContinuousLinearMap

namespace TauCeti.SymplecticForm

/-- The antilinear part of a skew endomorphism with respect to a structure preserving `ω` is a
compatible variation of this structure. -/
theorem Invariant.antilinearPart_mem_compatibleTangentSpace {ω : SymplecticForm V}
    (h : ω.Invariant J) (hA : A.toLinearMap = J.toLinearMap) {B : V →L[ℝ] V}
    (hB : B ∈ ω.skewEndomorphisms) :
    (A.antilinearPart A B).toLinearMap ∈ ω.compatibleTangentSpace J := by
  have := Submodule.smul_mem _ (2⁻¹ : ℝ) (h.add_mul_mul_mem_compatibleTangentSpace_of_skew
    (Y := B.toLinearMap) (mem_skewEndomorphisms.1 hB))
  simpa only [ContinuousLinearMap.antilinearPart_def, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp, hA,
    Module.End.mul_eq_comp, LinearMap.comp_assoc] using this

end TauCeti.SymplecticForm
