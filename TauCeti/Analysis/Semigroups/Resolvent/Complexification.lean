/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
public import TauCeti.Analysis.Semigroups.Complexification

/-!
# The resolvent of a complexified strongly continuous semigroup

Let `S` be a C₀-semigroup on a real Banach space `X` with generator `A`, and let `S_ℂ` be its
componentwise complexification on `X_ℂ` (`StronglyContinuousSemigroup.complexify`), a complex-linear
semigroup whose complex generator `A_ℂ` acts by `A_ℂ (x + i y) = A x + i A y`.

This file shows that the resolvent commutes with complexification at real spectral parameters:
a real `lambda` lies in the complex resolvent set of `A_ℂ` exactly when it lies in the resolvent set
of `A`, and at every real `lambda`

`R(lambda, A_ℂ) = R(lambda, A)_ℂ`.

No growth bound is needed; the proof goes through the componentwise description of the generator
graph and the graph form of `LinearPMap.IsResolventAt`.

Together with the complex half-plane theory of
`TauCeti/Analysis/Semigroups/Resolvent/Complex.lean`, applied to `S_ℂ` with the growth bound
`HasGrowthBound.complexify`, this realizes the complex resolvent of a real semigroup: the half-plane
`omega < re lambda` lies in the resolvent set of `A_ℂ`, the resolvent is holomorphic there and
satisfies `‖R(lambda, A_ℂ)ⁿ‖ ≤ M / (re lambda - omega)ⁿ`, and on the real axis it is the
complexification of the real resolvent of `A`, with the same norm.

## Main results

* `StronglyContinuousSemigroup.isResolventAt_complexify_generator`: a real inverse of
  `lambda • I - A` complexifies to an inverse of `lambda • I - A_ℂ` over the reals.
* `StronglyContinuousSemigroup.resolvent_complexify_generator`: the real resolvent of the
  generator of `S_ℂ` is the complexified resolvent.
* `StronglyContinuousSemigroup.mem_continuousResolventSet_complexify_generator_iff`: the two
  generators have the same real resolvent points.
* `StronglyContinuousSemigroup.ofReal_mem_continuousResolventSet_complexify_complexGenerator_iff`
  and `StronglyContinuousSemigroup.resolvent_complexify_complexGenerator_ofReal`: the same
  statements for the complex generator `A_ℂ` at the real point `(lambda : ℂ)`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Sections II.2.1 and IV.1.
-/

public section

noncomputable section

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

open TauCeti.Complexification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real inverse `R` of `lambda • I - A`, with `A` the generator of `S`, complexifies to an
inverse of `lambda • I - A_ℂ` for the generator `A_ℂ` of the complexified semigroup. -/
theorem isResolventAt_complexify_generator (S : StronglyContinuousSemigroup X) {lambda : ℝ}
    {R : X →L[ℝ] X} (h : LinearPMap.IsResolventAt S.generator lambda R) :
    LinearPMap.IsResolventAt S.complexify.generator lambda (R.complexify.restrictScalars ℝ) := by
  rw [LinearPMap.isResolventAt_iff_forall_mem_graph] at h ⊢
  refine ⟨fun z => ?_, fun p hp => ?_⟩
  · rw [mem_complexify_generator_graph_iff]
    simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im, sub_re, sub_im, real_smul_re, real_smul_im]
      using And.intro (h.1 z.re) (h.1 z.im)
  · rw [mem_complexify_generator_graph_iff] at hp
    apply TauCeti.Complexification.ext
    · simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexify_apply_re,
        sub_re, real_smul_re] using h.2 _ hp.1
    · simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexify_apply_im,
        sub_im, real_smul_im] using h.2 _ hp.2

/-- The real part of an inverse of `lambda • I - A_ℂ` on `X`, with `A_ℂ` the generator of the
complexified semigroup, is an inverse of `lambda • I - A` for the generator `A` of `S`. -/
private theorem isResolventAt_generator_of_complexify (S : StronglyContinuousSemigroup X)
    {lambda : ℝ} {R : Complexification X →L[ℝ] Complexification X}
    (h : LinearPMap.IsResolventAt S.complexify.generator lambda R) :
    LinearPMap.IsResolventAt S.generator lambda
      (reCLM X ∘L R ∘L (ofRealLI X).toContinuousLinearMap) := by
  rw [LinearPMap.isResolventAt_iff_forall_mem_graph] at h ⊢
  refine ⟨fun x => ?_, fun p hp => ?_⟩
  · simpa using ((S.mem_complexify_generator_graph_iff _ _).mp (h.1 (ofReal x))).1
  · have hp' : (ofReal p.1, ofReal p.2) ∈ S.complexify.generator.graph :=
      (S.mem_complexify_generator_graph_iff _ _).mpr
        ⟨by simpa using hp, by simp⟩
    have heq : ofReal (lambda • p.1 - p.2) = lambda • ofReal p.1 - ofReal p.2 := by ext <;> simp
    simpa [heq] using congrArg Complexification.re (h.2 _ hp')

/-- A real scalar lies in the resolvent set of the generator of the complexified semigroup exactly
when it lies in that of the generator of `S`. -/
@[simp]
theorem mem_continuousResolventSet_complexify_generator_iff (S : StronglyContinuousSemigroup X)
    {lambda : ℝ} :
    lambda ∈ LinearPMap.continuousResolventSet S.complexify.generator ↔
      lambda ∈ LinearPMap.continuousResolventSet S.generator :=
  ⟨fun h => (S.isResolventAt_generator_of_complexify
      (LinearPMap.isResolventAt_resolvent h)).mem_continuousResolventSet,
    fun h => (S.isResolventAt_complexify_generator
      (LinearPMap.isResolventAt_resolvent h)).mem_continuousResolventSet⟩

/-- **The resolvent commutes with complexification**, read over the reals: at every real `lambda`,
the resolvent of the generator of `S_ℂ` is the complexification of `R(lambda, A)`. Off the resolvent
set both sides are `0`. -/
@[simp]
theorem resolvent_complexify_generator (S : StronglyContinuousSemigroup X) (lambda : ℝ) :
    LinearPMap.resolvent S.complexify.generator lambda =
      (LinearPMap.resolvent S.generator lambda).complexify.restrictScalars ℝ := by
  by_cases h : lambda ∈ LinearPMap.continuousResolventSet S.generator
  · exact LinearPMap.resolvent_eq_of_isResolventAt
      (S.isResolventAt_complexify_generator (LinearPMap.isResolventAt_resolvent h))
  · rw [LinearPMap.resolvent_of_notMem_continuousResolventSet h,
      LinearPMap.resolvent_of_notMem_continuousResolventSet
        (mt S.mem_continuousResolventSet_complexify_generator_iff.mp h),
      ContinuousLinearMap.complexify_zero, ContinuousLinearMap.restrictScalars_zero]

/-- For real `lambda`, the point `(lambda : ℂ)` lies in the complex resolvent set of the complex
generator `A_ℂ` of the complexified semigroup exactly when `lambda` lies in the resolvent set of
`A`. -/
@[simp]
theorem ofReal_mem_continuousResolventSet_complexify_complexGenerator_iff
    (S : StronglyContinuousSemigroup X) {lambda : ℝ} :
    (lambda : ℂ) ∈
        LinearPMap.continuousResolventSet
          (S.complexify.complexGenerator S.isComplexLinear_complexify) ↔
      lambda ∈ LinearPMap.continuousResolventSet S.generator := by
  rw [← Complex.coe_algebraMap, ← LinearPMap.mem_continuousResolventSet_restrictScalars_iff,
    complexGenerator_restrictScalars, mem_continuousResolventSet_complexify_generator_iff]

/-- **The complex resolvent on the real axis.** At every real `lambda`, the resolvent of the complex
generator `A_ℂ` of the complexified semigroup is the complexification of `R(lambda, A)`. Off the
resolvent set both sides are `0`. -/
@[simp]
theorem resolvent_complexify_complexGenerator_ofReal (S : StronglyContinuousSemigroup X)
    (lambda : ℝ) :
    LinearPMap.resolvent (S.complexify.complexGenerator S.isComplexLinear_complexify) lambda =
      (LinearPMap.resolvent S.generator lambda).complexify := by
  have hrestrict := LinearPMap.restrictScalars_resolvent
    (S.complexify.complexGenerator S.isComplexLinear_complexify) lambda
  rw [Complex.coe_algebraMap, complexGenerator_restrictScalars,
    S.resolvent_complexify_generator] at hrestrict
  ext1 z
  simpa only [ContinuousLinearMap.coe_restrictScalars'] using
    congrArg (fun T : TauCeti.Complexification X →L[ℝ] TauCeti.Complexification X => T z) hrestrict

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
