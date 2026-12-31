/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FinalTopology.Operations
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet
import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# The space of functions of uniform moderate growth is barrelled

Let `G` be a finite-dimensional real Lie group over a boundaryless model, `D` a topological group,
`H` a height on `G × D` and `Γ` a subgroup of `G × D`. The space `UniformModerateGrowth I H Γ` is a
locally convex inductive limit of Fréchet spaces, the stages of fixed open level and fixed exponent.
Hence it is barrelled, and the Banach–Steinhaus theorem applies to continuous linear maps out of it.

As an application, `D` acts jointly continuously by right translation if it is locally compact, for
instance if it is the group of finite adelic points of an algebraic group. An element of `D` moves
the stage of level `J` to the stage of a conjugate level, so this is not a statement about a single
stage. The orbit map of a function of level `J` is constant on the cosets `t J`, and on a barrelled
space continuity of the orbit maps implies joint continuity.

## Main results

* `TauCeti.UniformModerateGrowth.instBarrelledSpace`: the space is barrelled.
* `TauCeti.UniformModerateGrowth.isLocallyConstant_contRepresentation_one_mk`: the orbit maps of
  `D` are locally constant.
* `TauCeti.UniformModerateGrowth.continuous_contRepresentation_one_mk`: `D` acts jointly
  continuously.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7–2.5.8, p. 18.
-/

public section

open Function
open scoped ComplexOrder ContDiff Manifold

namespace TauCeti

open adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace UniformModerateGrowth

/-- **The space of functions of uniform moderate growth is barrelled**, being a locally convex
inductive limit of Fréchet spaces: a pointwise bounded family of continuous linear maps out of it is
equicontinuous. -/
instance instBarrelledSpace [FiniteDimensional ℝ E] [I.Boundaryless] :
    BarrelledSpace ℂ (UniformModerateGrowth I H Γ) := by
  have (i : OpenSubgroup D × ℝ) :
      BarrelledSpace ℝ (UniformGrowthStage I H Γ i.1.toSubgroup i.2) := by
    have := UniformGrowthStage.completeSpace (I := I) (H := H) (Γ := Γ) (N := i.2) i.1.isOpen
    have := IsUniformAddGroup.uniformity_countably_generated
      (α := UniformGrowthStage I H Γ i.1.toSubgroup i.2)
    infer_instance
  exact FinalLocallyConvexTopology.barrelledSpace (stageFamily I H Γ)

section FiniteAction

variable [SeparatelyContinuousMul D] [ContinuousConstSMul (ConjAct D) D]

/-- **The orbit maps of `D` are locally constant**: a function of level `J` is fixed by right
translation by `J`. -/
theorem isLocallyConstant_contRepresentation_one_mk [CompleteSpace E]
    (f : UniformModerateGrowth I H Γ) :
    IsLocallyConstant fun t : D ↦ contRepresentation I H Γ (1, t) f :=
  .desc _ (toSmooth I H Γ) (by
    simpa [comp_def] using (finiteRightTranslate I G D).isLocallyConstant_orbit (toSmooth I H Γ f))
    toSmooth_injective

/-- **A locally compact group `D` acts jointly continuously** by right translation on the space of
functions of uniform moderate growth. -/
theorem continuous_contRepresentation_one_mk [FiniteDimensional ℝ E] [I.Boundaryless]
    [WeaklyLocallyCompactSpace D] :
    Continuous fun p : D × UniformModerateGrowth I H Γ ↦
      contRepresentation I H Γ (1, p.1) p.2 :=
  have : LocallyConvexSpace ℂ (UniformModerateGrowth I H Γ) :=
    locallyConvexSpace_RCLike_iff.2 inferInstance
  ContinuousLinearMap.continuous_uncurry_of_barrelledSpace
    (T := fun t : D ↦ contRepresentation I H Γ (1, t))
    fun f ↦ (isLocallyConstant_contRepresentation_one_mk f).continuous

end FiniteAction

end UniformModerateGrowth

end TauCeti
