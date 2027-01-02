/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Stage
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.TestFunction
import TauCeti.Geometry.Lie.EnvelopingAlgebra.Center
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet
import TauCeti.RingTheory.Finiteness.Cofinite
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Test functions on the archimedean group preserve finiteness under the centre

Let `G` be a real Lie group, `D` a topological group, `H` a height on `G × D` and `Γ` a subgroup of
`G × D`. Let `μ` be a measure on `G` which is finite on compact sets. A test function `a` on `G`
acts on the functions of uniform moderate growth of fixed open level and exponent by the operator
`R(a)` of `TauCeti.UniformGrowthStage.integratedOperator`.

The operator `R(a)` maps the functions annihilated by an ideal `𝔞` of finite codimension in the
centre of the enveloping algebra to those annihilated by another such ideal, which depends only on
`a` and `𝔞`. In fact `R(g)` replaces `𝔞` by `Ad(g) 𝔞`, and the adjoint action on the centre is
locally constant, so only finitely many ideals `Ad(g) 𝔞` occur for `g` in the support of `a`. In
particular `G` may have infinitely many components.

## Main results

* `TauCeti.UniformGrowthStage.exists_ideal_forall_integratedOperator_mem_smoothAutomorphicStage`:
  the operators `R(a)` preserve finiteness under the centre.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1.
-/

public section

open MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformGrowthStage

/-- **The operators `R(a)` preserve finiteness under the centre.** For a test function `a` and an
ideal `𝔞` of finite codimension in the centre of the enveloping algebra there is an ideal `𝔟` of
finite codimension such that `R(a)` maps the functions annihilated by `𝔞` to those annihilated by
`𝔟`, for all heights, groups `Γ`, levels and exponents. -/
theorem exists_ideal_forall_integratedOperator_mem_smoothAutomorphicStage
    (a : LieTestFunction I G) (𝔞 : Ideal (Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))) [Module.Finite ℂ (_ ⧸ 𝔞)] :
    ∃ 𝔟 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))),
      Module.Finite ℂ (_ ⧸ 𝔟) ∧ ∀ (H : GroupHeight (G × D)) (Γ : Subgroup (G × D))
        (J : OpenSubgroup D) (N : ℝ), ∀ f ∈ smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞,
          integratedOperator I H Γ J N μ a f ∈ smoothAutomorphicStage I H Γ J.toSubgroup N 𝔟 := by
  obtain ⟨𝔟, h𝔟, h⟩ := Ideal.exists_finite_quotient_forall_le_map
    ((Lie.isLocallyConstant_centerAd I G).finite_image_of_isCompact a.hasCompactSupport) 𝔞
  refine ⟨𝔟, h𝔟, fun H Γ J N f hf ↦ ?_⟩
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  rw [integratedOperator_eq_locallyConvexIntegratedOperatorCc]
  refine ContRepresentation.locallyConvexIntegratedOperatorCc_apply_mem _ _ μ
    isClosed_smoothAutomorphicStage fun g hg ↦ ?_
  rw [contRepresentation_apply]
  exact inclusion_mem_smoothAutomorphicStage _ _ _
    (h _ (Set.mem_image_of_mem _ (by simpa using hg)))
    (rightTranslate_mem_smoothAutomorphicStage (g, 1) hf)

end UniformGrowthStage

end TauCeti
