/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Stage
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.GroupAction
public import TauCeti.RepresentationTheory.Continuous.Integrated.LocallyConvex
public import TauCeti.Geometry.Lie.TestFunction.ApproximateIdentity
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.Geometry.Lie.TestFunction.LeftTranslate
import TauCeti.RepresentationTheory.Automorphic.SmoothForm.GroupAction
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet
import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.LocallyConvex
import TauCeti.RingTheory.Finiteness.Cofinite
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Test functions on the archimedean group acting on functions of uniform moderate growth

Let `G` be a real Lie group, `D` a topological group, `H` a height on `G × D` and `Γ` a subgroup of
`G × D`. For an open subgroup `J` of `D` and a boundaryless model with corners, the functions of
uniform moderate growth of level `J` and exponent `N` which are left invariant under `Γ` form a
Fréchet space `UniformGrowthStage I H Γ J N`, on which `G` acts continuously by right translation. A
test function `a` on `G` therefore acts on it by the integral of the orbits
(`ContRepresentation.locallyConvexIntegratedOperatorCc`), a continuous operator `R(a)`. Since
evaluation at a point is continuous, this is the convolution
`(R(a) f) (x, t) = ∫ g, a g * f (x * g, t) ∂μ`.

The operator `R(a)` maps the functions annihilated by an ideal `𝔞` of finite codimension in the
centre of the enveloping algebra to those annihilated by another such ideal, which depends only on
`a` and `𝔞`. In fact `R(g)` replaces `𝔞` by `Ad(g) 𝔞`, and the adjoint action on the centre is
locally constant, so only finitely many ideals `Ad(g) 𝔞` occur for `g` in the support of `a`. In
particular `G` may have infinitely many components.

## Main definitions

* `TauCeti.UniformGrowthStage.integratedOperator`: the operators `R(a)`, linear in `a`.

## Main results

* `TauCeti.UniformGrowthStage.val_toSmooth_integratedOperator`: the values of `R(a) f`.
* `TauCeti.UniformGrowthStage.seminorm_integratedOperator_le`: the seminorms of `R(a) f`.
* `TauCeti.UniformGrowthStage.integratedOperator_convolution`: `R(a ⋆ b) = R(a) ∘ R(b)`.
* `TauCeti.UniformGrowthStage.tendsto_integratedOperator_smoothApproximateIdentity`: `R(u_U) f`
  tends to `f`, in the Fréchet topology, along the smooth approximate identities `u_U`.
* `TauCeti.UniformGrowthStage.exists_ideal_forall_integratedOperator_mem_smoothAutomorphicStage`:
  the operators `R(a)` preserve finiteness under the centre.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, p. 18, and §2.7.1.
* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §2.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {J J' : OpenSubgroup D} {N N' : ℝ}
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformGrowthStage

variable (I H Γ J N) in
/-- **Test functions on `G` act on the functions of uniform moderate growth** with fixed open level,
height and exponent: `R(a) f` is the integral of `a g • R(g) f` in this Fréchet space. -/
def integratedOperator : LieTestFunction I G →ₗ[ℂ]
    UniformGrowthStage I H Γ J.toSubgroup N →L[ℂ] UniformGrowthStage I H Γ J.toSubgroup N :=
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  (contRepresentation I H Γ J.toSubgroup N).locallyConvexIntegratedOperatorCc
    continuous_contRepresentation μ ∘ₗ LieTestFunction.toCompactlySupportedContinuousMap I G

/-- The operator `R(a)` is the integrated operator of the action by right translation. -/
theorem integratedOperator_eq_locallyConvexIntegratedOperatorCc
    [CompleteSpace (UniformGrowthStage I H Γ J.toSubgroup N)] (a : LieTestFunction I G) :
    integratedOperator I H Γ J N μ a =
      (contRepresentation I H Γ J.toSubgroup N).locallyConvexIntegratedOperatorCc
        continuous_contRepresentation μ (LieTestFunction.toCompactlySupportedContinuousMap I G a) :=
  (rfl)

/-- **The values of `R(a) f`** are given by convolution: `∫ g, a g * f (x * g, t) ∂μ`. -/
@[simp]
theorem val_toSmooth_integratedOperator (a : LieTestFunction I G)
    (f : UniformGrowthStage I H Γ J.toSubgroup N) (x : G × D) :
    (toSmooth I H Γ J.toSubgroup N (integratedOperator I H Γ J N μ a f)).val x =
      ∫ g, a g * (toSmooth I H Γ J.toSubgroup N f).val (x.1 * g, x.2) ∂μ := by
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  let ℓ : UniformGrowthStage I H Γ J.toSubgroup N →L[ℂ] ℂ :=
    ⟨LinearMap.proj x ∘ₗ (adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ
      toSmooth I H Γ J.toSubgroup N, continuous_toSmooth_apply x⟩
  rw [integratedOperator_eq_locallyConvexIntegratedOperatorCc]
  have hℓ (f) : ℓ f = (toSmooth I H Γ J.toSubgroup N f).val x := rfl
  simpa [hℓ] using ℓ.apply_locallyConvexIntegratedOperatorCc _ continuous_contRepresentation μ
    (LieTestFunction.toCompactlySupportedContinuousMap I G a) f

/-- **The seminorm estimate**: `p_u (R(a) f) ≤ ∫ ‖a g‖ * p_u (R(g) f) ∂μ`. -/
theorem seminorm_integratedOperator_le
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (a : LieTestFunction I G)
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    seminorm u (integratedOperator I H Γ J N μ a f) ≤
      ∫ g, ‖a g‖ * seminorm u (contRepresentation I H Γ J.toSubgroup N g f) ∂μ := by
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  simpa [integratedOperator_eq_locallyConvexIntegratedOperatorCc] using
    Seminorm.apply_locallyConvexIntegratedOperatorCc_le _ continuous_contRepresentation μ
      (continuous_seminorm u) (LieTestFunction.toCompactlySupportedContinuousMap I G a) f

/-- The operators `R(a)` commute with the inclusions which shrink the level and the group `Γ` and
enlarge the growth condition. -/
theorem integratedOperator_inclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (a : LieTestFunction I G)
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    integratedOperator I H' Γ' J' N' μ a (inclusion hΓ (OpenSubgroup.toSubgroup_le.2 hJ) h f) =
      inclusion hΓ (OpenSubgroup.toSubgroup_le.2 hJ) h (integratedOperator I H Γ J N μ a f) :=
  ext <| Subtype.ext <| funext fun x ↦ by simp

/-- **Translation**: `R(g) R(a) = R(a (g⁻¹ ·))` for a left-invariant measure. -/
theorem contRepresentation_integratedOperator [MeasurableMul G] [μ.IsMulLeftInvariant] (g : G)
    (a : LieTestFunction I G) (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    contRepresentation I H Γ J.toSubgroup N g (integratedOperator I H Γ J N μ a f) =
      integratedOperator I H Γ J N μ (LieTestFunction.leftTranslate g a) f := by
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  simp only [integratedOperator_eq_locallyConvexIntegratedOperatorCc]
  exact ContRepresentation.apply_locallyConvexIntegratedOperatorCc _ continuous_contRepresentation μ
    (measurePreserving_mul_left μ g) (fun y ↦ by simp [LieTestFunction.leftTranslate_apply]) f

/-- **Convolution acts by composition**: `R(a ⋆ b) = R(a) ∘ R(b)` for a left-invariant measure. -/
theorem integratedOperator_convolution [MeasurableMul G] [μ.IsMulLeftInvariant]
    (a b : LieTestFunction I G) :
    integratedOperator I H Γ J N μ (LieTestFunction.convolution μ a b) =
      integratedOperator I H Γ J N μ a ∘L integratedOperator I H Γ J N μ b := by
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  simpa only [integratedOperator_eq_locallyConvexIntegratedOperatorCc] using
    ContRepresentation.locallyConvexIntegratedOperatorCc_lieConvolution _
      continuous_contRepresentation μ a b

/-- **Approximate identities.** Along the smooth approximate identities `u_U`, the functions
`R(u_U) f` tend to `f` together with all derivatives, uniformly with respect to the weight
`H ^ N`. -/
theorem tendsto_integratedOperator_smoothApproximateIdentity [μ.IsOpenPosMeasure]
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    Tendsto (fun U ↦ integratedOperator I H Γ J N μ
      (LieTestFunction.smoothApproximateIdentity I μ U) f) atBot (𝓝 f) := by
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  simpa only [integratedOperator_eq_locallyConvexIntegratedOperatorCc] using
    ContRepresentation.tendsto_locallyConvexIntegratedOperatorCc_smoothApproximateIdentity I _
      continuous_contRepresentation μ f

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
