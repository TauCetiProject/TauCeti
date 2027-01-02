/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.GroupAction
public import TauCeti.RepresentationTheory.Continuous.Integrated.LocallyConvex
public import TauCeti.Geometry.Lie.TestFunction.ApproximateIdentity
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.Geometry.Lie.TestFunction.LeftTranslate
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet
import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.LocallyConvex

/-!
# Test functions on the archimedean group acting on functions of uniform moderate growth

Let `G` be a real Lie group, `D` a topological group, `H` a height on `G × D` and `Γ` a subgroup of
`G × D`. For an open subgroup `J` of `D` and a boundaryless model with corners, the functions of
uniform moderate growth of level `J` and exponent `N` which are left invariant under `Γ` form a
Fréchet space `UniformGrowthStage I H Γ J N`, on which `G` acts continuously by right translation.
Let `μ` be a measure on `G` which is finite on compact sets. A test function `a` on `G` acts on this
space by the integral of the orbits with respect to `μ`
(`ContRepresentation.locallyConvexIntegratedOperatorCc`), a continuous operator `R(a)`. Since
evaluation at a point is continuous, this is the convolution
`(R(a) f) (x, t) = ∫ g, a g * f (x * g, t) ∂μ`.

## Main definitions

* `TauCeti.UniformGrowthStage.integratedOperator`: the operators `R(a)`, linear in `a`.

## Main results

* `TauCeti.UniformGrowthStage.val_toSmooth_integratedOperator`: the values of `R(a) f`.
* `TauCeti.UniformGrowthStage.seminorm_integratedOperator_le`: the seminorms of `R(a) f`.
* `TauCeti.UniformGrowthStage.integratedOperator_convolution`: `R(a ⋆ b) = R(a) ∘ R(b)` if
  `μ` is left invariant.
* `TauCeti.UniformGrowthStage.tendsto_integratedOperator_smoothApproximateIdentity`: `R(u_U) f`
  tends to `f`, in the Fréchet topology, along the smooth approximate identities `u_U`, if `μ` is
  positive on nonempty open sets.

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
  -- `ℓ` is defined as the composition of `toSmooth` and evaluation at `x`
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
    ContRepresentation.locallyConvexIntegratedOperatorCc_convolution _
      continuous_contRepresentation μ a b

/-- **Approximate identities.** Along the smooth approximate identities `u_U`, the functions
`R(u_U) f` tend to `f` together with all derivatives, uniformly with respect to the weight
`H ^ N`, if `μ` is positive on nonempty open sets. -/
theorem tendsto_integratedOperator_smoothApproximateIdentity [μ.IsOpenPosMeasure]
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    Tendsto (fun U ↦ integratedOperator I H Γ J N μ
      (LieTestFunction.smoothApproximateIdentity I μ U) f) atBot (𝓝 f) := by
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  simpa only [integratedOperator_eq_locallyConvexIntegratedOperatorCc] using
    ContRepresentation.tendsto_locallyConvexIntegratedOperatorCc_smoothApproximateIdentity I _
      continuous_contRepresentation μ f

end UniformGrowthStage

end TauCeti
