/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.Adjoint.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Tangent.Commutator
import TauCeti.RepresentationTheory.Continuous.Hom

/-!
# Automatic smoothness of continuous representations of Lie groups

Every continuous finite-dimensional representation `π : ContRepresentation 𝕜 G V` of a
finite-dimensional real Lie group `G` over a finite-dimensional normed field extension `𝕜` of `ℝ` is
smooth: viewing `π` as a continuous group homomorphism into the general linear Lie group
`(V →L[𝕜] V)ˣ` via `ContRepresentation.toUnitsContinuousMonoidHom`, automatic smoothness for
Lie-group homomorphisms (`TauCeti.Lie.contMDiff_of_continuous_monoidHom`) yields smoothness of
`π : G → (V →L[𝕜] V)` and hence joint smoothness of the action `(g, v) ↦ π g v` on `G × V`.

## Main results

* `ContRepresentation.contMDiff`: every continuous finite-dimensional representation of a
  finite-dimensional real Lie group is smooth as an operator-valued map.
* `ContRepresentation.contMDiff_apply`: the joint action `(g, v) ↦ π g v` of a continuous
  finite-dimensional representation of a finite-dimensional real Lie group is smooth.
* `ContRepresentation.mvfderiv_lie`: the differential of such a representation at the identity
  carries the Lie bracket to the commutator of operators.
* `ContRepresentation.mvfderiv_adjointContinuousLinearMap`: it carries the adjoint action to
  conjugation.
* `ContinuousSMul.contMDiffSMul`: every continuous linear action of a finite-dimensional real Lie
  group on a finite-dimensional real vector space is smooth.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ContRepresentation

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [FiniteDimensional ℝ 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass 𝕜 ℝ V]
  [IsScalarTower ℝ 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **Every continuous finite-dimensional representation of a finite-dimensional real Lie group is
smooth.** -/
theorem contMDiff (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ContMDiff I 𝓘(ℝ, V →L[𝕜] V) ∞ π := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ V := Module.Finite.trans 𝕜 V
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let _ : FiniteDimensional ℝ (V →L[𝕜] V) := Module.Finite.trans 𝕜 (V →L[𝕜] V)
  let _ : NormedAlgebra ℝ (V →L[𝕜] V) :=
    { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }
  have hhom : ContMDiff I 𝓘(ℝ, V →L[𝕜] V) ∞ (π.toUnitsContinuousMonoidHom hπ) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (π.toUnitsContinuousMonoidHom hπ)
      (π.toUnitsContinuousMonoidHom hπ).continuous
  simpa [Function.comp_def, toMonoidHom_apply] using
    (Units.contMDiff_val (𝕜 := ℝ) (R := V →L[𝕜] V) (n := ∞)).comp hhom

/-- The joint action `(g, v) ↦ π g v` of a continuous finite-dimensional representation of a
finite-dimensional real Lie group is smooth. -/
theorem contMDiff_apply (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : G × V ↦ π p.1 p.2) := by
  let R : (V →L[𝕜] V) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.restrictScalarsL 𝕜 V V ℝ ℝ
  have hR : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun g : G ↦ R (π g)) :=
    R.contDiff.contMDiff.comp (π.contMDiff hπ)
  exact (hR.comp contMDiff_fst).clm_apply contMDiff_snd

open Manifold in
omit [FiniteDimensional ℝ 𝕜] in
/-- **The differential of a finite-dimensional representation is a representation of the Lie
algebra**: at the identity it carries the Lie bracket to the commutator of operators. Both sides
vanish if `π` is not continuous, since it is then not differentiable at the identity. -/
theorem mvfderiv_lie (π : ContRepresentation 𝕜 G V) (X Y : GroupLieAlgebra I G) :
    mvfderiv I π 1 ⁅X, Y⁆ =
      mvfderiv I π 1 X * mvfderiv I π 1 Y - mvfderiv I π 1 Y * mvfderiv I π 1 X := by
  by_cases h : MDifferentiableAt I 𝓘(ℝ, V →L[𝕜] V) π 1
  swap
  · simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h]
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ 𝕜 := by
    obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := NormedAlgebra.Real.nonempty_algEquiv_or 𝕜
    all_goals exact e.symm.toLinearEquiv.finiteDimensional
  have hπ : Continuous π := continuous_of_continuousAt_one π h.continuousAt
  let _ : FiniteDimensional ℝ V := Module.Finite.trans 𝕜 V
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let _ : NormedAlgebra ℝ (V →L[𝕜] V) :=
    { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }
  rw [← LieRing.of_associative_ring_bracket]
  exact π.toMonoidHom.mvfderiv_lie ((π.contMDiff hπ).of_le (by simp)) X Y

open Manifold in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝕜] [FiniteDimensional 𝕜 V] in
/-- **The differential of a normed representation is covariant** for the adjoint action: at the
identity it carries `Ad g X` to `π g * dπ X * π g⁻¹`. Both sides vanish if `π` is not differentiable
at the identity. -/
theorem mvfderiv_adjointContinuousLinearMap (π : ContRepresentation 𝕜 G V) (g : G)
    (X : GroupLieAlgebra I G) :
    mvfderiv I π 1 (TauCeti.Lie.adjointContinuousLinearMap (I := I) g X) =
      π g * mvfderiv I π 1 X * π g⁻¹ := by
  let _ : NormedAlgebra ℝ (V →L[𝕜] V) :=
    { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }
  exact π.toMonoidHom.mvfderiv_adjointContinuousLinearMap g X

end ContRepresentation

/-- **Every continuous linear action of a finite-dimensional real Lie group on a finite-dimensional
real vector space is smooth.** This is the form of `ContRepresentation.contMDiff_apply` for actions
given by instances. It is a theorem since the model `I` of the group is not determined by the
hypotheses. -/
theorem ContinuousSMul.contMDiffSMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] :
    ContMDiffSMul I 𝓘(ℝ, V) ∞ G V where
  contMDiff_smul := by
    let π : ContRepresentation ℝ G V := .ofMonoidHom
      (((Module.End.toContinuousLinearMap V : (V →ₗ[ℝ] V) ≃ₐ[ℝ] (V →L[ℝ] V)) :
        (V →ₗ[ℝ] V) →* (V →L[ℝ] V)).comp (Representation.ofDistribMulAction ℝ G V))
    have hπ (g : G) (v : V) : π g v = g • v := rfl
    have hcont : Continuous π := continuous_clm_apply.2 fun v ↦
      (continuous_id.smul continuous_const).congr fun g ↦ (hπ g v).symm
    simpa only [hπ] using π.contMDiff_apply (I := I) hcont
