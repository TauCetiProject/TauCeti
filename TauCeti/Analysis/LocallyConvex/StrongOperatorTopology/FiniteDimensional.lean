/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# The strong operator topology in finite dimension

For a finite-dimensional domain, the pointwise convergence criterion
`ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional` gives the equivalence
`TauCeti.toPointwiseConvergenceCLMOfFiniteDimensional` between the norm and strong
operator topologies. For a finite-dimensional intermediate space, joint continuity of
composition is given by `TauCeti.continuous_comp_of_finiteDimensional`.
-/

public section

open Filter Topology

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a finite-dimensional domain, the operator-norm and strong operator topologies
give continuously linearly equivalent copies of the space of continuous linear maps. -/
def TauCeti.toPointwiseConvergenceCLMOfFiniteDimensional [FiniteDimensional 𝕜 E] :
    (E →L[𝕜] F) ≃L[𝕜] (E →Lₚₜ[𝕜] F) where
  __ := LinearEquiv.refl 𝕜 (E →L[𝕜] F)
  -- Both identifications are the identity on the underlying continuous linear maps.
  continuous_toFun :=
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E F).continuous
  continuous_invFun := continuous_iff_continuousAt.mpr fun T ↦
    ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.mp
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp (tendsto_id (x := 𝓝 T)))

/-- The forward continuous linear map of the finite-dimensional equivalence is the
canonical map into the pointwise convergence topology. -/
@[simp]
theorem TauCeti.toContinuousLinearMap_toPointwiseConvergenceCLMOfFiniteDimensional
    [FiniteDimensional 𝕜 E] :
    (toPointwiseConvergenceCLMOfFiniteDimensional :
      (E →L[𝕜] F) ≃L[𝕜] (E →Lₚₜ[𝕜] F)).toContinuousLinearMap =
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E F := by
  rfl

/-- Evaluation of the finite-dimensional equivalence is pointwise evaluation. -/
@[simp]
theorem ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional_apply_apply
    [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) (x : E) :
    TauCeti.toPointwiseConvergenceCLMOfFiniteDimensional T x = T x := by
  rfl

/-- Evaluation of the inverse finite-dimensional equivalence is pointwise evaluation. -/
@[simp]
theorem PointwiseConvergenceCLM.toPointwiseConvergenceCLMOfFiniteDimensional_symm_apply_apply
    [FiniteDimensional 𝕜 E] (T : E →Lₚₜ[𝕜] F) (x : E) :
    TauCeti.toPointwiseConvergenceCLMOfFiniteDimensional.symm T x = T x := by
  rfl

end

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Composition is jointly continuous for the strong operator topologies when the
intermediate space is finite-dimensional. -/
theorem TauCeti.continuous_comp_of_finiteDimensional [FiniteDimensional 𝕜 F] :
    Continuous (fun p : (F →Lₚₜ[𝕜] G) × (E →Lₚₜ[𝕜] F) ↦
      PointwiseConvergenceCLM.postcomp E (p.1 : F →L[𝕜] G) p.2) := by
  apply PointwiseConvergenceCLM.continuous_of_continuous_eval
  intro x
  have hS : Continuous fun p : (F →Lₚₜ[𝕜] G) × (E →Lₚₜ[𝕜] F) ↦
      toPointwiseConvergenceCLMOfFiniteDimensional.symm p.1 :=
    toPointwiseConvergenceCLMOfFiniteDimensional.symm.continuous.comp
      continuous_fst
  have hT : Continuous fun p : (F →Lₚₜ[𝕜] G) × (E →Lₚₜ[𝕜] F) ↦ p.2 x :=
    (PointwiseConvergenceCLM.evalCLM (RingHom.id 𝕜) F x).continuous.comp continuous_snd
  refine (hS.clm_apply hT).congr fun p ↦ ?_
  rw [PointwiseConvergenceCLM.toPointwiseConvergenceCLMOfFiniteDimensional_symm_apply_apply]
  exact (PointwiseConvergenceCLM.postcomp_apply_apply (σ := RingHom.id 𝕜)
    (τ := RingHom.id 𝕜) (ρ := RingHom.id 𝕜) p.1 p.2 x).symm
