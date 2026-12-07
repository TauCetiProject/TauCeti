/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.Analysis.LocallyConvex.UltrastrongTopology
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Metrizability on bounded sets in the strong and ultrastrong operator topologies

On an operator-norm bounded set, evaluation along a dense family determines the strong operator
topology by `ContinuousLinearMap.tendsto_apply_of_dense`. For a separable domain, this embeds
the set in a countable product of copies of the codomain, giving a metrizable subspace topology.
The same holds in the ultrastrong operator topology by bounded-set agreement.
-/

public section

open Filter Set TopologicalSpace Topology

namespace PointwiseConvergenceCLM

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F]
  {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] {s : Set (E →SL[σ] F)}

/-- On a norm-bounded set of operators, evaluation along any dense family is a topological
embedding for the strong operator topology. -/
theorem isEmbedding_eval_of_denseRange {ι : Type*} {d : ι → E} (hd : DenseRange d)
    (hs : Bornology.IsBounded s) :
    IsEmbedding (fun T : ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜' σ E F '' s =>
      fun i => T.val (d i)) := by
  let e := UniformConvergenceCLM.ofFun σ F {u : Set E | u.Finite}
  let eval (T : ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜' σ E F '' s) (i : ι) :=
    T.val (d i)
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  refine ⟨isInducing_iff_nhds.2 fun T => le_antisymm ?_ ?_, fun T S hTS => ?_⟩
  · exact (continuous_pi fun i => (continuous_eval_const (d i)).comp
      continuous_subtypeVal).continuousAt.le_comap
  · rw [← tendsto_id', tendsto_subtype_rng, tendsto_iff_forall_tendsto]
    have hbound (A : ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜' σ E F '' s) :
        ‖e.symm A.val‖ ≤ C := by
      obtain ⟨B, hB, hBA⟩ := A.property
      rw [← hBA]
      exact hC B hB
    -- The pointwise copy has the same evaluations as its underlying continuous linear maps.
    intro x
    refine ContinuousLinearMap.tendsto_apply_of_dense hd (.of_forall hbound)
      (g := e.symm T.val) ?_ x
    rintro _ ⟨i, rfl⟩
    exact tendsto_pi_nhds.mp (tendsto_comap (f := eval)) i
  · apply Subtype.ext
    have h := hd.equalizer (map_continuous T.val) (map_continuous S.val) hTS
    exact DFunLike.ext _ _ (congrFun h)

/-- A norm-bounded set of operators with separable domain is metrizable in the strong operator
topology. -/
theorem metrizableSpace_image_of_isBounded [SeparableSpace E] (hs : Bornology.IsBounded s) :
    MetrizableSpace (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜' σ E F '' s) :=
  (isEmbedding_eval_of_denseRange (denseRange_denseSeq E) hs).metrizableSpace

end PointwiseConvergenceCLM

namespace TauCeti.ContinuousLinearMapUltrastrong

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [SeparableSpace E]

/-- A norm-bounded set of operators with separable domain is metrizable in the ultrastrong
operator topology. -/
theorem metrizableSpace_image_of_isBounded {s : Set (E →L[𝕜] F)} (hs : Bornology.IsBounded s) :
    MetrizableSpace (ofCLM '' s) := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  let f := ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E F
  have := PointwiseConvergenceCLM.metrizableSpace_image_of_isBounded hs
  have hbound : ∀ T ∈ ofCLM '' s, ‖toCLM T‖ ≤ C := by
    rintro _ ⟨T, hT, rfl⟩
    exact hC T hT
  have hmem (T : ofCLM '' s) : f T.val.toCLM ∈ f '' s := by
    obtain ⟨A, hA, hAT⟩ := T.property
    exact ⟨A, hA, by rw [← hAT]⟩
  have hf : IsEmbedding (fun T : ofCLM '' s => f T.val.toCLM) := by
    refine ⟨isInducing_restrict_toPointwiseConvergenceCLM hbound, fun T S h => ?_⟩
    exact Subtype.ext (toCLM_injective (ContinuousLinearMap.ext
      (fun x => DFunLike.congr_fun h x)))
  exact (hf.codRestrict _ hmem).metrizableSpace

end TauCeti.ContinuousLinearMapUltrastrong
