/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import Mathlib.Topology.Sequences

/-!
# Metrizability on bounded sets in the weak and ultraweak operator topologies

Matrix coefficients along dense families embed each weak operator norm ball into a product
of scalar spaces, by `ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall`. For separable
domain and codomain the product can be taken countable, giving metrizability on norm-bounded sets.
The ultraweak topology agrees there with the weak operator topology. This lets us realize positive
contractions on infinite-dimensional separable Hilbert spaces as ultraweak limits of sequences of
orthogonal projections.
-/

public section

open Filter Metric Set TopologicalSpace Topology
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMapWOT

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- On a closed norm ball in the weak operator topology, matrix coefficients along dense
families in the domain and codomain give a closed embedding. -/
theorem isClosedEmbedding_matrixCoefficients_closedBall {ι κ : Type*} {d : ι → E} {e : κ → F}
    (hd : DenseRange d) (he : DenseRange e) (A : E →L[𝕜] F) (r : ℝ) :
    IsClosedEmbedding (fun T : ofCLM '' closedBall A r =>
      fun p : ι × κ => ⟪e p.2, T.val (d p.1)⟫_𝕜) := by
  have := isCompact_iff_compactSpace.mp (isCompact_image_ofCLM_closedBall A r)
  refine (continuous_pi fun p : ι × κ =>
    continuous_inner_apply (𝕜 := 𝕜) continuous_subtypeVal (d p.1) (e p.2)).isClosedEmbedding ?_
  intro T S hTS
  apply Subtype.ext
  refine ext_inner fun x y => ?_
  have h := (hd.prodMap he).equalizer
    (continuous_snd.inner ((map_continuous T.val).comp continuous_fst))
    (continuous_snd.inner ((map_continuous S.val).comp continuous_fst)) hTS
  exact congrFun h (x, y)

/-- A norm-bounded set of operators between separable spaces, with complete inner product
codomain, is metrizable in the weak operator topology. -/
theorem metrizableSpace_image_of_isBounded [SeparableSpace E] [SeparableSpace F]
    {s : Set (E →L[𝕜] F)} (hs : Bornology.IsBounded s) : MetrizableSpace (ofCLM '' s) := by
  obtain ⟨C, hC⟩ := hs.subset_closedBall (0 : E →L[𝕜] F)
  have := (isClosedEmbedding_matrixCoefficients_closedBall (𝕜 := 𝕜) (denseRange_denseSeq E)
    (denseRange_denseSeq F) 0 C).isEmbedding.metrizableSpace
  exact (IsEmbedding.inclusion (image_mono (f := ofCLM) hC)).metrizableSpace

end ContinuousLinearMapWOT

namespace TauCeti.ContinuousLinearMapUltraweak

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [SeparableSpace E] [SeparableSpace F]

/-- A norm-bounded set of operators between separable inner product spaces with complete codomain
is metrizable in the ultraweak topology. -/
theorem metrizableSpace_image_of_isBounded [CompleteSpace F]
    {s : Set (E →L[𝕜] F)} (hs : Bornology.IsBounded s) :
    MetrizableSpace (ofCLM '' s) := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  have := ContinuousLinearMapWOT.metrizableSpace_image_of_isBounded hs
  let f (T : ofCLM '' s) : E →WOT[𝕜] F := ContinuousLinearMapWOT.ofCLM T.val.toCLM
  have hbound : ∀ T ∈ ofCLM '' s, ‖toCLM T‖ ≤ C := by
    rintro _ ⟨T, hT, rfl⟩
    exact hC T hT
  have hmem (T : ofCLM '' s) : f T ∈ ContinuousLinearMapWOT.ofCLM '' s := by
    obtain ⟨A, hA, hAT⟩ := T.property
    exact ⟨A, hA, by simp only [f, ← hAT]⟩
  have hf : IsEmbedding f :=
    ⟨isInducing_restrict_toWOT hbound,
      ContinuousLinearMapWOT.ofCLM_injective.comp (toCLM_injective.comp Subtype.val_injective)⟩
  exact (hf.codRestrict _ hmem).metrizableSpace

end TauCeti.ContinuousLinearMapUltraweak

namespace TauCeti.ContinuousLinearMapUltraweak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H]

/-- On an infinite-dimensional separable Hilbert space, every positive contraction is the
ultraweak limit of a sequence of orthogonal projections. -/
theorem exists_seq_isStarProjection_tendsto (hH : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : A ∈ Icc 0 1) :
    ∃ P : ℕ → H →L[ℂ] H, (∀ n, IsStarProjection (P n)) ∧
      Tendsto (fun n => ofCLM (P n)) atTop (𝓝 (ofCLM A)) := by
  let s : Set (H →L[ℂ] H) := {P | IsStarProjection P}
  have hb : Bornology.IsBounded (Icc (0 : H →L[ℂ] H) 1) :=
    Metric.isBounded_closedBall (x := (0 : H →L[ℂ] H)) (r := 1) |>.subset
      fun T hT => mem_closedBall_zero_iff.mpr
        ((CStarAlgebra.norm_le_one_iff_of_nonneg T hT.1).2 hT.2)
  have := metrizableSpace_image_of_isBounded hb
  have hmem : ofCLM A ∈ closure (ofCLM '' s) := by
    rw [closure_isStarProjection_eq_positive_contractions hH]
    exact mem_image_of_mem _ hA
  let a : ofCLM '' Icc (0 : H →L[ℂ] H) 1 := ⟨ofCLM A, mem_image_of_mem _ hA⟩
  let p : s → ofCLM '' Icc (0 : H →L[ℂ] H) 1 :=
    fun P => ⟨ofCLM P.val, mem_image_of_mem _ P.property.mem_Icc⟩
  have hap : a ∈ closure (range p) := by
    have hp : Subtype.val ∘ p = s.domRestrict ofCLM := rfl
    rwa [closure_subtype, ← range_comp, hp, range_domRestrict]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hap
  choose v hv using hu
  refine ⟨fun n => (v n).val, fun n => (v n).property, ?_⟩
  exact tendsto_subtype_rng.mp (hlim.congr fun n => (hv n).symm)

end TauCeti.ContinuousLinearMapUltraweak
