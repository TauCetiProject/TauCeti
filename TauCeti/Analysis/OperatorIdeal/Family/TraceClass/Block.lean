/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# The trace of a block matrix of operators

Let `E` be a Hilbert space and `ι` a finite index type. A trace-class operator `T` on the Hilbert
sum `E^ι` is an `ι × ι` block matrix of operators `T_{ij}` on `E`
(`ContinuousLinearMap.piLpEntry`), and its trace is the sum of the traces of its diagonal blocks,

`Tr T = ∑ᵢ Tr T_{ii}`

(`ContinuousLinearMap.trace_eq_sum_trace_piLpEntry`). The blocks of a trace-class operator between
Hilbert sums are trace class (`ContinuousLinearMap.piLpEntry_mem_traceClass`), because the
trace-class operators are stable under composition with bounded operators on both sides
(`ContinuousLinearMap.comp_comp_mem_traceClass`).

If `E` is the Hilbert sum of an arbitrary family of Hilbert spaces, the trace of `T` is likewise the
sum of the traces of the diagonal blocks, which are the compressions of `T` to the summands
(`IsHilbertSum.hasSum_trace`). For closed subspaces that `T` preserves, these are the traces of the
restrictions of `T` (`IsHilbertSum.hasSum_trace_restrict`). If `T` takes its values in one closed
subspace `W`, its trace is that of its restriction to `W`
(`ContinuousLinearMap.trace_restrict_eq_of_forall_mem`). An operator with values in `W` that
vanishes on `Wᗮ` is trace class exactly when its restriction to `W` is
(`ContinuousLinearMap.restrict_mem_traceClass_iff`).

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 3.
-/

public section

open TauCeti TauCeti.OperatorIdealFamily

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [Fintype ι]

/-- The blocks of a trace-class operator between Hilbert sums, possibly over different index types,
are trace class. -/
theorem piLpEntry_mem_traceClass {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F)}
    (hT : T ∈ ((traceClass 𝕜).operatorGauge _ _).finiteSubmodule) (i : ι) (j : κ) :
    T.piLpEntry i j ∈ ((traceClass 𝕜).operatorGauge E F).finiteSubmodule := by
  rw [piLpEntry_def]
  exact comp_comp_mem_traceClass _ hT _

/-- **The trace of a block matrix** is the sum of the traces of its diagonal blocks:
`Tr T = ∑ᵢ Tr T_{ii}` for a trace-class operator `T` on `E^ι`. -/
theorem trace_eq_sum_trace_piLpEntry [DecidableEq ι]
    {T : PiLp 2 (fun _ : ι ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ E)}
    (hT : T ∈ ((traceClass 𝕜).operatorGauge _ _).finiteSubmodule) :
    T.trace = ∑ i, (T.piLpEntry i i).trace := by
  -- `T = ∑ᵢ sᵢ (pᵢ T)` for the coordinate inclusions `sᵢ` and projections `pᵢ`, and
  -- `Tr (sᵢ (pᵢ T)) = Tr (pᵢ T sᵢ)`.
  have hproj (i : ι) : PiLp.proj 2 (fun _ : ι ↦ E) i ∘L T ∈
      ((traceClass 𝕜).operatorGauge _ _).finiteSubmodule := by
    simpa using comp_comp_mem_traceClass (PiLp.proj 2 (fun _ : ι ↦ E) i) hT (.id 𝕜 _)
  have hsum : T = ∑ i, PiLp.singleCLM 2 𝕜 (fun _ : ι ↦ E) i ∘L
      (PiLp.proj 2 (fun _ : ι ↦ E) i ∘L T) := by
    simp_rw [← comp_assoc, ← finsetSum_comp, PiLp.sum_singleCLM_comp_proj, id_comp]
  conv_lhs => rw [hsum]
  rw [trace_sum _ fun i _ ↦ by
    simpa using comp_comp_mem_traceClass (PiLp.singleCLM 2 𝕜 (fun _ : ι ↦ E) i) (hproj i)
      (.id 𝕜 _)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [trace_comp_comm _ (hproj i), piLpEntry_def, comp_assoc]

end ContinuousLinearMap

/-- **The trace along a Hilbert sum.** If `E` is the Hilbert sum of the spaces `F i` along the
isometries `V i`, the traces of the compressions `(V i)† T (V i)` of a trace-class operator `T` on
`E` sum to the trace of `T`. -/
theorem IsHilbertSum.hasSum_trace {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace 𝕜 (F i)] [∀ i, CompleteSpace (F i)] {V : ∀ i, F i →ₗᵢ[𝕜] E}
    (hV : IsHilbertSum 𝕜 F V) {T : E →L[𝕜] E}
    (hT : T ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule) :
    HasSum (fun i ↦ (T.compression (V i).toContinuousLinearMap).trace) T.trace := by
  choose w b _ using fun i ↦ exists_hilbertBasis 𝕜 (F i)
  refine (ContinuousLinearMap.hasSum_inner_apply_trace (hV.collectedHilbertBasis b) hT).sigma
    fun i ↦ ?_
  have hTi : T.compression (V i).toContinuousLinearMap ∈
      ((traceClass 𝕜).operatorGauge (F i) (F i)).finiteSubmodule := by
    rw [ContinuousLinearMap.compression_def]
    exact ContinuousLinearMap.comp_comp_mem_traceClass _ hT _
  simpa [ContinuousLinearMap.inner_compression_apply, -ContinuousLinearMap.compression_apply] using
    ContinuousLinearMap.hasSum_inner_apply_trace (b i) hTi

/-- **The trace along invariant subspaces.** If a Hilbert space is the Hilbert sum of closed
subspaces `W i` preserved by a trace-class operator `T`, the traces of the restrictions of `T` to
the `W i` sum to the trace of `T`. -/
theorem IsHilbertSum.hasSum_trace_restrict {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {W : ι → Submodule 𝕜 E} [∀ i, CompleteSpace (W i)]
    (hW : IsHilbertSum 𝕜 (fun i ↦ W i) fun i ↦ (W i).subtypeₗᵢ) {T : E →L[𝕜] E}
    (hT : T ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule)
    (hTW : ∀ i, ∀ x ∈ W i, T x ∈ W i) :
    HasSum (fun i ↦ (T.restrict (hTW i)).trace) T.trace := by
  have h (i : ι) :
      T.compression (W i).subtypeₗᵢ.toContinuousLinearMap = T.restrict (hTW i) := by
    ext w
    rw [Submodule.subtypeₗᵢ_toContinuousLinearMap,
      T.coe_compression_subtypeL_apply (W i) w (hTW i w w.property),
      ContinuousLinearMap.coe_restrict_apply]
  simpa only [h] using hW.hasSum_trace hT

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {W : Submodule 𝕜 E} [CompleteSpace W] {T : E →L[𝕜] E}

/-- The restriction of a trace-class operator to a closed subspace that it preserves is trace
class. -/
theorem restrict_mem_traceClass (hT : T ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule)
    (hTW : ∀ x ∈ W, T x ∈ W) :
    T.restrict hTW ∈ ((traceClass 𝕜).operatorGauge W W).finiteSubmodule := by
  convert comp_comp_mem_traceClass W.orthogonalProjectionOnto hT W.subtypeL using 1
  ext x
  simp [Submodule.starProjection_eq_self_iff.2 (hTW x x.property)]

/-- If an operator takes its values in a closed subspace `W` and vanishes on `Wᗮ`, then it is trace
class exactly when its restriction to `W` is. -/
theorem restrict_mem_traceClass_iff (hTW : ∀ x, T x ∈ W) (h0 : ∀ x ∈ Wᗮ, T x = 0) :
    T.restrict (fun x _ ↦ hTW x) ∈ ((traceClass 𝕜).operatorGauge W W).finiteSubmodule ↔
      T ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ restrict_mem_traceClass hT _⟩
  convert comp_comp_mem_traceClass W.subtypeL hT W.orthogonalProjectionOnto using 1
  ext x
  have h := h0 _ (W.sub_starProjection_mem_orthogonal x)
  simpa [sub_eq_zero] using h

/-- The trace of a trace-class operator with values in a closed subspace `W` is the trace of its
restriction to `W`. -/
theorem trace_restrict_eq_of_forall_mem
    (hT : T ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule) (hTW : ∀ x, T x ∈ W) :
    (T.restrict fun x _ ↦ hTW x).trace = T.trace := by
  have hT' : T.codRestrict W hTW ∈ ((traceClass 𝕜).operatorGauge E W).finiteSubmodule := by
    convert comp_comp_mem_traceClass W.orthogonalProjectionOnto hT (.id 𝕜 E) using 1
    ext x
    simp [Submodule.starProjection_eq_self_iff.2 (hTW x)]
  rw [restrict_eq_domRestrict_codRestrict, domRestrict, ← trace_comp_comm W.subtypeL hT',
    subtypeL_comp_codRestrict]

end ContinuousLinearMap
