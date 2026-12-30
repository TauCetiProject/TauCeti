/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace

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
