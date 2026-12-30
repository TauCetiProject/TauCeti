/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.CompletelyBounded
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import TauCeti.MeasureTheory.Function.Lp.Operator.Transpose.Schatten
import TauCeti.Analysis.InnerProductSpace.L2.Star
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Duality

/-!
# The transpose is its own dual for the trace pairing

Let `Aᵀ : L²(μ) → L²(ν)` be the transpose of a bounded operator `A : L²(ν) → L²(μ)`
(`ContinuousLinearMap.l2Transpose`), for arbitrary measures `μ` and `ν`. The trace is invariant
under the transpose, `Tr Tᵀ = Tr T` for `T` on `L²(μ)` (`ContinuousLinearMap.trace_l2Transpose`):
the transpose of `⟪u, ·⟫ v` is `⟪star v, ·⟫ star u` (`ContinuousLinearMap.l2Transpose_rankOne`), and
`⟪star v, star u⟫ = ⟪u, v⟫`. As `(Aᵀ B)ᵀ = Bᵀ A` and the trace pairing commutes, Hilbert–Schmidt
operators `A, B : L²(ν) → L²(μ)` satisfy

`Tr (Aᵀ B) = Tr (A Bᵀ)`

(`TauCeti.SchattenClass.trace_l2Transposeₗᵢ_comp`). So the transpose map `t(A) = Aᵀ` is its own
transpose for the trace pairing. By trace duality its completely
bounded norms at conjugate exponents `p` and `q` agree, `‖t‖_{cb,p} = ‖t‖_{cb,q}`
(`TauCeti.schattenMapCbNorm_l2Transposeₗᵢ_eq_of_holderConjugate`); in particular
`‖t‖_{cb,1} = ‖t‖_{cb,∞}`.

## References

* V. Lafforgue, M. de la Salle, *Non commutative Lp spaces without the completely bounded
  approximation property*, Duke Math. J. 160 (2011); arXiv 1004.2327v3.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

namespace ContinuousLinearMap

open InnerProductSpace TauCeti TauCeti.OperatorIdealFamily

/-- The transpose of an operator `L²(ν) → L²(μ)` is trace class exactly when the operator is. -/
theorem l2Transpose_mem_traceClass_iff {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} :
    l2Transpose T ∈ ((traceClass 𝕜).operatorGauge _ _).finiteSubmodule ↔
      T ∈ ((traceClass 𝕜).operatorGauge _ _).finiteSubmodule := by
  rw [mem_finiteSubmodule_traceClass_iff, mem_finiteSubmodule_traceClass_iff,
    funext (singularValue_l2Transpose T)]

/-- **The trace is invariant under the transpose**: `Tr Tᵀ = Tr T` for every bounded operator `T`
on `L²(μ)`. Outside the trace class both sides vanish. -/
@[simp]
theorem trace_l2Transpose (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) : (l2Transpose T).trace = T.trace := by
  by_cases hT : T ∈ ((traceClass 𝕜).operatorGauge _ _).finiteSubmodule
  · obtain ⟨κ, u, v, huv, -, hTuv⟩ := exists_hasSum_rankOne_of_mem_traceClass hT
    have hT' : HasSum (fun k ↦ rankOne 𝕜 (star (u k)) (star (v k))) (l2Transpose T) := by
      simpa [Function.comp_def] using hTuv.map l2Transposeₗᵢ l2Transposeₗᵢ.continuous
    rw [trace_eq_tsum_of_hasSum_rankOne (by simpa [mul_comm] using huv) hT',
      trace_eq_tsum_of_hasSum_rankOne huv hTuv]
    simp_rw [Lp.inner_star_star]
  · rw [trace_of_notMem hT, trace_of_notMem (l2Transpose_mem_traceClass_iff.not.2 hT)]

end ContinuousLinearMap

namespace TauCeti

/-- **The transpose is its own dual**: `Tr (Aᵀ B) = Tr (A Bᵀ)` for Hilbert–Schmidt operators
`A, B : L²(ν) → L²(μ)`. -/
theorem SchattenClass.trace_l2Transposeₗᵢ_comp (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    ((l2Transposeₗᵢ 2 μ ν A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      (A.toContinuousLinearMap ∘L (l2Transposeₗᵢ 2 μ ν B).toContinuousLinearMap).trace := by
  rw [← ContinuousLinearMap.trace_l2Transpose, ContinuousLinearMap.l2Transpose_comp,
    ← toContinuousLinearMap_l2Transposeₗᵢ, ← toContinuousLinearMap_l2Transposeₗᵢ,
    l2Transposeₗᵢ_l2Transposeₗᵢ, trace_comp_comm]

/-- **The completely bounded norms of the transpose at conjugate exponents agree**:
`‖t‖_{cb,p} = ‖t‖_{cb,q}` for `t(A) = Aᵀ` and `1/p + 1/q = 1`. -/
theorem schattenMapCbNorm_l2Transposeₗᵢ_eq_of_holderConjugate (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [p.HolderConjugate q] :
    schattenMapCbNorm p (SchattenClass.l2Transposeₗᵢ (𝕜 := 𝕜) 2 μ ν).toLinearEquiv.toLinearMap =
      schattenMapCbNorm q
        (SchattenClass.l2Transposeₗᵢ (𝕜 := 𝕜) 2 μ ν).toLinearEquiv.toLinearMap :=
  schattenMapCbNorm_eq_of_trace_comp_eq p q SchattenClass.trace_l2Transposeₗᵢ_comp

end TauCeti
