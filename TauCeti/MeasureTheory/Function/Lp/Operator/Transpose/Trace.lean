/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.CompletelyBounded
public import TauCeti.MeasureTheory.Function.Lp.Operator.Transpose.Schatten
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace

/-!
# The transpose is its own dual for the trace pairing

Let `μ` and `ν` be σ-finite measures, and let `Aᵀ : L²(μ) → L²(ν)` be the transpose of a
Hilbert–Schmidt operator `A : L²(ν) → L²(μ)`, the operator with the flipped kernel `k_A (y, x)`.
For Hilbert–Schmidt operators `A, B : L²(ν) → L²(μ)`,

`Tr (Aᵀ B) = Tr (A Bᵀ)`

(`TauCeti.SchattenClass.trace_l2Transposeₗᵢ_comp`), because by
`TauCeti.trace_integralOperatorL2_comp` both sides are the integral of `k_A k_B`. So the transpose
map `t(A) = Aᵀ` is its own transpose for the trace pairing. By trace duality its completely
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

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-- **The transpose is its own dual**: `Tr (Aᵀ B) = Tr (A Bᵀ)` for Hilbert–Schmidt operators
`A, B : L²(ν) → L²(μ)`. -/
theorem SchattenClass.trace_l2Transposeₗᵢ_comp (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    ((l2Transposeₗᵢ 2 μ ν A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      (A.toContinuousLinearMap ∘L (l2Transposeₗᵢ 2 μ ν B).toContinuousLinearMap).trace := by
  conv_lhs => rw [← integralOperatorL2_kernel (l2Transposeₗᵢ 2 μ ν A),
    ← integralOperatorL2_kernel B, trace_integralOperatorL2_comp, kernel_l2Transposeₗᵢ]
  conv_rhs => rw [← integralOperatorL2_kernel (l2Transposeₗᵢ 2 μ ν B),
    ← integralOperatorL2_kernel A, trace_integralOperatorL2_comp, kernel_l2Transposeₗᵢ,
    ← integral_prod_swap]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_swapKernel A.kernel, coeFn_swapKernel B.kernel] with z hA hB
  rw [hA, Prod.swap_swap, hB]

/-- **The completely bounded norms of the transpose at conjugate exponents agree**:
`‖t‖_{cb,p} = ‖t‖_{cb,q}` for `t(A) = Aᵀ` and `1/p + 1/q = 1`. -/
theorem schattenMapCbNorm_l2Transposeₗᵢ_eq_of_holderConjugate (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [p.HolderConjugate q] :
    schattenMapCbNorm p (SchattenClass.l2Transposeₗᵢ (𝕜 := 𝕜) 2 μ ν).toLinearEquiv.toLinearMap =
      schattenMapCbNorm q
        (SchattenClass.l2Transposeₗᵢ (𝕜 := 𝕜) 2 μ ν).toLinearEquiv.toLinearMap :=
  schattenMapCbNorm_eq_of_trace_comp_eq p q SchattenClass.trace_l2Transposeₗᵢ_comp

end TauCeti
