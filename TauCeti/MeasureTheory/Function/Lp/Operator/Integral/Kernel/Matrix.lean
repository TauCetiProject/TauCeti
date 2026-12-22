/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary

/-!
# Matrix coefficients of Hilbert–Schmidt operators

For a Hilbert–Schmidt operator `A` with kernel `k_A ∈ L²(μ ⊗ ν)` and measurable sets `s`, `t` of
finite measure, the coefficient of `A` between the indicators of `t` and `s` is the integral of
`k_A` over the rectangle `s × t`: `⟪1_s, A 1_t⟫ = ∫_{s × t} k_A`. For counting measures this is
the matrix formula: the kernel of a Hilbert–Schmidt operator `A` between `L²` spaces of counting
measures is its matrix, `k_A(i, j) = ⟪δ_i, A δ_j⟫`, where `δ_i` is the point mass of
`MeasureTheory.L2.countHilbertBasis`. Both are the Hilbert–Schmidt forms of the integral-operator
formulas `TauCeti.inner_indicatorConstLp_integralOperatorL2` and
`TauCeti.inner_countHilbertBasis_integralOperatorL2`.

## Main declarations

* `TauCeti.SchattenClass.inner_indicatorConstLp_apply`: `⟪1_s, A 1_t⟫ = ∫_{s × t} k_A` for a
  Hilbert–Schmidt operator `A`.
* `TauCeti.SchattenClass.kernel_apply_eq_inner`: the matrix formula `k_A(i, j) = ⟪δ_i, A δ_j⟫`.
* `TauCeti.SchattenClass.ext_inner_countHilbertBasis`: a Hilbert–Schmidt operator between counting
  measures is determined by its matrix.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

/-- **Coefficients of a Hilbert–Schmidt operator between indicators.** For `A ∈ S₂` and
measurable sets `s`, `t` of finite measure, `⟪1_s, A 1_t⟫ = ∫_{s × t} k_A`. -/
theorem SchattenClass.inner_indicatorConstLp_apply [SigmaFinite μ] [SigmaFinite ν]
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t) (hνt : ν t ≠ ∞) :
    ⟪indicatorConstLp 2 hs hμs (1 : 𝕜),
        A.toContinuousLinearMap (indicatorConstLp 2 ht hνt (1 : 𝕜))⟫_𝕜 =
      ∫ z in s ×ˢ t, kernel A z ∂μ.prod ν := by
  rw [← integralOperatorL2_kernel, inner_indicatorConstLp_integralOperatorL2]

/-- **The kernel of a Hilbert–Schmidt operator between counting measures is its matrix.**
`k_A(i, j) = ⟪δ_i, A δ_j⟫`. -/
theorem SchattenClass.kernel_apply_eq_inner {ι κ : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Countable κ]
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) (i : ι) (j : κ) :
    kernel A (i, j) =
      ⟪L2.countHilbertBasis 𝕜 ι i, A.toContinuousLinearMap (L2.countHilbertBasis 𝕜 κ j)⟫_𝕜 := by
  rw [← integralOperatorL2_kernel, inner_countHilbertBasis_integralOperatorL2]

/-- **A Hilbert–Schmidt operator between counting measures is determined by its matrix.** -/
theorem SchattenClass.ext_inner_countHilbertBasis {ι κ : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {A B : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))}
    (h : ∀ i j, ⟪L2.countHilbertBasis 𝕜 ι i,
        A.toContinuousLinearMap (L2.countHilbertBasis 𝕜 κ j)⟫_𝕜 =
      ⟪L2.countHilbertBasis 𝕜 ι i, B.toContinuousLinearMap (L2.countHilbertBasis 𝕜 κ j)⟫_𝕜) :
    A = B := by
  refine OperatorGauge.Carrier.ext (ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (L2.countHilbertBasis 𝕜 κ).dense_span) ?_)
  rintro _ ⟨j, rfl⟩
  refine (L2.countHilbertBasis 𝕜 ι).repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h]

end TauCeti
