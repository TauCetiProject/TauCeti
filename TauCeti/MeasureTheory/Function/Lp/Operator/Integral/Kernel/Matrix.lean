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

On `Fin 2` with counting measure, the kernel `1_{(0, 1)}` has the single nonzero matrix
coefficient `⟪δ_0, T δ_1⟫ = 1`: it gives the matrix unit `E₀₁`, with `E₀₁ δ_1 = δ_0`, not its
transpose.

## Main declarations

* `TauCeti.SchattenClass.inner_indicatorConstLp_apply`: `⟪1_s, A 1_t⟫ = ∫_{s × t} k_A` for a
  Hilbert–Schmidt operator `A`.
* `TauCeti.SchattenClass.kernel_apply_eq_inner`: the matrix formula `k_A(i, j) = ⟪δ_i, A δ_j⟫`.
* `TauCeti.matrixUnitKernel`, `TauCeti.matrixUnitKernel_apply`: the matrix-unit kernels
  `1_{(a, b)}` on `Fin 2`.
* `TauCeti.inner_countHilbertBasis_integralOperatorL2_matrixUnitKernel`: the Check with the
  matrix unit `E₀₁`.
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

variable (𝕜) in
/-- The kernel `1_{(a, b)}` on `Fin 2 × Fin 2` with counting measure. -/
def matrixUnitKernel (a b : Fin 2) :
    Lp 𝕜 2 ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))) :=
  indicatorConstLp 2 (measurableSet_singleton (a, b)) (by simp) 1

/-- The kernel `1_{(a, b)}` takes the value `1` at `(a, b)` and `0` elsewhere. -/
theorem matrixUnitKernel_apply (a b : Fin 2) (z : Fin 2 × Fin 2) :
    matrixUnitKernel 𝕜 a b z = if z = (a, b) then 1 else 0 := by
  rw [matrixUnitKernel, ae_iff_of_countable.1 indicatorConstLp_coeFn z (by simp)]
  by_cases h : z = (a, b) <;> simp [h]

/-- **Check: the matrix unit.** On `Fin 2` with counting measure, the kernel `1_{(0, 1)}` has the
matrix coefficients `⟪δ_i, T δ_j⟫ = 1` for `(i, j) = (0, 1)` and `0` otherwise: it gives the
matrix unit `E₀₁` (`E₀₁ δ_1 = δ_0`), while the transposed convention would give `E₁₀`. -/
theorem inner_countHilbertBasis_integralOperatorL2_matrixUnitKernel (i j : Fin 2) :
    ⟪L2.countHilbertBasis 𝕜 (Fin 2) i,
        integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 0 1)
          (L2.countHilbertBasis 𝕜 (Fin 2) j)⟫_𝕜 =
      if (i, j) = (0, 1) then 1 else 0 := by
  rw [inner_countHilbertBasis_integralOperatorL2, matrixUnitKernel_apply]

end TauCeti
