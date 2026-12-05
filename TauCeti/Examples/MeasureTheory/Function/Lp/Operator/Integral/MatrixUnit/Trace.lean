/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.Function.Lp.Operator.Integral.MatrixUnit.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace

/-!
# The trace formula for matrix units on a two-point space

On `Fin 2` with counting measure, the kernel `1_{(i, j)}` is the matrix unit `E_{ij}`
(`TauCeti.Examples.matrixUnitKernel`). These Checks test the conventions of the trace formula
`Tr (T_{K₁} T_{K₂}) = ∫ K₁ (x, y) K₂ (y, x)` (`TauCeti.trace_integralOperatorL2_comp`) and of
the adjoint kernel (`TauCeti.adjointKernel`):

* `Tr (E₀₁ E₁₀) = 1 = k_{E₀₁} (0, 1) k_{E₁₀} (1, 0)`
  (`TauCeti.Examples.trace_integralOperatorL2_matrixUnitKernel_comp`);
* the adjoint kernel of `E_{ij}` is the kernel `1_{(j, i)}` of `E_{ji}`
  (`TauCeti.Examples.adjointKernel_matrixUnitKernel`), and the Hilbert–Schmidt pairing
  `Tr (E₀₁† E₁₀)` is `0`
  (`TauCeti.Examples.trace_adjoint_integralOperatorL2_matrixUnitKernel_comp`): the bilinear
  pairing of the trace formula and the sesquilinear Hilbert–Schmidt pairing differ;
* for `A = i E₀₁` the adjoint kernel is `-i 1_{(1, 0)}`
  (`TauCeti.Examples.adjointKernel_I_smul_matrixUnitKernel`), and `Tr (A E₁₀) = i`
  (`TauCeti.Examples.trace_integralOperatorL2_I_smul_matrixUnitKernel_comp`). This is
  `Tr (A E₁₀) = ⟪k_{A†}, k_{E₁₀}⟫` with `k_{A†} = -i 1_{(1, 0)}`; an adjoint kernel without the
  conjugation, `i 1_{(1, 0)}`, would give `⟪i 1_{(1, 0)}, 1_{(1, 0)}⟫ = conj i = -i` instead.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti.Examples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Check: the trace formula for matrix units.** `Tr (E₀₁ E₁₀) = 1`. -/
theorem trace_integralOperatorL2_matrixUnitKernel_comp :
    (integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 0 1) ∘L
      integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 1 0)).trace = 1 := by
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [Measure.count_prod_count_real_singleton, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- **Check: the adjoint kernel of a matrix unit.** The conjugate transpose of `1_{(i, j)}` is
`1_{(j, i)}`, in `Lᵖ` for every exponent `p`. -/
theorem adjointKernel_matrixUnitKernel {p : ℝ≥0∞} (i j : Fin 2) :
    adjointKernel (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _) = matrixUnitKernel 𝕜 j i := by
  refine Lp.ext (ae_iff_of_countable.2 fun z _ ↦ ?_)
  rw [ae_iff_of_countable.1 (coeFn_adjointKernel _) z (by simp)]
  by_cases h : z = (j, i) <;> simp [h, Prod.swap_eq_iff_eq_swap]

/-- **Check: the Hilbert–Schmidt pairing differs from the trace pairing.**
`Tr (E₀₁† E₁₀) = ⟪1_{(0, 1)}, 1_{(1, 0)}⟫ = 0`, while `Tr (E₀₁ E₁₀) = 1`
(`TauCeti.Examples.trace_integralOperatorL2_matrixUnitKernel_comp`). -/
theorem trace_adjoint_integralOperatorL2_matrixUnitKernel_comp :
    (ContinuousLinearMap.adjoint
        (integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 0 1)) ∘L
      integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 1 0)).trace = 0 := by
  rw [trace_adjoint_integralOperatorL2_comp, L2.inner_def, integral_fintype .of_finite]
  simp

/-- **Check: the adjoint kernel conjugates scalars.** For `A = i E₀₁`, the conjugate transpose
kernel is `-i 1_{(1, 0)}`; the general statement is `TauCeti.adjointKernel_smul`. -/
theorem adjointKernel_I_smul_matrixUnitKernel :
    adjointKernel (Complex.I • (matrixUnitKernel ℂ 0 1 : Lp ℂ 2 _)) =
      -Complex.I • matrixUnitKernel ℂ 1 0 := by
  rw [adjointKernel_smul, adjointKernel_matrixUnitKernel, Complex.conj_I]

/-- **Check: the trace formula with a complex coefficient.** For `A = i E₀₁`,
`Tr (A E₁₀) = i = k_A (0, 1) k_{E₁₀} (1, 0)`. -/
theorem trace_integralOperatorL2_I_smul_matrixUnitKernel_comp :
    (integralOperatorL2 Measure.count Measure.count (Complex.I • matrixUnitKernel ℂ 0 1) ∘L
      integralOperatorL2 Measure.count Measure.count (matrixUnitKernel ℂ 1 0)).trace =
      Complex.I := by
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [Measure.count_prod_count_real_singleton, Fintype.sum_prod_type, Fin.sum_univ_two]

end TauCeti.Examples
