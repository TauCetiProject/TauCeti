/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Matrix
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace

/-!
# The trace formula for matrix units on a two-point space

On `Fin 2` with counting measure, the kernel `1_{(i, j)}` is the matrix unit `E_{ij}`
(`TauCeti.matrixUnitKernel`). These Checks test the conventions of the trace formula
`Tr (T_{K₁} T_{K₂}) = ∫ K₁ (x, y) K₂ (y, x)` (`TauCeti.trace_integralOperatorL2_comp`) and of
the adjoint kernel (`TauCeti.adjointKernel`):

* `Tr (E₀₁ E₁₀) = 1 = k_{E₀₁} (0, 1) k_{E₁₀} (1, 0)`
  (`TauCeti.Examples.trace_integralOperatorL2_matrixUnitKernel_comp`);
* the adjoint kernel of `E₀₁` is the kernel `1_{(1, 0)}` of `E₁₀`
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
  simp [matrixUnitKernel_apply, Measure.count_prod_count_real_singleton, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- **Check: the adjoint kernel of a matrix unit.** The conjugate transpose of `1_{(0, 1)}` is
`1_{(1, 0)}`. -/
theorem adjointKernel_matrixUnitKernel :
    adjointKernel (matrixUnitKernel 𝕜 0 1) = matrixUnitKernel 𝕜 1 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_adjointKernel (matrixUnitKernel 𝕜 0 1)] with p hp
  rw [hp, matrixUnitKernel_apply, matrixUnitKernel_apply]
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp

/-- **Check: the Hilbert–Schmidt pairing differs from the trace pairing.**
`Tr (E₀₁† E₁₀) = ⟪1_{(0, 1)}, 1_{(1, 0)}⟫ = 0`, while `Tr (E₀₁ E₁₀) = 1`
(`TauCeti.Examples.trace_integralOperatorL2_matrixUnitKernel_comp`). -/
theorem trace_adjoint_integralOperatorL2_matrixUnitKernel_comp :
    (ContinuousLinearMap.adjoint
        (integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 0 1)) ∘L
      integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 1 0)).trace = 0 := by
  rw [trace_adjoint_integralOperatorL2_comp, L2.inner_def, integral_fintype .of_finite]
  simp [matrixUnitKernel_apply]

/-- The kernel `c • 1_{(i, j)}` is `c` at `(i, j)` and `0` elsewhere. -/
theorem smul_matrixUnitKernel_apply (c : 𝕜) (i j : Fin 2) (p : Fin 2 × Fin 2) :
    (c • matrixUnitKernel 𝕜 i j) p = if p = (i, j) then c else 0 := by
  rw [ae_iff_of_countable.1 (Lp.coeFn_smul c (matrixUnitKernel 𝕜 i j)) p (by simp),
    Pi.smul_apply, matrixUnitKernel_apply]
  split_ifs <;> simp

/-- **Check: the adjoint kernel conjugates scalars.** For `A = i E₀₁`, the conjugate transpose
kernel is `-i 1_{(1, 0)}`; the general statement is `TauCeti.adjointKernel_smul`. -/
theorem adjointKernel_I_smul_matrixUnitKernel :
    adjointKernel (Complex.I • matrixUnitKernel ℂ 0 1) = -Complex.I • matrixUnitKernel ℂ 1 0 := by
  rw [adjointKernel_smul, adjointKernel_matrixUnitKernel, Complex.conj_I]

/-- **Check: the trace formula with a complex coefficient.** For `A = i E₀₁`,
`Tr (A E₁₀) = i = k_A (0, 1) k_{E₁₀} (1, 0)`. -/
theorem trace_integralOperatorL2_I_smul_matrixUnitKernel_comp :
    (integralOperatorL2 Measure.count Measure.count (Complex.I • matrixUnitKernel ℂ 0 1) ∘L
      integralOperatorL2 Measure.count Measure.count (matrixUnitKernel ℂ 1 0)).trace =
      Complex.I := by
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [smul_matrixUnitKernel_apply, matrixUnitKernel_apply,
    Measure.count_prod_count_real_singleton, Fintype.sum_prod_type, Fin.sum_univ_two]

end TauCeti.Examples
