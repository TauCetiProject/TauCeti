/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace

/-!
# The trace formula for matrix units on a two-point space

On `Fin 2` with counting measure, the kernel `1_{(i, j)}` is the matrix unit `E_{ij}`
(`TauCeti.Examples.unitKernel`). These Checks of SchattenClassesAndSchurMultipliers §2.2 test
the conventions of the trace formula `Tr (T_{K₁} T_{K₂}) = ∫ K₁ (x, y) K₂ (y, x)`
(`TauCeti.trace_integralOperatorL2_comp`) and of the adjoint kernel
(`TauCeti.adjointKernel`):

* `Tr (E₀₁ E₁₀) = 1 = k_{E₀₁} (0, 1) k_{E₁₀} (1, 0)`
  (`TauCeti.Examples.trace_unitKernel_comp`);
* the adjoint kernel of `E₀₁` is that of `E₁₀` (`TauCeti.Examples.adjointKernel_unitKernel`),
  and the Hilbert–Schmidt pairing `Tr (E₀₁† E₁₀)` is `0`
  (`TauCeti.Examples.trace_adjoint_unitKernel_comp`): the bilinear pairing of the trace formula
  and the sesquilinear Hilbert–Schmidt pairing differ;
* for `A = i E₀₁` the adjoint kernel is `-i 1_{(1, 0)}`
  (`TauCeti.Examples.adjointKernel_I_smul_unitKernel`), and `Tr (A E₁₀) = i`
  (`TauCeti.Examples.trace_I_smul_unitKernel_comp`); an adjoint kernel without the conjugation
  would give `-i`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti.Examples

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The matrix unit kernel `1_{(i, j)}` on `Fin 2 × Fin 2` with counting measure. -/
def unitKernel (i j : Fin 2) :
    Lp 𝕜 2 ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))) :=
  indicatorConstLp 2 (measurableSet_singleton (i, j)) (by simp) 1

/-- The matrix unit kernel `1_{(i, j)}` is `1` at `(i, j)` and `0` elsewhere. -/
theorem unitKernel_apply (i j : Fin 2) (p : Fin 2 × Fin 2) :
    unitKernel 𝕜 i j p = if p = (i, j) then 1 else 0 := by
  rw [unitKernel, ae_iff_of_countable.1 indicatorConstLp_coeFn p (by simp)]
  by_cases h : p = (i, j) <;> simp [h]

/-- **Check: the trace formula for matrix units.** `Tr (E₀₁ E₁₀) = 1`. -/
theorem trace_unitKernel_comp :
    (integralOperatorL2 Measure.count Measure.count (unitKernel 𝕜 0 1) ∘L
      integralOperatorL2 Measure.count Measure.count (unitKernel 𝕜 1 0)).trace = 1 := by
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [unitKernel_apply, Measure.count_prod_count_real_singleton, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- **Check: the adjoint kernel of a matrix unit.** The conjugate transpose of `1_{(0, 1)}` is
`1_{(1, 0)}`. -/
theorem adjointKernel_unitKernel : adjointKernel (unitKernel 𝕜 0 1) = unitKernel 𝕜 1 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_adjointKernel (unitKernel 𝕜 0 1)] with p hp
  rw [hp, unitKernel_apply, unitKernel_apply]
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp

/-- **Check: the Hilbert–Schmidt pairing differs from the trace pairing.**
`Tr (E₀₁† E₁₀) = ⟪1_{(0, 1)}, 1_{(1, 0)}⟫ = 0`, while `Tr (E₀₁ E₁₀) = 1`
(`TauCeti.Examples.trace_unitKernel_comp`). -/
theorem trace_adjoint_unitKernel_comp :
    (ContinuousLinearMap.adjoint
        (integralOperatorL2 Measure.count Measure.count (unitKernel 𝕜 0 1)) ∘L
      integralOperatorL2 Measure.count Measure.count (unitKernel 𝕜 1 0)).trace = 0 := by
  rw [trace_adjoint_integralOperatorL2_comp, L2.inner_def, integral_fintype .of_finite]
  simp [unitKernel_apply]

/-- The kernel `c • 1_{(i, j)}` is `c` at `(i, j)` and `0` elsewhere. -/
theorem smul_unitKernel_apply (c : 𝕜) (i j : Fin 2) (p : Fin 2 × Fin 2) :
    (c • unitKernel 𝕜 i j) p = if p = (i, j) then c else 0 := by
  rw [ae_iff_of_countable.1 (Lp.coeFn_smul c (unitKernel 𝕜 i j)) p (by simp), Pi.smul_apply,
    unitKernel_apply]
  split_ifs <;> simp

/-- **Check: the adjoint kernel is conjugate linear.** For `A = i E₀₁`, the conjugate transpose
kernel is `-i 1_{(1, 0)}`. -/
theorem adjointKernel_I_smul_unitKernel :
    adjointKernel (Complex.I • unitKernel ℂ 0 1) = -Complex.I • unitKernel ℂ 1 0 := by
  rw [adjointKernel_smul, adjointKernel_unitKernel, Complex.conj_I]

/-- **Check: the trace formula with a complex coefficient.** For `A = i E₀₁`,
`Tr (A E₁₀) = i = k_A (0, 1) k_{E₁₀} (1, 0)`. -/
theorem trace_I_smul_unitKernel_comp :
    (integralOperatorL2 Measure.count Measure.count (Complex.I • unitKernel ℂ 0 1) ∘L
      integralOperatorL2 Measure.count Measure.count (unitKernel ℂ 1 0)).trace = Complex.I := by
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [smul_unitKernel_apply, unitKernel_apply, Measure.count_prod_count_real_singleton,
    Fintype.sum_prod_type, Fin.sum_univ_two]

end TauCeti.Examples
