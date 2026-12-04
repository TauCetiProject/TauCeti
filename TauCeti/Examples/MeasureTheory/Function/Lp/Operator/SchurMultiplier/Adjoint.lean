/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.Function.Lp.Operator.Integral.MatrixUnit.Trace
public import TauCeti.Examples.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Adjoint

/-!
# Examples: the two adjoints of a Schur multiplier

On `Fin 2` with counting measure, let `M = 1_{(0, 1)}`, the matrix unit kernel
`TauCeti.Examples.matrixUnitKernel` in `L^∞`, and let `E_{ab}` be the matrix unit
`TauCeti.Examples.SchurMultiplier.matrixUnit` with kernel `1_{(a, b)}`, so that `E_{ab}† = E_{ba}`
(`TauCeti.Examples.SchurMultiplierAdjoint.adjoint_matrixUnit`).

* `S_M(E₀₁) = E₀₁`
  (`TauCeti.Examples.SchurMultiplierAdjoint.schurMultiplierOperator_matrixUnit`).
* The symbol is real, `star M = M`
  (`TauCeti.Examples.SchurMultiplierAdjoint.star_matrixUnitKernel`), so the adjoint of `S_M` for
  the Hilbert–Schmidt pairing is `S_M` itself
  (`TauCeti.Examples.SchurMultiplierAdjoint.trace_adjoint_schurMultiplierOperator_comp_self`).
* The conjugate transpose `M⋆` is `1_{(1, 0)}` (`TauCeti.Examples.adjointKernel_matrixUnitKernel`,
  at the exponent `∞`), and `S_{M⋆}(E₀₁) = 0`
  (`TauCeti.Examples.SchurMultiplierAdjoint.schurMultiplierOperator_adjointKernel`):
  the Hilbert–Schmidt adjoint `S_{star M}` and the multiplier `S_{M⋆}` of the operator adjoint are
  different maps.
* `S_M(E₀₁)† = E₁₀ = S_{M⋆}(E₁₀)`
  (`TauCeti.Examples.SchurMultiplierAdjoint.adjoint_schurMultiplierOperator_matrixUnit`).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples.SchurMultiplierAdjoint

open SchurMultiplier (matrixUnit kernel_matrixUnit)

local notation "μ₂" => (Measure.count : Measure (Fin 2))

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Check: `E_{ab}† = E_{ba}`.** -/
theorem adjoint_matrixUnit (a b : Fin 2) :
    (matrixUnit 𝕜 b a).toContinuousLinearMap =
      ContinuousLinearMap.adjoint (matrixUnit 𝕜 a b).toContinuousLinearMap := by
  rw [← SchattenClass.integralOperatorL2_kernel, ← SchattenClass.integralOperatorL2_kernel,
    adjoint_integralOperatorL2,
    kernel_matrixUnit, kernel_matrixUnit, adjointKernel_matrixUnitKernel]

/-- The Schur multiplier with symbol `1_{(c, d)}` sends `E_{ab}` to `E_{ab}` if
`(a, b) = (c, d)` and to `0` otherwise. -/
theorem schurMultiplierOperator_matrixUnitKernel_matrixUnit (a b c d : Fin 2) :
    schurMultiplierOperator (matrixUnitKernel 𝕜 c d) (matrixUnit 𝕜 a b) =
      if (a, b) = (c, d) then matrixUnit 𝕜 a b else 0 := by
  refine SchattenClass.kernel_injective (Lp.ext (ae_iff_of_countable.2 fun z _ ↦ ?_))
  rw [ae_iff_of_countable.1 (SchattenClass.kernel_schurMultiplierOperator_ae _ _) z (by simp)]
  beta_reduce
  rw [kernel_matrixUnit, matrixUnitKernel_apply, matrixUnitKernel_apply]
  by_cases hab : (a, b) = (c, d)
  · rw [ite_eq_left hab, kernel_matrixUnit, matrixUnitKernel_apply, ← hab]
    by_cases hz : z = (a, b) <;> simp [hz]
  · rw [ite_eq_right hab, SchattenClass.kernel_zero,
      ae_iff_of_countable.1 (Lp.coeFn_zero _ _ _) z (by simp)]
    by_cases hz : z = (a, b)
    · subst hz
      simp [hab]
    · simp [hz]

/-- **Check: `S_M(E₀₁) = E₀₁`** for `M = 1_{(0, 1)}`. -/
theorem schurMultiplierOperator_matrixUnit :
    schurMultiplierOperator (matrixUnitKernel 𝕜 0 1) (matrixUnit 𝕜 0 1) = matrixUnit 𝕜 0 1 := by
  rw [schurMultiplierOperator_matrixUnitKernel_matrixUnit, ite_eq_left rfl]

/-- The symbol `1_{(a, b)}` is real: `star 1_{(a, b)} = 1_{(a, b)}`, in `Lᵖ` for every
exponent `p`. -/
theorem star_matrixUnitKernel {p : ℝ≥0∞} (a b : Fin 2) :
    star (matrixUnitKernel 𝕜 a b : Lp 𝕜 p _) = matrixUnitKernel 𝕜 a b := by
  refine Lp.ext (ae_iff_of_countable.2 fun z _ ↦ ?_)
  rw [ae_iff_of_countable.1 (coeFn_star _) z (by simp), Pi.star_apply, matrixUnitKernel_apply]
  by_cases hz : z = (a, b) <;> simp [hz]

/-- **Check: the Hilbert–Schmidt adjoint of `S_M` is `S_M`** for the real symbol
`M = 1_{(0, 1)}`: `Tr ((S_M A)† B) = Tr (A† S_M B)`. -/
theorem trace_adjoint_schurMultiplierOperator_comp_self
    (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ₂) (Lp 𝕜 2 μ₂)) :
    (ContinuousLinearMap.adjoint
          (schurMultiplierOperator (matrixUnitKernel 𝕜 0 1) A).toContinuousLinearMap ∘L
        B.toContinuousLinearMap).trace =
      (ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L
        (schurMultiplierOperator (matrixUnitKernel 𝕜 0 1) B).toContinuousLinearMap).trace := by
  rw [trace_adjoint_schurMultiplierOperator_comp, star_matrixUnitKernel]

/-- **Check: `S_{M⋆}(E₀₁) = 0`** for `M = 1_{(0, 1)}`, so `S_{M⋆} ≠ S_{star M} = S_M`. -/
theorem schurMultiplierOperator_adjointKernel :
    schurMultiplierOperator (adjointKernel (matrixUnitKernel 𝕜 0 1)) (matrixUnit 𝕜 0 1) = 0 := by
  rw [adjointKernel_matrixUnitKernel, schurMultiplierOperator_matrixUnitKernel_matrixUnit,
    ite_eq_right (by decide)]

/-- **Check: `S_M(E₀₁)† = E₁₀ = S_{M⋆}(E₁₀)`** for `M = 1_{(0, 1)}`. -/
theorem adjoint_schurMultiplierOperator_matrixUnit :
    ContinuousLinearMap.adjoint
          (schurMultiplierOperator (matrixUnitKernel 𝕜 0 1)
            (matrixUnit 𝕜 0 1)).toContinuousLinearMap =
        (matrixUnit 𝕜 1 0).toContinuousLinearMap ∧
      schurMultiplierOperator (adjointKernel (matrixUnitKernel 𝕜 0 1)) (matrixUnit 𝕜 1 0) =
        matrixUnit 𝕜 1 0 := by
  refine ⟨by rw [schurMultiplierOperator_matrixUnit, adjoint_matrixUnit 0 1], ?_⟩
  rw [adjointKernel_matrixUnitKernel, schurMultiplierOperator_matrixUnitKernel_matrixUnit,
    ite_eq_left rfl]

end TauCeti.Examples.SchurMultiplierAdjoint
