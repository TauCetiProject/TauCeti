/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Adjoint

/-!
# Examples: the two adjoints of a Schur multiplier

On `Fin 2` with counting measure, let `M = 1_{(0, 1)}` and let `E_{ab}` be the matrix unit with
kernel `1_{(a, b)}`, so that `E₀₁† = E₁₀`
(`TauCeti.Examples.SchurMultiplierAdjoint.adjoint_matrixUnit_zero_one`).

* `S_M(E₀₁) = E₀₁` (`TauCeti.Examples.SchurMultiplierAdjoint.schurMultiplier_matrixUnit`).
* The symbol is real, `star M = M`, so the adjoint of `S_M` for the Hilbert–Schmidt pairing is
  `S_M` itself (`TauCeti.Examples.SchurMultiplierAdjoint.trace_adjoint_schurMultiplier_comp_self`).
* The conjugate transpose `M⋆` is `1_{(1, 0)}`
  (`TauCeti.Examples.SchurMultiplierAdjoint.schurSymbolAdjoint_symbol`), and
  `S_{M⋆}(E₀₁) = 0` (`TauCeti.Examples.SchurMultiplierAdjoint.schurMultiplier_schurSymbolAdjoint`):
  the Hilbert–Schmidt adjoint `S_{star M}` and the multiplier `S_{M⋆}` of the operator adjoint are
  different maps.
* `S_M(E₀₁)† = E₁₀ = S_{M⋆}(E₁₀)`
  (`TauCeti.Examples.SchurMultiplierAdjoint.adjoint_schurMultiplier_matrixUnit`).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples.SchurMultiplierAdjoint

local notation "μ₂" => (Measure.count : Measure (Fin 2))

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The symbol `1_{(a, b)}` on `Fin 2 × Fin 2`. -/
def symbol (a b : Fin 2) : Lp 𝕜 ∞ (Measure.prod μ₂ μ₂) :=
  linftyIndicator (Measure.prod μ₂ μ₂) 𝕜 {(a, b)} (measurableSet_singleton _)

theorem symbol_apply (a b : Fin 2) (z : Fin 2 × Fin 2) :
    symbol 𝕜 a b z = if z = (a, b) then 1 else 0 := by
  rw [symbol, ae_iff_of_countable.1 (coeFn_linftyIndicator _) z (by simp)]
  by_cases h : z = (a, b) <;> simp [h]

variable (𝕜) in
/-- The matrix unit `E_{ab}` on `Fin 2`, the Hilbert–Schmidt operator of the kernel
`1_{(a, b)}`. -/
def matrixUnit (a b : Fin 2) : SchattenClass 𝕜 2 (Lp 𝕜 2 μ₂) (Lp 𝕜 2 μ₂) :=
  kernelUnitary 𝕜 _ _ (matrixUnitKernel 𝕜 a b)

@[simp]
theorem kernel_matrixUnit (a b : Fin 2) :
    SchattenClass.kernel (matrixUnit 𝕜 a b) = matrixUnitKernel 𝕜 a b := by
  rw [matrixUnit, ← kernelUnitary_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The conjugate transpose of the kernel `1_{(a, b)}` is `1_{(b, a)}`. -/
theorem adjointKernel_matrixUnitKernel (a b : Fin 2) :
    adjointKernel (matrixUnitKernel 𝕜 a b) = matrixUnitKernel 𝕜 b a := by
  refine Lp.ext (ae_iff_of_countable.2 fun z _ ↦ ?_)
  rw [ae_iff_of_countable.1 (coeFn_adjointKernel _) z (by simp)]
  beta_reduce
  rw [matrixUnitKernel_apply, matrixUnitKernel_apply]
  by_cases h : z = (b, a)
  · subst h
    simp
  · rw [ite_eq_right fun h' ↦ h (by simpa using congrArg Prod.swap h'), ite_eq_right h, map_zero]

/-- **Check: `E_{ab}† = E_{ba}`.** -/
theorem adjoint_matrixUnit (a b : Fin 2) :
    (matrixUnit 𝕜 b a).toContinuousLinearMap =
      ContinuousLinearMap.adjoint (matrixUnit 𝕜 a b).toContinuousLinearMap := by
  rw [← SchattenClass.integralOperatorL2_kernel, ← SchattenClass.integralOperatorL2_kernel,
    adjoint_integralOperatorL2,
    kernel_matrixUnit, kernel_matrixUnit, adjointKernel_matrixUnitKernel]

/-- **Check: `E₀₁† = E₁₀`.** -/
theorem adjoint_matrixUnit_zero_one :
    (matrixUnit 𝕜 1 0).toContinuousLinearMap =
      ContinuousLinearMap.adjoint (matrixUnit 𝕜 0 1).toContinuousLinearMap :=
  adjoint_matrixUnit 0 1

/-- The Schur multiplier with symbol `1_{(c, d)}` sends `E_{ab}` to `E_{ab}` if
`(a, b) = (c, d)` and to `0` otherwise. -/
theorem schurMultiplier_symbol_matrixUnit (a b c d : Fin 2) :
    schurMultiplier (symbol 𝕜 c d) (matrixUnit 𝕜 a b) =
      if (a, b) = (c, d) then matrixUnit 𝕜 a b else 0 := by
  refine SchattenClass.kernel_injective (Lp.ext (ae_iff_of_countable.2 fun z _ ↦ ?_))
  rw [ae_iff_of_countable.1 (SchattenClass.kernel_schurMultiplier_ae _ _) z (by simp)]
  beta_reduce
  rw [kernel_matrixUnit, symbol_apply, matrixUnitKernel_apply]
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
theorem schurMultiplier_matrixUnit :
    schurMultiplier (symbol 𝕜 0 1) (matrixUnit 𝕜 0 1) = matrixUnit 𝕜 0 1 := by
  rw [schurMultiplier_symbol_matrixUnit, ite_eq_left rfl]

/-- The symbol `1_{(a, b)}` is real: `star 1_{(a, b)} = 1_{(a, b)}`. -/
theorem star_symbol (a b : Fin 2) : star (symbol 𝕜 a b) = symbol 𝕜 a b := by
  refine Lp.ext (ae_iff_of_countable.2 fun z _ ↦ ?_)
  rw [ae_iff_of_countable.1 (coeFn_star _) z (by simp), Pi.star_apply, symbol_apply]
  by_cases hz : z = (a, b) <;> simp [hz]

/-- **Check: the Hilbert–Schmidt adjoint of `S_M` is `S_M`** for the real symbol
`M = 1_{(0, 1)}`: `Tr ((S_M A)† B) = Tr (A† S_M B)`. -/
theorem trace_adjoint_schurMultiplier_comp_self
    (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ₂) (Lp 𝕜 2 μ₂)) :
    (ContinuousLinearMap.adjoint (schurMultiplier (symbol 𝕜 0 1) A).toContinuousLinearMap ∘L
        B.toContinuousLinearMap).trace =
      (ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L
        (schurMultiplier (symbol 𝕜 0 1) B).toContinuousLinearMap).trace := by
  rw [trace_adjoint_schurMultiplier_comp, star_symbol]

/-- **Check: `M⋆ = 1_{(b, a)}`** for `M = 1_{(a, b)}`. -/
theorem schurSymbolAdjoint_symbol (a b : Fin 2) :
    schurSymbolAdjoint (symbol 𝕜 a b) = symbol 𝕜 b a := by
  refine Lp.ext (ae_iff_of_countable.2 fun z _ ↦ ?_)
  rw [ae_iff_of_countable.1 (coeFn_schurSymbolAdjoint _) z (by simp)]
  beta_reduce
  rw [symbol_apply, symbol_apply]
  by_cases h : z = (b, a)
  · subst h
    simp
  · rw [ite_eq_right fun h' ↦ h (by simpa using congrArg Prod.swap h'), ite_eq_right h, map_zero]

/-- **Check: `S_{M⋆}(E₀₁) = 0`** for `M = 1_{(0, 1)}`, so `S_{M⋆} ≠ S_{star M} = S_M`. -/
theorem schurMultiplier_schurSymbolAdjoint :
    schurMultiplier (schurSymbolAdjoint (symbol 𝕜 0 1)) (matrixUnit 𝕜 0 1) = 0 := by
  rw [schurSymbolAdjoint_symbol, schurMultiplier_symbol_matrixUnit, ite_eq_right (by decide)]

/-- **Check: `S_M(E₀₁)† = E₁₀ = S_{M⋆}(E₁₀)`** for `M = 1_{(0, 1)}`. -/
theorem adjoint_schurMultiplier_matrixUnit :
    ContinuousLinearMap.adjoint
        (schurMultiplier (symbol 𝕜 0 1) (matrixUnit 𝕜 0 1)).toContinuousLinearMap =
        (matrixUnit 𝕜 1 0).toContinuousLinearMap ∧
      schurMultiplier (schurSymbolAdjoint (symbol 𝕜 0 1)) (matrixUnit 𝕜 1 0) =
        matrixUnit 𝕜 1 0 := by
  refine ⟨by rw [schurMultiplier_matrixUnit, adjoint_matrixUnit_zero_one], ?_⟩
  rw [schurSymbolAdjoint_symbol, schurMultiplier_symbol_matrixUnit, ite_eq_left rfl]

end TauCeti.Examples.SchurMultiplierAdjoint
