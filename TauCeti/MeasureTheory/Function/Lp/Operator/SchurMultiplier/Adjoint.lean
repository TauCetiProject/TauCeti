/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic

/-!
# The operator adjoint of a Schur multiplier

Let `μ` and `ν` be σ-finite measures, with scalars `𝕜 = ℝ` or `ℂ`. For a symbol
`M ∈ L^∞(μ ⊗ ν)` let `M⋆ ∈ L^∞(ν ⊗ μ)` be its conjugate transpose,
`M⋆ (y, x) = conj (M (x, y))` (`TauCeti.schurSymbolAdjoint`). Taking adjoints of operators turns
the Schur multiplier with symbol `M` into the one with symbol `M⋆`:

`S_M(A)† = S_{M⋆}(A†)`

for `A ∈ S₂(L²(ν), L²(μ))` (`TauCeti.adjoint_schurMultiplierOperator`). The adjoint `A†` lies in
`S₂(L²(μ), L²(ν))`; the statement takes any `B` there with `B = A†` as operators. In kernel form,
the conjugate transpose of the kernel `M · k` is `M⋆ · k⋆`
(`TauCeti.adjointKernel_multiplicationOperator`).

This is a different statement from the adjoint of `S_M` for the Hilbert–Schmidt inner product,
which is `S_{star M}` (`TauCeti.trace_adjoint_schurMultiplierOperator_comp`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, for Schur multipliers on `S₂`.
* J. M. Conde-Alonso, A. M. González-Pérez, J. Parcet and E. Tablate, *Schur multipliers in
  Schatten–von Neumann classes*, Ann. of Math. (2) **198** (2023), 1229–1260, for Schur
  multipliers on `S₂` and their algebra.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

section Symbol

variable [SFinite μ] [SFinite ν]

/-- The conjugate transpose `M⋆ (y, x) = conj (M (x, y))` of a symbol `M ∈ L^∞(μ ⊗ ν)`, an
element of `L^∞(ν ⊗ μ)`. -/
def schurSymbolAdjoint (M : Lp 𝕜 ∞ (μ.prod ν)) : Lp 𝕜 ∞ (ν.prod μ) :=
  star (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap M)

theorem schurSymbolAdjoint_def (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurSymbolAdjoint M =
      star (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap M) :=
  (rfl)

/-- `M⋆ (y, x) = conj (M (x, y))` almost everywhere. -/
theorem coeFn_schurSymbolAdjoint (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurSymbolAdjoint M =ᵐ[ν.prod μ] fun p ↦ conj (M p.swap) := by
  filter_upwards [coeFn_star (Lp.compMeasurePreserving Prod.swap
      Measure.measurePreserving_swap M),
    coeFn_compMeasurePreserving M (Measure.measurePreserving_swap (μ := ν) (ν := μ))]
    with p hs hc
  rw [schurSymbolAdjoint, hs, Pi.star_apply, hc, Function.comp_apply, RCLike.star_def]

/-- The conjugate transpose of symbols is an involution: `(M⋆)⋆ = M`. -/
@[simp]
theorem schurSymbolAdjoint_schurSymbolAdjoint (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurSymbolAdjoint (schurSymbolAdjoint M) = M := by
  refine Lp.ext ?_
  filter_upwards [coeFn_schurSymbolAdjoint (schurSymbolAdjoint M),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (coeFn_schurSymbolAdjoint M)] with p h₁ h₂
  simp only [Function.comp_apply, Prod.swap_swap] at h₂
  rw [h₁, h₂, RCLike.conj_conj]

/-- **The kernel form of the adjoint**: the conjugate transpose of `M · K` is `M⋆ · K⋆`. -/
theorem adjointKernel_multiplicationOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    (K : Lp 𝕜 2 (μ.prod ν)) :
    adjointKernel (multiplicationOperator M K) =
      multiplicationOperator (schurSymbolAdjoint M) (adjointKernel K) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_adjointKernel (multiplicationOperator M K),
    multiplicationOperator_ae (schurSymbolAdjoint M) (adjointKernel K),
    coeFn_schurSymbolAdjoint M, coeFn_adjointKernel K,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (multiplicationOperator_ae M K)] with p h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply, smul_eq_mul] at h₂ h₅
  rw [h₁, h₂, h₃, h₄, h₅, map_mul]

end Symbol

variable [SigmaFinite μ] [SigmaFinite ν]

/-- If `B = A†` as operators, the kernel of `B` is the conjugate transpose of the kernel of `A`:
`k_B (y, x) = conj (k_A (x, y))`. -/
theorem SchattenClass.kernel_eq_adjointKernel {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    {B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)}
    (h : B.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap) :
    kernel B = adjointKernel (kernel A) := by
  rw [kernel_eq_iff, ← adjoint_integralOperatorL2, integralOperatorL2_kernel, h]

/-- **The adjoint of a Schur multiplier**: `S_M(A)† = S_{M⋆}(A†)`, where `M⋆ (y, x) =
conj (M (x, y))`, for any `B ∈ S₂(L²(μ), L²(ν))` with `B = A†` as operators. -/
theorem adjoint_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} {B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)}
    (h : B.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap) :
    ContinuousLinearMap.adjoint (schurMultiplierOperator M A).toContinuousLinearMap =
      (schurMultiplierOperator (schurSymbolAdjoint M) B).toContinuousLinearMap := by
  rw [SchattenClass.toContinuousLinearMap_schurMultiplierOperator,
    SchattenClass.toContinuousLinearMap_schurMultiplierOperator, adjoint_integralOperatorL2,
    adjointKernel_multiplicationOperator, SchattenClass.kernel_eq_adjointKernel h]

/-- **The adjoint of a Schur multiplier in `S₂`**: if `B = S_M(A)†` and `C = A†` as operators,
then `B = S_{M⋆}(C)`. -/
theorem SchattenClass.eq_schurMultiplierOperator_of_adjoint (M : Lp 𝕜 ∞ (μ.prod ν))
    {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} {B C : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)}
    (hB : B.toContinuousLinearMap =
      ContinuousLinearMap.adjoint (schurMultiplierOperator M A).toContinuousLinearMap)
    (hC : C.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap) :
    B = schurMultiplierOperator (schurSymbolAdjoint M) C :=
  OperatorGauge.Carrier.toContinuousLinearMap_injective
    (hB.trans (adjoint_schurMultiplierOperator M hC))

end TauCeti
