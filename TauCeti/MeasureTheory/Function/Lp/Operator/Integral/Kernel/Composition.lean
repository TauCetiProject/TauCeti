/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary

/-!
# The kernel of a composition of Hilbert–Schmidt operators

Let `μ`, `ν` and `ρ` be σ-finite measures on `α`, `β` and `γ`, with scalars `𝕜 = ℝ` or `ℂ`.
For `A ∈ S₂(L²(ν), L²(μ))` and `B ∈ S₂(L²(ρ), L²(ν))`, the kernel of the product `A B` is the
composed kernel `TauCeti.compKernel` of their kernels: for almost every `(x, z)`,

`k_{AB} (x, z) = ∫ k_A (x, y) k_B (y, z) dν(y)`,

where the right-hand side is a Bochner integral. This follows from the operator identity
`T_{K₁ ∘ K₂} = T_{K₁} T_{K₂}` (`TauCeti.integralOperatorL2_compKernel`).

## Main declarations

* `TauCeti.SchattenClass.kernel_eq_compKernel`, `TauCeti.SchattenClass.kernel_ae_eq_integral`:
  the kernel of a product of Hilbert–Schmidt operators.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, §VI.6.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β γ 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

/-! ### Products of Hilbert–Schmidt operators -/

namespace SchattenClass

variable [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

/-- **The kernel of a product of Hilbert–Schmidt operators.** If `C = A B` for
`A ∈ S₂(L²(ν), L²(μ))` and `B ∈ S₂(L²(ρ), L²(ν))`, then `k_C = k_A ∘ k_B`. -/
theorem kernel_eq_compKernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))
    (B : SchattenClass 𝕜 2 (Lp 𝕜 2 ρ) (Lp 𝕜 2 ν)) {C : SchattenClass 𝕜 2 (Lp 𝕜 2 ρ) (Lp 𝕜 2 μ)}
    (h : C.toContinuousLinearMap = A.toContinuousLinearMap ∘L B.toContinuousLinearMap) :
    kernel C = compKernel (kernel A) (kernel B) := by
  rw [kernel_eq_iff, integralOperatorL2_compKernel, integralOperatorL2_kernel,
    integralOperatorL2_kernel, h]

/-- **The kernel of a product of Hilbert–Schmidt operators**, pointwise: if `C = A B`, then
`k_C (x, z) = ∫ k_A (x, y) k_B (y, z) dν(y)` for almost every `(x, z)`. -/
theorem kernel_ae_eq_integral (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))
    (B : SchattenClass 𝕜 2 (Lp 𝕜 2 ρ) (Lp 𝕜 2 ν)) {C : SchattenClass 𝕜 2 (Lp 𝕜 2 ρ) (Lp 𝕜 2 μ)}
    (h : C.toContinuousLinearMap = A.toContinuousLinearMap ∘L B.toContinuousLinearMap) :
    kernel C =ᵐ[μ.prod ρ] fun p ↦ ∫ y, kernel A (p.1, y) * kernel B (y, p.2) ∂ν := by
  rw [kernel_eq_compKernel A B h]
  exact coeFn_compKernel _ _

end SchattenClass

end TauCeti
