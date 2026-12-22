/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary

/-!
# Integral operators of square-integrable functions are the Hilbert–Schmidt operators

With the kernel unitary `L²(μ ⊗ ν) ≅ S₂(L²(ν), L²(μ))`, the integral operators
(`TauCeti.IsKernelOperatorL2`) of square-integrable functions are exactly the Hilbert–Schmidt
operators, each for one class of functions.

## Main declarations

* `TauCeti.exists_isKernelOperatorL2_iff`: `T` is the integral operator of a square-integrable
  function exactly when its Schatten `2`-gauge is finite.
* `TauCeti.SchattenClass.isKernelOperatorL2_kernel`: a Hilbert–Schmidt operator is the integral
  operator of its kernel `k_A`.
* `TauCeti.SchattenClass.kernel_ae_eq_of_isKernelOperatorL2`: `k_A` is, up to null sets, the only
  square-integrable function of which `A` is the integral operator.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, Theorem VI.23.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS, 2014, §6.3.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

section SigmaFinite

variable [SigmaFinite μ] [SigmaFinite ν]

/-- **The integral operators of square-integrable functions are the Hilbert–Schmidt
operators.** A bounded `T : L²(ν) → L²(μ)` is the integral operator of a square-integrable
function exactly when its Schatten `2`-gauge is finite. -/
theorem exists_isKernelOperatorL2_iff {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} :
    (∃ k : α × β → 𝕜, MemLp k 2 (μ.prod ν) ∧ IsKernelOperatorL2 T k) ↔ schattenGauge 2 T < ∞ := by
  rw [← exists_integralOperatorL2_eq_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨hk.toLp k, ((isKernelOperatorL2_iff_of_memLp hk).1 h).symm⟩
  · rintro ⟨K, rfl⟩
    exact ⟨K, Lp.memLp K, isKernelOperatorL2_integralOperatorL2 K⟩

namespace SchattenClass

/-- A Hilbert–Schmidt operator is the integral operator of its kernel `k_A`. -/
theorem isKernelOperatorL2_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    IsKernelOperatorL2 A.toContinuousLinearMap (kernel A) :=
  integralOperatorL2_kernel A ▸ isKernelOperatorL2_integralOperatorL2 (kernel A)

/-- The kernel `k_A` of a Hilbert–Schmidt operator is, up to null sets, the only
square-integrable function of which `A` is the integral operator. -/
theorem kernel_ae_eq_of_isKernelOperatorL2 {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    {k : α × β → 𝕜} (hk : MemLp k 2 (μ.prod ν)) (h : IsKernelOperatorL2 A.toContinuousLinearMap k) :
    kernel A =ᵐ[μ.prod ν] k :=
  (isKernelOperatorL2_kernel A).ae_eq_of_memLp h (Lp.memLp _) hk

end SchattenClass

end SigmaFinite

end TauCeti
