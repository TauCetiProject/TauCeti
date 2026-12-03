/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary

/-!
# Kernels of Hilbert–Schmidt operators multiplied by bounded functions

Let `μ` and `ν` be measures on `α` and `β`, with `ν` s-finite, and scalars `𝕜 = ℝ` or `ℂ`. For
essentially bounded `f ∈ L^∞(μ)` and `g ∈ L^∞(ν)`, write `D_f` for the multiplication operator
`MeasureTheory.Lp.multiplicationOperator f` on `L²(μ)`. For a kernel `K ∈ L²(μ ⊗ ν)`, the kernel

`(f ⊗ g · K) (x, y) = f x * K (x, y) * g y`

is again square integrable, and its integral operator is `D_f T_K D_g`. For σ-finite measures
this computes the kernel of `D_f A D_g` for a Hilbert–Schmidt operator `A`:
`k_{D_f A D_g} (x, y) = f x * k_A (x, y) * g y` for almost every `(x, y)`
(SchattenClassesAndSchurMultipliers §2.2).

## Main declarations

* `TauCeti.mulKernel f g K`, `TauCeti.coeFn_mulKernel`, `TauCeti.norm_mulKernel_le`: the kernel
  `(x, y) ↦ f x * K (x, y) * g y` in `L²(μ ⊗ ν)`.
* `TauCeti.integralOperatorL2_mulKernel`: `T_{f ⊗ g · K} = D_f T_K D_g`.
* `TauCeti.SchattenClass.kernel_eq_mulKernel`,
  `TauCeti.SchattenClass.kernel_ae_eq_mul_mul`: the kernel of `D_f A D_g`.
* `TauCeti.SchattenClass.exists_toContinuousLinearMap_eq_multiplicationOperator_comp`: `D_f A D_g`
  is Hilbert–Schmidt.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, §VI.6.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

/-- The kernel `(x, y) ↦ f x * K (x, y) * g y` of `D_f T_K D_g`, for `f ∈ L^∞(μ)`, `g ∈ L^∞(ν)`
and `K ∈ L²(μ ⊗ ν)`: multiplication of `K` by the bounded function `(x, y) ↦ f x * g y`. -/
def mulKernel (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν) (K : Lp 𝕜 2 (μ.prod ν)) : Lp 𝕜 2 (μ.prod ν) :=
  multiplicationOperator (prodMul f g) K

/-- The kernel `mulKernel f g K` is almost everywhere `(x, y) ↦ f x * K (x, y) * g y`. -/
theorem coeFn_mulKernel (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν) (K : Lp 𝕜 2 (μ.prod ν)) :
    mulKernel f g K =ᵐ[μ.prod ν] fun p ↦ f p.1 * K p * g p.2 := by
  filter_upwards [multiplicationOperator_ae (prodMul f g) K, coeFn_prodMul f g] with p hp hfg
  rw [mulKernel, hp, hfg, smul_eq_mul]
  ring

/-- `‖f ⊗ g · K‖₂ ≤ ‖f‖_∞ ‖g‖_∞ ‖K‖₂`. -/
theorem norm_mulKernel_le (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν) (K : Lp 𝕜 2 (μ.prod ν)) :
    ‖mulKernel f g K‖ ≤ ‖f‖ * ‖g‖ * ‖K‖ :=
  (norm_multiplicationOperator_apply_le _ K).trans
    (mul_le_mul_of_nonneg_right (norm_prodMul_le f g) (norm_nonneg K))

/-- **Multiplication kernels.** For `f ∈ L^∞(μ)`, `g ∈ L^∞(ν)` and `K ∈ L²(μ ⊗ ν)`, the integral
operator of `(x, y) ↦ f x * K (x, y) * g y` is `D_f T_K D_g`. -/
theorem integralOperatorL2_mulKernel [SFinite ν] (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (K : Lp 𝕜 2 (μ.prod ν)) :
    integralOperatorL2 μ ν (mulKernel f g K) =
      multiplicationOperator f ∘L integralOperatorL2 μ ν K ∘L multiplicationOperator g := by
  ext1 u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, integralOperatorL2_eq_iff]
  filter_upwards [multiplicationOperator_ae f (integralOperatorL2 μ ν K
      (multiplicationOperator g u)),
    coeFn_integralOperatorL2 K (multiplicationOperator g u),
    Measure.ae_ae_of_ae_prod (coeFn_mulKernel f g K)] with x hx hK hm
  rw [hx, hK, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hm, multiplicationOperator_ae g u] with y hy hg
  rw [hy, hg, smul_eq_mul]
  ring

namespace SchattenClass

variable [SigmaFinite μ] [SigmaFinite ν]

/-- **The kernel of `D_f A D_g`.** If `C = D_f A D_g` for a Hilbert–Schmidt operator
`A ∈ S₂(L²(ν), L²(μ))`, then `k_C = f ⊗ g · k_A`. -/
theorem kernel_eq_mulKernel (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) {C : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    (h : C.toContinuousLinearMap =
      multiplicationOperator f ∘L A.toContinuousLinearMap ∘L multiplicationOperator g) :
    kernel C = mulKernel f g (kernel A) := by
  rw [kernel_eq_iff, integralOperatorL2_mulKernel, integralOperatorL2_kernel, h]

/-- **The kernel of `D_f A D_g`**, pointwise: if `C = D_f A D_g`, then
`k_C (x, y) = f x * k_A (x, y) * g y` for almost every `(x, y)`. -/
theorem kernel_ae_eq_mul_mul (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) {C : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    (h : C.toContinuousLinearMap =
      multiplicationOperator f ∘L A.toContinuousLinearMap ∘L multiplicationOperator g) :
    kernel C =ᵐ[μ.prod ν] fun p ↦ f p.1 * kernel A p * g p.2 := by
  rw [kernel_eq_mulKernel f g A h]
  exact coeFn_mulKernel _ _ _

/-- For a Hilbert–Schmidt operator `A` between `L²` spaces and essentially bounded `f`, `g`, the
operator `D_f A D_g` is Hilbert–Schmidt: it is the integral operator of `f ⊗ g · k_A`. -/
theorem exists_toContinuousLinearMap_eq_multiplicationOperator_comp (f : Lp 𝕜 ∞ μ)
    (g : Lp 𝕜 ∞ ν) (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    ∃ C : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ), C.toContinuousLinearMap =
      multiplicationOperator f ∘L A.toContinuousLinearMap ∘L multiplicationOperator g :=
  ⟨integralOperatorL2S2 μ ν (mulKernel f g (kernel A)), by
    rw [toContinuousLinearMap_integralOperatorL2S2, integralOperatorL2_mulKernel,
      integralOperatorL2_kernel]⟩

end SchattenClass

end TauCeti
