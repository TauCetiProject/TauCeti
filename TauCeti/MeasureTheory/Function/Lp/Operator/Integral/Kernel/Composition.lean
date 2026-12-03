/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# The kernel of a composition of Hilbert–Schmidt operators

Let `μ`, `ν` and `ρ` be s-finite measures on `α`, `β` and `γ`, with scalars `𝕜 = ℝ` or `ℂ`.
For kernels `K₁ ∈ L²(μ ⊗ ν)` and `K₂ ∈ L²(ν ⊗ ρ)` the composed kernel

`(K₁ ∘ K₂) (x, z) = ∫ K₁ (x, y) K₂ (y, z) dν(y)`

converges for almost every `(x, z)`, and by the Cauchy–Schwarz inequality in `y` it is again
square integrable with `‖K₁ ∘ K₂‖₂ ≤ ‖K₁‖₂ ‖K₂‖₂`. Its integral operator is the composition of
the integral operators: `T_{K₁ ∘ K₂} = T_{K₁} T_{K₂}`. For σ-finite measures this is the kernel
of a product of Hilbert–Schmidt operators: for `A ∈ S₂(L²(ν), L²(μ))` and
`B ∈ S₂(L²(ρ), L²(ν))`, the composite `A B` is Hilbert–Schmidt with
`k_{AB} (x, z) = ∫ k_A (x, y) k_B (y, z) dν(y)` for almost every `(x, z)`
(SchattenClassesAndSchurMultipliers §2.2).

## Main declarations

* `TauCeti.aestronglyMeasurable_integral_mul_kernel`,
  `TauCeti.eLpNorm_integral_mul_kernel_le`, `TauCeti.memLp_integral_mul_kernel`: the composed
  kernel of two square-integrable functions is a.e. strongly measurable and square integrable,
  with `L²` norm at most the product of the norms.
* `TauCeti.compKernel`, `TauCeti.coeFn_compKernel`, `TauCeti.norm_compKernel_le`: the composed
  kernel as an element of `L²(μ ⊗ ρ)`.
* `TauCeti.integralOperatorL2_compKernel`: `T_{K₁ ∘ K₂} = T_{K₁} T_{K₂}`.
* `TauCeti.SchattenClass.kernel_eq_compKernel`, `TauCeti.SchattenClass.kernel_ae_eq_integral`:
  the kernel of a product of Hilbert–Schmidt operators.
* `TauCeti.SchattenClass.exists_toContinuousLinearMap_eq_comp`: a product of Hilbert–Schmidt
  operators between `L²` spaces is Hilbert–Schmidt.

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

/-! ### The composed kernel of two functions -/

section Function

variable [SFinite μ] [SFinite ν] [SFinite ρ] {K₁ : α × β → 𝕜} {K₂ : β × γ → 𝕜}

/-- The composed kernel `(x, z) ↦ ∫ K₁ (x, y) K₂ (y, z) dν(y)` of two a.e. strongly measurable
functions is a.e. strongly measurable. -/
theorem aestronglyMeasurable_integral_mul_kernel (h₁ : AEStronglyMeasurable K₁ (μ.prod ν))
    (h₂ : AEStronglyMeasurable K₂ (ν.prod ρ)) :
    AEStronglyMeasurable (fun p : α × γ ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν) (μ.prod ρ) := by
  -- The integrand is measurable on `μ × (ν × ρ)`, which is `(μ × ρ) × ν` after reordering.
  have hA : AEStronglyMeasurable (fun q : α × β × γ ↦ K₁ (q.1, q.2.1)) (μ.prod (ν.prod ρ)) :=
    (h₁.comp_fst (ν := ρ)).comp_measurePreserving
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν ρ))
  have hB : AEStronglyMeasurable (fun q : α × β × γ ↦ K₂ q.2) (μ.prod (ν.prod ρ)) :=
    h₂.comp_snd
  have hH : AEStronglyMeasurable (fun q : (α × γ) × β ↦ K₁ (q.1.1, q.2) * K₂ (q.2, q.1.2))
      ((μ.prod ρ).prod ν) :=
    (hA.mul hB).comp_measurePreserving
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ ρ ν))
  exact hH.integral_prod_right'

/-- **Cauchy–Schwarz for composed kernels.** The composed kernel
`(x, z) ↦ ∫ K₁ (x, y) K₂ (y, z) dν(y)` has `L²` norm at most `‖K₁‖₂ ‖K₂‖₂`. -/
theorem eLpNorm_integral_mul_kernel_le (h₁ : AEStronglyMeasurable K₁ (μ.prod ν))
    (h₂ : AEStronglyMeasurable K₂ (ν.prod ρ)) :
    eLpNorm (fun p : α × γ ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν) 2 (μ.prod ρ) ≤
      eLpNorm K₁ 2 (μ.prod ν) * eLpNorm K₂ 2 (ν.prod ρ) := by
  set F : α × γ → 𝕜 := fun p ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν
  have hF : AEStronglyMeasurable F (μ.prod ρ) := aestronglyMeasurable_integral_mul_kernel h₁ h₂
  have h₂' : AEStronglyMeasurable (fun q : γ × β ↦ K₂ q.swap) (ρ.prod ν) := h₂.prod_swap
  calc eLpNorm F 2 (μ.prod ρ)
      = eLpNorm (fun q : γ × α ↦ F q.swap) 2 (ρ.prod μ) :=
        (eLpNorm_comp_measurePreserving hF Measure.measurePreserving_swap).symm
    _ = eLpNorm (fun z ↦ eLpNorm (fun x ↦ F (x, z)) 2 μ) 2 ρ :=
        eLpNorm_prod_eq_eLpNorm_eLpNorm hF.prod_swap
    _ ≤ eLpNorm (fun z ↦ eLpNorm K₁ 2 (μ.prod ν) * eLpNorm (fun y ↦ K₂ (y, z)) 2 ν) 2 ρ := by
        refine eLpNorm_mono_eNorm_ae hF.prod_swap.eLpNorm_prod_right ?_
        filter_upwards [h₂'.prodMk_left] with z hz
        simp only [eNorm_eq_self]
        exact eLpNorm_integral_mul_le (f := fun y ↦ K₂ (y, z)) h₁ hz
    _ = eLpNorm K₁ 2 (μ.prod ν) * eLpNorm K₂ 2 (ν.prod ρ) := by
        have hm : AEStronglyMeasurable (fun z ↦ eLpNorm (fun y ↦ K₂ (y, z)) 2 ν) ρ :=
          h₂'.eLpNorm_prod_right
        have hp : eLpNorm (fun q : γ × β ↦ K₂ q.swap) 2 (ρ.prod ν) =
            eLpNorm (fun z ↦ eLpNorm (fun y ↦ K₂ (y, z)) 2 ν) 2 ρ :=
          eLpNorm_prod_eq_eLpNorm_eLpNorm h₂'
        rw [eLpNorm_const_mul_ennreal hm, ← hp]
        exact congrArg _ (eLpNorm_comp_measurePreserving h₂ Measure.measurePreserving_swap)

/-- The composed kernel of two square-integrable functions is square integrable. -/
theorem memLp_integral_mul_kernel (h₁ : MemLp K₁ 2 (μ.prod ν)) (h₂ : MemLp K₂ 2 (ν.prod ρ)) :
    MemLp (fun p : α × γ ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν) 2 (μ.prod ρ) :=
  (eLpNorm_integral_mul_kernel_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top h₁.eLpNorm_lt_top h₂.eLpNorm_lt_top)

end Function

/-! ### The composed kernel in `L²` -/

section Lp

variable [SFinite μ] [SFinite ν] [SFinite ρ]

/-- The **composed kernel** `(K₁ ∘ K₂) (x, z) = ∫ K₁ (x, y) K₂ (y, z) dν(y)` of
`K₁ ∈ L²(μ ⊗ ν)` and `K₂ ∈ L²(ν ⊗ ρ)`, an element of `L²(μ ⊗ ρ)`. Its integral operator is
the composition of those of `K₁` and `K₂` (`TauCeti.integralOperatorL2_compKernel`). -/
def compKernel (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) : Lp 𝕜 2 (μ.prod ρ) :=
  (memLp_integral_mul_kernel (Lp.memLp K₁) (Lp.memLp K₂)).toLp _

/-- The composed kernel is almost everywhere `(x, z) ↦ ∫ K₁ (x, y) K₂ (y, z) dν(y)`. -/
theorem coeFn_compKernel (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    compKernel K₁ K₂ =ᵐ[μ.prod ρ] fun p ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν :=
  MemLp.coeFn_toLp _

/-- `‖K₁ ∘ K₂‖₂ ≤ ‖K₁‖₂ ‖K₂‖₂`. -/
theorem norm_compKernel_le (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    ‖compKernel K₁ K₂‖ ≤ ‖K₁‖ * ‖K₂‖ := by
  rw [compKernel, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top K₁) (Lp.eLpNorm_ne_top K₂))
    (eLpNorm_integral_mul_kernel_le (Lp.aestronglyMeasurable K₁) (Lp.aestronglyMeasurable K₂))

/-- **The kernel of a composition.** For `K₁ ∈ L²(μ ⊗ ν)` and `K₂ ∈ L²(ν ⊗ ρ)`,
`T_{K₁ ∘ K₂} = T_{K₁} T_{K₂}`. -/
theorem integralOperatorL2_compKernel (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    integralOperatorL2 μ ρ (compKernel K₁ K₂) =
      integralOperatorL2 μ ν K₁ ∘L integralOperatorL2 ν ρ K₂ := by
  ext1 g
  rw [ContinuousLinearMap.comp_apply, integralOperatorL2_eq_iff]
  -- The function `y ↦ ∫ ‖K₂ (y, z)‖ ‖g z‖ dρ(z)` is square integrable.
  have hS : MemLp (fun y ↦ ∫ z, ‖K₂ (y, z)‖ * ‖g z‖ ∂ρ) 2 ν :=
    memLp_integral_mul (K := fun q : β × γ ↦ ‖K₂ q‖) (Lp.memLp K₂).norm (Lp.memLp g).norm
  filter_upwards [coeFn_integralOperatorL2 K₁ (integralOperatorL2 ν ρ K₂ g),
    Measure.ae_ae_of_ae_prod (coeFn_compKernel K₁ K₂),
    (Lp.memLp K₁).ae_memLp_prod_right] with x hx hc hK₁
  rw [hx]
  -- Fubini on `ν × ρ` for `(y, z) ↦ K₁ (x, y) K₂ (y, z) g z`.
  have hint : Integrable (Function.uncurry fun y z ↦ K₁ (x, y) * (K₂ (y, z) * g z))
      (ν.prod ρ) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun y z ↦ K₁ (x, y) * (K₂ (y, z) * g z))
        (ν.prod ρ) :=
      hK₁.aestronglyMeasurable.comp_fst.mul
        ((Lp.aestronglyMeasurable K₂).mul (Lp.aestronglyMeasurable g).comp_snd)
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_integrable_kernel_mul (Lp.memLp K₂) (Lp.memLp g)] with y hy
      exact hy.const_mul (K₁ (x, y))
    · have h := hK₁.norm.integrable_mul hS
      refine h.congr (.of_forall fun y ↦ ?_)
      simp only [Function.uncurry_apply_pair, norm_mul, Pi.mul_apply, ← integral_const_mul]
  calc ∫ z, compKernel K₁ K₂ (x, z) * g z ∂ρ
      = ∫ z, ∫ y, K₁ (x, y) * (K₂ (y, z) * g z) ∂ν ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [hc] with z hz
        rw [hz, ← integral_mul_const]
        simp only [mul_assoc]
    _ = ∫ y, ∫ z, K₁ (x, y) * (K₂ (y, z) * g z) ∂ρ ∂ν := (integral_integral_swap hint).symm
    _ = ∫ y, K₁ (x, y) * integralOperatorL2 ν ρ K₂ g y ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_integralOperatorL2 K₂ g] with y hy
        rw [hy, integral_const_mul]

end Lp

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

/-- A product of Hilbert–Schmidt operators between `L²` spaces is Hilbert–Schmidt: it is the
integral operator of the composed kernel. -/
theorem exists_toContinuousLinearMap_eq_comp (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))
    (B : SchattenClass 𝕜 2 (Lp 𝕜 2 ρ) (Lp 𝕜 2 ν)) :
    ∃ C : SchattenClass 𝕜 2 (Lp 𝕜 2 ρ) (Lp 𝕜 2 μ),
      C.toContinuousLinearMap = A.toContinuousLinearMap ∘L B.toContinuousLinearMap :=
  ⟨integralOperatorL2S2 μ ρ (compKernel (kernel A) (kernel B)), by
    rw [toContinuousLinearMap_integralOperatorL2S2, integralOperatorL2_compKernel,
      integralOperatorL2_kernel, integralOperatorL2_kernel]⟩

end SchattenClass

end TauCeti
