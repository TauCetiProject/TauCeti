/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Gradient

/-!
# The weak Leibniz rule for the Laplacian

Let `f` and `g` be real-valued functions on an open set `Ω` of a finite-dimensional real inner
product space, with weak gradients `a` and `b` whose weak derivatives are `A` and `B`, and with
`f`, `g`, `a`, `b`, `A`, `B` locally square-integrable on `Ω`, as for elements of
`H²(Ω) = W^{2,2}(Ω)`. Then the distributional Laplacian of `f g` is

`Δ (f g) = f tr B + g tr A + 2 ⟪a, b⟫`

(`TauCeti.HasWeakFDerivOn.integral_laplacian_smul_mul_eq`), the weak form of the classical rule
`ContDiffAt.laplacian_fun_mul`. The weak gradient of `f g` is `f b + g a`
(`TauCeti.HasWeakFDerivOn.mul_innerSL_of_memLp`), its weak derivative is
`b ⊗ a + f B + a ⊗ b + g A` by the bilinear weak Leibniz rule
`TauCeti.HasWeakFDerivOn.bilin_of_memLp`, and the distributional Laplacian is the trace of the
weak Hessian (`TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_integral_smul_trace`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.2.3 (weak product rules).
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The weak Leibniz rule for the Laplacian.** Let `f` and `g` have weak gradients `a` and `b`
on `Ω`, and let `a` and `b` have weak derivatives `A` and `B` there, with `f`, `g`, `a`, `b`, `A`
and `B` locally square-integrable on `Ω`, as for elements of `H²(Ω) = W^{2,2}(Ω)`. Then the
distributional Laplacian of `f g` is `f tr B + g tr A + 2 ⟪a, b⟫`: for every test function `φ`
on `Ω`, `∫ Δφ • (f g) = ∫ φ • (f tr B + (g tr A + 2 ⟪a, b⟫))`. -/
theorem HasWeakFDerivOn.integral_laplacian_smul_mul_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {f g : E → ℝ} {a b : E → E} {A B : E → E →L[ℝ] E}
    (hf : HasWeakFDerivOn μ Ω f fun x ↦ innerSL ℝ (a x)) (ha : HasWeakFDerivOn μ Ω a A)
    (hg : HasWeakFDerivOn μ Ω g fun x ↦ innerSL ℝ (b x)) (hb : HasWeakFDerivOn μ Ω b B)
    (hf₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp f 2 (μ.restrict K))
    (ha₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp a 2 (μ.restrict K))
    (hA₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp A 2 (μ.restrict K))
    (hg₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp g 2 (μ.restrict K))
    (hb₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp b 2 (μ.restrict K))
    (hB₂ : ∀ K, IsCompact K → K ⊆ Ω → MemLp B 2 (μ.restrict K)) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • (f x * g x) ∂μ =
      ∫ x, (φ : E → ℝ) x • (f x * LinearMap.trace ℝ E (B x) +
        (g x * LinearMap.trace ℝ E (A x) + 2 * ⟪a x, b x⟫_ℝ)) ∂μ := by
  have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 1 := ENNReal.inv_two_add_inv_two.le
  -- The weak gradient of `f g` is `f b + g a`.
  have hfg := hf.mul_innerSL_of_memLp ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top h2 h2 h2 hg hf₂ ha₂ hg₂ hb₂
  -- The weak derivative of `f b + g a` is `b ⊗ a + f B + a ⊗ b + g A`.
  have hgrad : HasWeakFDerivOn μ Ω (fun x ↦ f x • b x + g x • a x) fun x ↦
      rankOne ℝ (b x) (a x) + f x • B x + (rankOne ℝ (a x) (b x) + g x • A x) := by
    have hinner : ∀ c : E → E, (∀ K, IsCompact K → K ⊆ Ω → MemLp c 2 (μ.restrict K)) →
        ∀ K, IsCompact K → K ⊆ Ω → MemLp (fun x ↦ innerSL ℝ (c x)) 2 (μ.restrict K) :=
      fun c hc K hK hKΩ ↦ (innerSL ℝ).comp_memLp' (hc K hK hKΩ)
    have h₁ := hf.bilin_of_memLp (ContinuousLinearMap.lsmul ℝ ℝ) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top h2 h2 h2 hb hf₂
      (hinner a ha₂) hb₂ hB₂
    have h₂ := hg.bilin_of_memLp (ContinuousLinearMap.lsmul ℝ ℝ) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top h2 h2 h2 ha hg₂
      (hinner b hb₂) ha₂ hA₂
    simp only [ContinuousLinearMap.lsmul_apply] at h₁ h₂
    refine (h₁.add h₂).congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    ext y
    simp [rankOne_apply]
  rw [hfg.integral_laplacian_smul_eq_integral_smul_trace hgrad φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, InnerProductSpace.trace_rankOne, smul_eq_mul, real_inner_comm (a x)]
  ring

end TauCeti
