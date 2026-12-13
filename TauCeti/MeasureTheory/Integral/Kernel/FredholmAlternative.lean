/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
import TauCeti.Analysis.Fredholm.DegenerateDualSystem
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.Kernel.Composition

/-!
# Fredholm's alternative for continuous kernels

Let `G` be a compact space with a finite measure `μ` for which open sets are measurable, and let
`k` be a continuous kernel on `G × G` with values in `𝕜 = ℝ` or `ℂ`. Let `A` be the integral
operator `(A φ)(x) = ∫ k(x, y) φ(y) dμ(y)` on `C(G, 𝕜)` and `B` the integral operator of the
transposed kernel `k(y, x)`. Then `1 - A` is bijective if and only if `1 - B` is, the nullspaces
of `1 - A` and `1 - B` are finite dimensional of the same dimension, and `φ - A φ = f` is solvable
if and only if `∫ f ψ dμ = 0` for every solution of `ψ = B ψ`.

No support condition on `μ` is needed. The bilinear pairing `∫ φ ψ dμ` of `C(G, 𝕜)` with itself
is degenerate when `μ` does not charge every open set, but `A` and `B` vanish on its kernel, the
continuous functions that vanish `μ`-almost everywhere, since `A φ` and `B φ` only see `φ` through
integrals against `μ`. So the Fredholm alternative for a degenerate pairing
(`LinearMap.fredholm_alternative_of_ker_le_ker`) applies.

## Main results

* `TauCeti.fredholm_alternative_continuousKernel`: Fredholm's alternative for the integral
  operators of a continuous kernel and of its transpose.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Corollary 4.18, p. 55.
-/

public section

open MeasureTheory

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]

/-- The bilinear pairing `(φ, ψ) ↦ ∫ φ ψ dμ` of `C(G, 𝕜)` with itself. -/
private noncomputable def integralPairing : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜) →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂ 𝕜 (fun φ ψ => ∫ x, φ x * ψ x ∂μ)
    (fun φ₁ φ₂ ψ => by
      simp only [add_apply, add_mul]
      exact integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
        (Continuous.integrable_of_compactSpace (by fun_prop)))
    (fun c φ ψ => by simp [mul_assoc, integral_const_mul])
    (fun φ ψ₁ ψ₂ => by
      simp only [add_apply, mul_add]
      exact integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
        (Continuous.integrable_of_compactSpace (by fun_prop)))
    (fun c φ ψ => by simp [mul_left_comm _ c, integral_const_mul])

private theorem integralPairing_apply (φ ψ : C(G, 𝕜)) :
    integralPairing μ φ ψ = ∫ x, φ x * ψ x ∂μ :=
  rfl

/-- For fixed `ψ`, the pairing is continuous in `φ`. -/
private theorem continuous_integralPairing_left (ψ : C(G, 𝕜)) :
    Continuous fun φ : C(G, 𝕜) => integralPairing μ φ ψ := by
  simp only [integralPairing_apply]
  exact (continuous_integral_continuousMap (μ := μ)).comp (continuous_id.mul continuous_const)

private theorem isClosed_ker_integralPairing :
    IsClosed (LinearMap.ker (integralPairing μ (𝕜 := 𝕜)) : Set C(G, 𝕜)) := by
  have h : (LinearMap.ker (integralPairing μ (𝕜 := 𝕜)) : Set C(G, 𝕜)) =
      ⋂ ψ, {φ | integralPairing μ φ ψ = 0} := by
    ext φ
    simp [LinearMap.ext_iff]
  rw [h]
  exact isClosed_iInter fun ψ => isClosed_eq (continuous_integralPairing_left μ ψ)
    continuous_const

private theorem isClosed_ker_flip_integralPairing :
    IsClosed (LinearMap.ker (integralPairing μ (𝕜 := 𝕜)).flip : Set C(G, 𝕜)) := by
  have h : (LinearMap.ker (integralPairing μ (𝕜 := 𝕜)).flip : Set C(G, 𝕜)) =
      LinearMap.ker (integralPairing μ (𝕜 := 𝕜)) := by
    ext ψ
    simp [LinearMap.ext_iff, integralPairing_apply, mul_comm]
  rw [h]
  exact isClosed_ker_integralPairing μ

/-- **Fredholm's alternative for continuous kernels.** Let `μ` be a finite measure on a compact
space `G` whose measurable sets include the open sets, `k` a continuous kernel, `A` the integral
operator of `k` and `B` that of the transposed kernel. Then `1 - A` is bijective iff `1 - B` is,
their nullspaces are finite dimensional of the same dimension, and `φ - A φ = f` is solvable iff
`∫ f ψ dμ = 0` for every solution of `ψ = B ψ`. No support condition on `μ` is needed. -/
theorem fredholm_alternative_continuousKernel (k : C(G × G, 𝕜)) {A B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)}
    (hA : IsKernelOperator μ (fun x y ↦ k (x, y)) A)
    (hB : IsKernelOperator μ (fun x y ↦ k (y, x)) B) :
    (Function.Bijective (1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) ↔
      Function.Bijective (1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜))) ∧
      FiniteDimensional 𝕜
        (LinearMap.ker ((1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      FiniteDimensional 𝕜
        (LinearMap.ker ((1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      Module.finrank 𝕜
          (LinearMap.ker ((1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) =
        Module.finrank 𝕜
          (LinearMap.ker ((1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      ∀ f : C(G, 𝕜), (∃ φ, φ - A φ = f) ↔ ∀ ψ, B ψ = ψ → ∫ x, f x * ψ x ∂μ = 0 := by
  let kt : C(G × G, 𝕜) := k.comp ⟨Prod.swap, continuous_swap⟩
  have hAc : IsCompactOperator A := isCompactOperator_of_continuousKernel μ k hA
  have hBc : IsCompactOperator B := isCompactOperator_of_continuousKernel μ kt
    (isKernelOperator_iff.2 fun φ x => by
      simp only [isKernelOperator_iff.1 hB φ x, kt, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, Prod.swap_prod_mk])
  have hAB : ∀ φ ψ, integralPairing μ (A φ) ψ = integralPairing μ φ (B ψ) := by
    intro φ ψ
    simp only [integralPairing_apply, isKernelOperator_iff.1 hA φ, isKernelOperator_iff.1 hB ψ]
    have h := integral_mul_integral_mul_eq_integral_integral_mul_mul μ ψ.continuous k.continuous
      φ.continuous
    simp only [mul_comm (ψ _), mul_comm (φ _)] at h ⊢
    exact h
  have hAk : LinearMap.ker (integralPairing μ) ≤ LinearMap.ker (A : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    ext x
    have h := LinearMap.congr_fun hφ (k.curry x)
    simp only [integralPairing_apply, LinearMap.zero_apply] at h
    rw [ContinuousLinearMap.coe_coe, isKernelOperator_iff.1 hA φ x, zero_apply, ← h]
    simp only [ContinuousMap.curry_apply, mul_comm (φ _)]
  have hBk : LinearMap.ker (integralPairing μ).flip ≤
      LinearMap.ker (B : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) := by
    intro ψ hψ
    rw [LinearMap.mem_ker] at hψ ⊢
    ext x
    have h := LinearMap.congr_fun hψ (kt.curry x)
    simp only [LinearMap.flip_apply, integralPairing_apply, LinearMap.zero_apply] at h
    rw [ContinuousLinearMap.coe_coe, isKernelOperator_iff.1 hB ψ x, zero_apply, ← h]
    simp only [ContinuousMap.curry_apply, kt, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Prod.swap_prod_mk]
  -- The hypotheses are closed as separate goals: passing them as arguments makes the elaborator
  -- time out while unifying the instances on `C(G, 𝕜)`.
  have key := LinearMap.fredholm_alternative_of_ker_le_ker
    (X := C(G, 𝕜)) (Y := C(G, 𝕜)) (integralPairing μ) ?_ ?_ (A := A) (B := B) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key
    exact ⟨h1, h2, h3, h4, fun f => (h5 f).trans (by simp only [integralPairing_apply])⟩
  · exact isClosed_ker_integralPairing μ
  · exact isClosed_ker_flip_integralPairing μ
  · exact hAc
  · exact hBc
  · exact hAB
  · exact hAk
  · exact hBk

end TauCeti
