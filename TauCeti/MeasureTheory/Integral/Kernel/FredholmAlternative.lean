/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
import TauCeti.Analysis.Fredholm.DualSystem
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.Kernel.Composition

/-!
# Fredholm's alternative for continuous kernels

Let `G` be a compact space with a finite measure `μ`, and let `k` be a continuous kernel on
`G × G`. Let `A` be the integral operator `(A φ)(x) = ∫ k(x, y) φ(y) dμ(y)` on `C(G, 𝕜)` and `B`
the integral operator of the transposed kernel `(x, y) ↦ k(y, x)`. Then

* `1 - A` is bijective if and only if `1 - B` is;
* the nullspaces of `1 - A` and `1 - B` are finite dimensional of the same dimension;
* the integral equation of the second kind `φ - A φ = f` is solvable if and only if
  `∫ f ψ dμ = 0` for every solution `ψ` of the homogeneous adjoint equation `ψ = B ψ`

(`TauCeti.fredholm_alternative_continuousKernel`).

`A` and `B` are compact (`TauCeti.isCompactOperator_of_continuousKernel`) and adjoint for the
bilinear pairing `⟨φ, ψ⟩ = ∫ φ ψ dμ` of continuous functions, by Fubini's theorem; no complex
conjugation enters. No support condition on `μ` is assumed, so this pairing may be degenerate: its
radical consists of the continuous functions vanishing `μ`-almost everywhere, which need not be
`0` when `μ` does not charge every open set. The radical is closed, and the integral operators
vanish on it, since they only see their argument `μ`-almost everywhere. So Fredholm's theorems
for degenerate pairings (`LinearMap.finrank_ker_one_sub_eq_of_ker_le`,
`LinearMap.exists_sub_eq_iff_pairing_of_ker_le`) apply. Bijectivity of `1 - A` is injectivity, by
Riesz's theorem, and so is governed by the dimension of the nullspace.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Corollary 4.18, p. 55 (for
  Lebesgue measure on a compact Jordan measurable set equal to the closure of its interior).
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ComplexConjugate

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]

variable (μ) in
/-- The bilinear pairing `⟨φ, ψ⟩ = ∫ φ ψ dμ` of continuous functions, without complex
conjugation. -/
private def integralPairing : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜) →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂ 𝕜 (fun φ ψ ↦ ∫ x, φ x * ψ x ∂μ)
    (fun φ₁ φ₂ ψ ↦ by
      simpa [add_mul] using integral_add (Continuous.integrable_of_compactSpace (μ := μ)
        (f := fun x ↦ φ₁ x * ψ x) (by fun_prop)) (Continuous.integrable_of_compactSpace
        (f := fun x ↦ φ₂ x * ψ x) (by fun_prop)))
    (fun c φ ψ ↦ by simp [mul_assoc, integral_const_mul])
    (fun φ ψ₁ ψ₂ ↦ by
      simpa [mul_add] using integral_add (Continuous.integrable_of_compactSpace (μ := μ)
        (f := fun x ↦ φ x * ψ₁ x) (by fun_prop)) (Continuous.integrable_of_compactSpace
        (f := fun x ↦ φ x * ψ₂ x) (by fun_prop)))
    (fun c φ ψ ↦ by simp [mul_left_comm _ c, integral_const_mul])

/-- Unfolding lemma for `integralPairing`. -/
private theorem integralPairing_apply (φ ψ : C(G, 𝕜)) :
    integralPairing μ φ ψ = ∫ x, φ x * ψ x ∂μ :=
  rfl

/-- The pairing is symmetric. -/
private theorem flip_integralPairing : (integralPairing μ (𝕜 := 𝕜)).flip = integralPairing μ := by
  ext φ ψ
  simp [integralPairing_apply, mul_comm]

/-- A continuous function in the radical of the pairing vanishes `μ`-almost everywhere: pair it
with its complex conjugate. -/
private theorem ae_eq_zero_of_mem_ker_integralPairing {φ : C(G, 𝕜)}
    (hφ : φ ∈ LinearMap.ker (integralPairing μ)) : ⇑φ =ᵐ[μ] 0 := by
  have h := LinearMap.congr_fun (LinearMap.mem_ker.1 hφ)
    ⟨fun x ↦ conj (φ x), RCLike.continuous_conj.comp φ.continuous⟩
  simp only [integralPairing_apply, ContinuousMap.coe_mk, RCLike.mul_conj, LinearMap.zero_apply,
    ← RCLike.ofReal_pow, integral_ofReal, RCLike.ofReal_eq_zero] at h
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ‖φ x‖)
    (Continuous.integrable_of_compactSpace (by fun_prop))).1 h
  exact hae.mono fun x hx ↦ by simpa using hx

/-- The radical of the pairing is closed: it is the intersection of the kernels of the
continuous functionals `φ ↦ ∫ φ ψ dμ`. -/
private theorem isClosed_ker_integralPairing :
    IsClosed (LinearMap.ker (integralPairing μ (𝕜 := 𝕜)) : Set C(G, 𝕜)) := by
  have h : (LinearMap.ker (integralPairing μ (𝕜 := 𝕜)) : Set C(G, 𝕜)) =
      ⋂ ψ : C(G, 𝕜), (fun φ : C(G, 𝕜) ↦ ∫ x, (φ * ψ) x ∂μ) ⁻¹' {0} := by
    ext φ
    simp [LinearMap.ext_iff, integralPairing_apply]
  rw [h]
  exact isClosed_iInter fun ψ ↦ isClosed_singleton.preimage
    (continuous_integral_continuousMap.comp (continuous_id.mul continuous_const))

/-- An integral operator vanishes on the radical of the pairing. -/
private theorem IsKernelOperator.ker_integralPairing_le {k : G → G → 𝕜}
    {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hA : IsKernelOperator μ k A) :
    LinearMap.ker (integralPairing μ) ≤ LinearMap.ker (A : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) :=
  fun _ hφ ↦ hA.apply_eq_zero_of_ae_eq_zero (ae_eq_zero_of_mem_ker_integralPairing hφ)

/-- The integral operators of a continuous kernel and of its transpose are adjoint for the
pairing, by Fubini's theorem. -/
private theorem integralPairing_apply_eq_of_isKernelOperator (k : C(G × G, 𝕜))
    {A B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hA : IsKernelOperator μ (fun x y ↦ k (x, y)) A)
    (hB : IsKernelOperator μ (fun x y ↦ k (y, x)) B) (φ ψ : C(G, 𝕜)) :
    integralPairing μ (A φ) ψ = integralPairing μ φ (B ψ) := by
  have h := integral_mul_integral_mul_eq_integral_integral_mul_mul μ ψ.continuous k.continuous
    φ.continuous
  simp only [integralPairing_apply, isKernelOperator_iff.1 hA φ, isKernelOperator_iff.1 hB ψ]
  calc ∫ x, (∫ y, k (x, y) * φ y ∂μ) * ψ x ∂μ = ∫ x, ψ x * ∫ y, k (x, y) * φ y ∂μ ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
    _ = ∫ y, (∫ x, ψ x * k (x, y) ∂μ) * φ y ∂μ := h
    _ = ∫ y, φ y * ∫ x, k (x, y) * ψ x ∂μ ∂μ := integral_congr_ae (.of_forall fun y ↦ by
        dsimp only
        rw [mul_comm, integral_congr_ae (.of_forall fun x ↦ mul_comm (ψ x) (k (x, y)))])

variable (μ) in
/-- **Fredholm's alternative for continuous kernels.** Let `μ` be a finite measure on a compact
space `G`, `k` a continuous kernel, `A` the integral operator of `k` on `C(G, 𝕜)` and `B` that of
the transposed kernel `(x, y) ↦ k(y, x)`. Then `1 - A` is bijective if and only if `1 - B` is,
their nullspaces are finite dimensional of the same dimension, and `φ - A φ = f` is solvable if
and only if `∫ f ψ dμ = 0` for every solution of `ψ = B ψ`. No support condition on `μ` is
needed. -/
theorem fredholm_alternative_continuousKernel (k : C(G × G, 𝕜)) {A B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)}
    (hA : IsKernelOperator μ (fun x y ↦ k (x, y)) A)
    (hB : IsKernelOperator μ (fun x y ↦ k (y, x)) B) :
    (Function.Bijective (1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) ↔
      Function.Bijective (1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜))) ∧
      FiniteDimensional 𝕜
        (LinearMap.ker ((1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      FiniteDimensional 𝕜
        (LinearMap.ker ((1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      finrank 𝕜 (LinearMap.ker ((1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) =
        finrank 𝕜 (LinearMap.ker ((1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      ∀ f : C(G, 𝕜), (∃ φ, φ - A φ = f) ↔ ∀ ψ, B ψ = ψ → ∫ x, f x * ψ x ∂μ = 0 := by
  have hAc := isCompactOperator_of_continuousKernel μ k hA
  have hBc := isCompactOperator_of_continuousKernel μ (k.comp ⟨Prod.swap, continuous_swap⟩) hB
  have hclosed := isClosed_ker_integralPairing (μ := μ) (𝕜 := 𝕜)
  have hBP := hB.ker_integralPairing_le
  rw [← flip_integralPairing] at hBP
  have hAB := integralPairing_apply_eq_of_isKernelOperator k hA hB
  have hclosed' : IsClosed (LinearMap.ker (integralPairing μ (𝕜 := 𝕜)).flip : Set C(G, 𝕜)) := by
    rw [flip_integralPairing]
    exact hclosed
  have hfin := LinearMap.finrank_ker_one_sub_eq_of_ker_le hclosed hclosed' hAc hBc
    hA.ker_integralPairing_le hBP hAB
  -- By Riesz's theorem, `1 - T` is bijective for compact `T` exactly when it is injective, that
  -- is, when its finite-dimensional nullspace is `0`.
  have hbij {T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hT : IsCompactOperator T) :
      Function.Bijective (1 - T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) ↔
        finrank 𝕜 (LinearMap.ker ((1 - T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) =
          0 := by
    have := hT.finiteDimensional_ker_one_sub
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe,
      hT.bijective_one_sub_iff_injective]
  refine ⟨by rw [hbij hAc, hbij hBc, hfin], hAc.finiteDimensional_ker_one_sub,
    hBc.finiteDimensional_ker_one_sub, hfin, fun f ↦ ?_⟩
  exact LinearMap.exists_sub_eq_iff_pairing_of_ker_le hclosed hclosed' hAc hBc
    hA.ker_integralPairing_le hBP hAB f

end TauCeti
