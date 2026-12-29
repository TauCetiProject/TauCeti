/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
import TauCeti.Analysis.Fredholm.DualSystem
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Fredholm's alternative for integral operators

Let `G` be a compact space with a finite measure `μ`, and let `A` and `B` be compact integral
operators on `C(G, 𝕜)`, `(A φ)(x) = ∫ k(x, y) φ(y) dμ(y)` and `(B ψ)(x) = ∫ k'(x, y) ψ(y) dμ(y)`,
that are adjoint for the bilinear pairing `⟨φ, ψ⟩ = ∫ φ ψ dμ`. Then for every scalar `c ≠ 0`

* `c - A` is bijective if and only if `c - B` is;
* the nullspaces of `c - A` and `c - B` are finite dimensional of the same dimension;
* the integral equation of the second kind `c φ - A φ = f` is solvable if and only if
  `∫ f ψ dμ = 0` for every solution `ψ` of the homogeneous adjoint equation `B ψ = c ψ`

(`TauCeti.fredholm_alternative_of_isKernelOperator`). The kernels need not be continuous: weakly
singular kernels, such as those of the boundary integral operators of potential theory, are
covered as soon as their operators are compact and adjoint. For a continuous kernel `k` and its
transpose `k'(x, y) = k(y, x)` both conditions hold automatically
(`TauCeti.isCompactOperator_of_continuousKernel`, and Fubini's theorem), which gives the classical
statement for `c = 1` (`TauCeti.fredholm_alternative_continuousKernel`).

No complex conjugation enters the pairing, and no support condition on `μ` is assumed, so the
pairing may be degenerate: its radical consists of the continuous functions vanishing
`μ`-almost everywhere, which need not be `0` when `μ` does not charge every open set. The radical
is closed, and the integral operators vanish on it, since they only see their argument
`μ`-almost everywhere. So Fredholm's theorems for degenerate pairings
(`LinearMap.finrank_ker_one_sub_eq_of_ker_le`, `LinearMap.exists_sub_eq_iff_pairing_of_ker_le`)
apply to `c⁻¹ A` and `c⁻¹ B`. Bijectivity of `1 - c⁻¹ A` is injectivity, by Riesz's theorem, and
so is governed by the dimension of the nullspace.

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
private theorem integral_apply_mul_of_continuousKernel (k : C(G × G, 𝕜))
    {A B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hA : IsKernelOperator μ (fun x y ↦ k (x, y)) A)
    (hB : IsKernelOperator μ (fun x y ↦ k (y, x)) B) (φ ψ : C(G, 𝕜)) :
    ∫ x, A φ x * ψ x ∂μ = ∫ x, φ x * B ψ x ∂μ :=
  hA.integral_apply_mul hB (.of_bound
    k.continuous.stronglyMeasurable_prod_of_sigmaCompact_of_compact.aestronglyMeasurable ‖k‖
    (.of_forall k.norm_coe_le_norm)) φ ψ

/-- A multiple of an integral operator vanishes on the radical of the pairing. -/
private theorem IsKernelOperator.ker_integralPairing_le_smul {k : G → G → 𝕜}
    {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hA : IsKernelOperator μ k A) (c : 𝕜) :
    LinearMap.ker (integralPairing μ) ≤
      LinearMap.ker ((c • A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) := fun φ hφ ↦ by
  have h0 : A φ = 0 := hA.ker_integralPairing_le hφ
  simp [h0]

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- Over a field, `c • 1 - T = c • (1 - c⁻¹ • T)` for `c ≠ 0`. -/
private theorem smul_one_sub_eq {c : 𝕜} (hc : c ≠ 0) (T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) :
    c • 1 - T = c • (1 - c⁻¹ • T) := by
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The nullspace of `c - T` is that of `1 - c⁻¹ T`, for `c ≠ 0`. -/
private theorem ker_smul_one_sub {c : 𝕜} (hc : c ≠ 0) (T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) :
    LinearMap.ker ((c • 1 - T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) =
      LinearMap.ker ((1 - c⁻¹ • T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) := by
  rw [smul_one_sub_eq hc, ContinuousLinearMap.toLinearMap_smul, LinearMap.ker_smul _ _ hc]

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- For `c ≠ 0` and compact `T`, `c - T` is bijective exactly when the finite-dimensional
nullspace of `1 - c⁻¹ T` is `0`. -/
private theorem bijective_smul_one_sub_iff {c : 𝕜} (hc : c ≠ 0) {T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)}
    (hT : IsCompactOperator T) :
    Function.Bijective (c • 1 - T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) ↔
      finrank 𝕜 (LinearMap.ker
        ((1 - c⁻¹ • T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) = 0 := by
  have hT' : IsCompactOperator (c⁻¹ • T : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) := hT.smul c⁻¹
  have := hT'.finiteDimensional_ker_one_sub
  rw [hT.bijective_smul_one_sub_iff_injective hc, Submodule.finrank_eq_zero,
    ← ker_smul_one_sub hc, LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe]

variable (μ) in
/-- **Fredholm's alternative for compact integral operators.** Let `μ` be a finite measure on a
compact space `G`, and let `A` and `B` be compact integral operators on `C(G, 𝕜)` that are adjoint
for the bilinear pairing `∫ φ ψ dμ`. Then for every `c ≠ 0`, `c - A` is bijective if and only if
`c - B` is, their nullspaces are finite dimensional of the same dimension, and `c φ - A φ = f` is
solvable if and only if `∫ f ψ dμ = 0` for every solution of `B ψ = c ψ`. No continuity of the
kernels and no support condition on `μ` is needed; this covers weakly singular kernels. -/
theorem fredholm_alternative_of_isKernelOperator {c : 𝕜} (hc : c ≠ 0) {k k' : G → G → 𝕜}
    {A B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hA : IsKernelOperator μ k A) (hB : IsKernelOperator μ k' B)
    (hAc : IsCompactOperator A) (hBc : IsCompactOperator B)
    (hAB : ∀ φ ψ, ∫ x, A φ x * ψ x ∂μ = ∫ x, φ x * B ψ x ∂μ) :
    (Function.Bijective (c • 1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) ↔
      Function.Bijective (c • 1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜))) ∧
      FiniteDimensional 𝕜
        (LinearMap.ker ((c • 1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      FiniteDimensional 𝕜
        (LinearMap.ker ((c • 1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      finrank 𝕜 (LinearMap.ker ((c • 1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) =
        finrank 𝕜
          (LinearMap.ker ((c • 1 - B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) ∧
      ∀ f : C(G, 𝕜), (∃ φ, c • φ - A φ = f) ↔ ∀ ψ, B ψ = c • ψ → ∫ x, f x * ψ x ∂μ = 0 := by
  -- Divide by `c`: the operators `c⁻¹ A` and `c⁻¹ B` are again compact, adjoint, and vanish on
  -- the radical of the pairing, so Fredholm's theorems for degenerate pairings apply to them.
  have hAc' := hAc.smul c⁻¹
  have hBc' := hBc.smul c⁻¹
  have hclosed := isClosed_ker_integralPairing (μ := μ) (𝕜 := 𝕜)
  have hclosed' : IsClosed (LinearMap.ker (integralPairing μ (𝕜 := 𝕜)).flip : Set C(G, 𝕜)) := by
    rw [flip_integralPairing]
    exact hclosed
  have hAP := hA.ker_integralPairing_le_smul c⁻¹
  have hBP := hB.ker_integralPairing_le_smul c⁻¹
  rw [← flip_integralPairing] at hBP
  have hAB' (φ ψ : C(G, 𝕜)) : integralPairing μ ((c⁻¹ • A) φ) ψ =
      integralPairing μ φ ((c⁻¹ • B) ψ) := by
    simp only [smul_apply, map_smul, LinearMap.smul_apply, integralPairing_apply, hAB]
  have hfin := LinearMap.finrank_ker_one_sub_eq_of_ker_le hclosed hclosed' hAc' hBc' hAP hBP hAB'
  refine ⟨by rw [bijective_smul_one_sub_iff hc hAc, bijective_smul_one_sub_iff hc hBc, hfin],
    ?_, ?_, by rw [ker_smul_one_sub hc, ker_smul_one_sub hc, hfin], fun f ↦ ?_⟩
  · rw [ker_smul_one_sub hc]
    exact hAc'.finiteDimensional_ker_one_sub
  · rw [ker_smul_one_sub hc]
    exact hBc'.finiteDimensional_ker_one_sub
  have hsolv := LinearMap.exists_sub_eq_iff_pairing_of_ker_le hclosed hclosed' hAc' hBc' hAP hBP
    hAB' (c⁻¹ • f)
  have hφ (φ : C(G, 𝕜)) : c • φ - A φ = f ↔ φ - (c⁻¹ • A) φ = c⁻¹ • f := by
    rw [eq_inv_smul_iff₀ hc, smul_apply, smul_sub, smul_inv_smul₀ hc]
  have hψ (ψ : C(G, 𝕜)) : (c⁻¹ • B) ψ = ψ ↔ B ψ = c • ψ := by
    rw [smul_apply, inv_smul_eq_iff₀ hc]
  refine (exists_congr hφ).trans (hsolv.trans (forall_congr' fun ψ ↦ ?_))
  rw [hψ, integralPairing_apply]
  simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, mul_eq_zero, inv_eq_zero, hc,
    false_or]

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
  have h := fredholm_alternative_of_isKernelOperator μ one_ne_zero hA hB
    (isCompactOperator_of_continuousKernel μ k hA)
    (isCompactOperator_of_continuousKernel μ (k.comp ⟨Prod.swap, continuous_swap⟩) hB)
    (integral_apply_mul_of_continuousKernel k hA hB)
  rw [one_smul] at h
  simpa only [one_smul] using h

end TauCeti
