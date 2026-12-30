/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Function.Holder

/-!
# Cross-covariance operators and conditional expectations

Let `ρ` be the joint law of a pair `(x, y)` in `X × Y`, let `κ` be a conditional kernel of `y` given
`x`, and let `φ : X → H` and `ψ : Y → G` be square integrable feature maps into real Hilbert spaces.
The uncentred covariance operator `C_XX` and the cross-covariance operators `C_XY` and `C_YX` are

`C_XX f = E[⟪f, φ x⟫ φ x]`, `C_XY g = E[⟪g, ψ y⟫ φ x]`, `C_YX h = E[⟪h, φ x⟫ ψ y]`.

They are written out as integrals here. If `f` represents the conditional expectation of `⟪g, ψ y⟫`,
that is, `⟪f, φ x⟫ = E[⟪g, ψ y⟫ | x]` for almost every `x`, then `C_XX f = C_XY g`. Since `C_YX` is
the adjoint of `C_XY`, it follows that `⟪g, C_YX h⟫ = ⟪f, C_XX h⟫` for every `h`.

## Main results

* `MeasureTheory.Measure.integral_smul_fst_eq_of_ae_eq_integral`: `E[u(x) φ x] = E[v(x, y) φ x]` if
  `u(x) = E[v(x, y) | x]` almost surely and `v φ` is integrable.
* `MeasureTheory.Measure.integral_inner_smul_fst_eq_of_ae_eq_integral`: `C_XX f = C_XY g` if `f`
  represents the conditional expectation of `⟪g, ψ y⟫`.
* `MeasureTheory.MemLp.inner_integral_inner_smul_comm`: `C_YX` and `C_XY` are adjoint to each other.
* `MeasureTheory.Measure.inner_integral_inner_smul_eq_of_ae_eq_integral`:
  `⟪g, C_YX h⟫ = ⟪f, C_XX h⟫` if `f` represents the conditional expectation of `⟪g, ψ y⟫`.

## References

* L. Song, J. Huang, A. Smola, K. Fukumizu, *Hilbert space embeddings of conditional
  distributions with applications to dynamical systems*, ICML 2009.
* K. Fukumizu, F. R. Bach, M. I. Jordan, *Dimensionality reduction for supervised learning with
  reproducing kernel Hilbert spaces*, J. Mach. Learn. Res. 5 (2004), 73–99.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Pulling out a function of the first variable.** Let `κ` be a conditional kernel of a measure
`ρ` on `X × Y`. If `u x = ∫ v (x, y) dκ(x)` for almost every `x`, then `u φ` and `v φ` have the same
integral, for every `φ : X → E` such that `v φ` is integrable. -/
theorem Measure.integral_smul_fst_eq_of_ae_eq_integral {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] (ρ : Measure (X × Y))
    (κ : Kernel X Y) [ρ.IsCondKernel κ] {u : X → 𝕜} {v : X × Y → 𝕜} {φ : X → E}
    (hu : ∀ᵐ x ∂ρ.fst, u x = ∫ y, v (x, y) ∂κ x) (hv : Integrable (fun z ↦ v z • φ z.1) ρ) :
    ∫ x, u x • φ x ∂ρ.fst = ∫ z, v z • φ z.1 ∂ρ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  by_cases h : SFinite ρ.fst ∧ IsSFiniteKernel κ
  · obtain ⟨_, _⟩ := h
    have hρ := ρ.disintegrate κ
    nth_rw 2 [← hρ]
    rw [Measure.integral_compProd (hρ.symm ▸ hv)]
    refine integral_congr_ae (hu.mono fun x hx ↦ ?_)
    simp only [hx, integral_smul_const]
  · -- Otherwise the composition product `ρ.fst ⊗ₘ κ = ρ` is zero by convention.
    have h0 : ρ = 0 := by
      rw [← ρ.disintegrate κ]
      by_cases hs : SFinite ρ.fst
      · exact Measure.compProd_of_not_isSFiniteKernel _ _ fun hκ ↦ h ⟨hs, hκ⟩
      · exact Measure.compProd_of_not_sfinite _ _ hs
    simp [h0]

variable {Ω H G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **The covariance identity.** Let `κ` be a conditional kernel of a measure `ρ` on `X × Y`, and
let `φ` and `ψ` be square integrable under the marginals of `ρ`, with values in real inner product
spaces. If `⟪f, φ x⟫ = ∫ ⟪g, ψ y⟫ dκ(x)` for almost every `x`, then
`E[⟪f, φ x⟫ φ x] = E[⟪g, ψ y⟫ φ x]`. -/
theorem Measure.integral_inner_smul_fst_eq_of_ae_eq_integral (ρ : Measure (X × Y))
    (κ : Kernel X Y) [ρ.IsCondKernel κ] {φ : X → H} {ψ : Y → G} (hφ : MemLp φ 2 ρ.fst)
    (hψ : MemLp ψ 2 ρ.snd) {f : H} {g : G}
    (hf : ∀ᵐ x ∂ρ.fst, ⟪f, φ x⟫_ℝ = ∫ y, ⟪g, ψ y⟫_ℝ ∂κ x) :
    ∫ x, ⟪f, φ x⟫_ℝ • φ x ∂ρ.fst = ∫ z, ⟪g, ψ z.2⟫_ℝ • φ z.1 ∂ρ :=
  ρ.integral_smul_fst_eq_of_ae_eq_integral κ hf <|
    ((hψ.comp_measurePreserving ⟨measurable_snd, rfl⟩).const_inner g).integrable_smul
      (hφ.comp_measurePreserving ⟨measurable_fst, rfl⟩)

variable [CompleteSpace H] [CompleteSpace G]

/-- **The two cross-covariance operators are adjoint to each other.** For square integrable `φ` and
`ψ` with values in real Hilbert spaces, `⟪g, E[⟪h, φ⟫ ψ]⟫ = ⟪h, E[⟪g, ψ⟫ φ]⟫`. -/
theorem MemLp.inner_integral_inner_smul_comm {μ : Measure Ω} {φ : Ω → H} {ψ : Ω → G}
    (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) (h : H) (g : G) :
    ⟪g, ∫ ω, ⟪h, φ ω⟫_ℝ • ψ ω ∂μ⟫_ℝ = ⟪h, ∫ ω, ⟪g, ψ ω⟫_ℝ • φ ω ∂μ⟫_ℝ := by
  have h₁ : Integrable (fun ω ↦ ⟪h, φ ω⟫_ℝ • ψ ω) μ := (hφ.const_inner h).integrable_smul hψ
  have h₂ : Integrable (fun ω ↦ ⟪g, ψ ω⟫_ℝ • φ ω) μ := (hψ.const_inner g).integrable_smul hφ
  rw [← integral_inner h₁, ← integral_inner h₂]
  simp only [real_inner_smul_right, mul_comm]

/-- **Cross-covariance and conditional expectation.** Let `κ` be a conditional kernel of a measure
`ρ` on `X × Y`, and let `φ` and `ψ` be square integrable under the marginals of `ρ`, with values in
real Hilbert spaces. If `⟪f, φ x⟫ = ∫ ⟪g, ψ y⟫ dκ(x)` for almost every `x`, then
`⟪g, E[⟪h, φ⟫ ψ]⟫ = ⟪f, E[⟪h, φ⟫ φ]⟫` for every `h`. -/
theorem Measure.inner_integral_inner_smul_eq_of_ae_eq_integral (ρ : Measure (X × Y))
    (κ : Kernel X Y) [ρ.IsCondKernel κ] {φ : X → H} {ψ : Y → G} (hφ : MemLp φ 2 ρ.fst)
    (hψ : MemLp ψ 2 ρ.snd) {f : H} {g : G}
    (hf : ∀ᵐ x ∂ρ.fst, ⟪f, φ x⟫_ℝ = ∫ y, ⟪g, ψ y⟫_ℝ ∂κ x) (h : H) :
    ⟪g, ∫ z, ⟪h, φ z.1⟫_ℝ • ψ z.2 ∂ρ⟫_ℝ = ⟪f, ∫ x, ⟪h, φ x⟫_ℝ • φ x ∂ρ.fst⟫_ℝ := by
  have hφ' : MemLp (fun z : X × Y ↦ φ z.1) 2 ρ :=
    hφ.comp_measurePreserving ⟨measurable_fst, rfl⟩
  have hψ' : MemLp (fun z : X × Y ↦ ψ z.2) 2 ρ :=
    hψ.comp_measurePreserving ⟨measurable_snd, rfl⟩
  rw [hφ'.inner_integral_inner_smul_comm hψ',
    ← ρ.integral_inner_smul_fst_eq_of_ae_eq_integral κ hφ hψ hf,
    hφ.inner_integral_inner_smul_comm hφ]

end MeasureTheory
