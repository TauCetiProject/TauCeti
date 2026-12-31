/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OuterMeasure.AE

/-!
# Pairings with a unit field along a Lebesgue decomposition

Let `ν` and `μ` be measures on `α` such that `ν` has a Lebesgue decomposition
`ν = (dν/dμ) μ + ν_s` with respect to `μ`. It splits the integral of a `ν`-integrable vector-valued
function `g` as `∫ g dν = ∫ (dν/dμ) g dμ + ∫ g dν_s`
(`MeasureTheory.Integrable.integral_eq_integral_rnDeriv_smul_add_integral_singularPart`). So for
fields `η` and `f` of vectors in real inner product spaces `F x` with `⟪η, f⟫` integrable for `ν`,

`∫ ⟪η, f⟫ dν = -∫ ⟪h, f⟫ dμ + ∫ ⟪η, f⟫ dν_s`, where `h = -(dν/dμ) η`

(`MeasureTheory.Integrable.integral_inner_eq_neg_integral_add_integral_singularPart`). If `μ` is
σ-finite, `ν ≤ Λ μ` and `|η| ≤ 1` `ν`-almost everywhere, then `|h| ≤ Λ` `μ`-almost everywhere
(`MeasureTheory.ae_norm_neg_toReal_rnDeriv_smul_le_of_le_smul`).

Conversely, let `h` be a field with `|h|` a.e. measurable for `μ`, and `σ` a measure carrying a unit
field `η'`, such that `σ` vanishes on `Z` and `μ` vanishes off `Z`. Let `ζ` be the field equal to
`-h/|h|` on `Z` and to `η'` off `Z`. It has norm one almost everywhere for `|h| μ + σ`
(`MeasureTheory.ae_norm_piecewise_withDensity_add_eq_one`), and if `⟪ζ, f⟫` is integrable for
`|h| μ + σ`, then `-∫ ⟪h, f⟫ dμ + ∫ ⟪η', f⟫ dσ = ∫ ⟪ζ, f⟫ d(|h| μ + σ)`
(`MeasureTheory.integral_inner_piecewise_withDensity_add`).

If moreover `|h| μ + σ = ν` and `ζ = η` `ν`-almost everywhere, then `η' = η` `σ`-almost everywhere
(`MeasureTheory.Measure.AbsolutelyContinuous.ae_eq_of_ae_eq_piecewise`), and if `|h| μ` is σ-finite
and `σ` is singular to `μ`, then `h = -(dν/dμ) η` `μ`-almost everywhere
(`MeasureTheory.Measure.MutuallySingular.ae_eq_neg_toReal_rnDeriv_smul_of_eq_withDensity_add`).

These are the measure-theoretic steps in the Riesz decomposition of the first variation of a
varifold into the generalized mean curvature and boundary measure, and in its uniqueness (Simon,
*Lectures on Geometric Measure Theory*, 39.4).
-/

public section

open Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {F : α → Type*} [∀ x, NormedAddCommGroup (F x)]
  {μ ν σ : Measure α}

/-- **Integration along the Lebesgue decomposition.** The integral of a `ν`-integrable function `g`
is `∫ (dν/dμ) g dμ + ∫ g dν_s`, with `ν_s` the singular part of `ν` with respect to `μ`. -/
theorem Integrable.integral_eq_integral_rnDeriv_smul_add_integral_singularPart {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [ν.HaveLebesgueDecomposition μ] {g : α → G}
    (hg : Integrable g ν) :
    ∫ x, g x ∂ν = ∫ x, (ν.rnDeriv μ x).toReal • g x ∂μ + ∫ x, g x ∂ν.singularPart μ := by
  have hd := hg.mono_measure (Measure.withDensity_rnDeriv_le ν μ)
  rw [← hd.integral_withDensity_eq_integral_toReal_smul (ν.measurable_rnDeriv μ).aemeasurable,
    ← integral_add_measure hd (hg.mono_measure (Measure.singularPart_le ν μ)),
    Measure.rnDeriv_add_singularPart]

/-- **Pairing with a field along the Lebesgue decomposition.** If `⟪η, f⟫` is integrable for `ν`,
its integral against `ν` is `-∫ ⟪h, f⟫ dμ + ∫ ⟪η, f⟫ dν_s` with `h = -(dν/dμ) η` and `ν_s` the
singular part of `ν` with respect to `μ`. -/
theorem Integrable.integral_inner_eq_neg_integral_add_integral_singularPart
    [∀ x, InnerProductSpace ℝ (F x)] [ν.HaveLebesgueDecomposition μ] {η f : (x : α) → F x}
    (hi : Integrable (fun x ↦ ⟪η x, f x⟫) ν) :
    ∫ x, ⟪η x, f x⟫ ∂ν = -∫ x, ⟪-(ν.rnDeriv μ x).toReal • η x, f x⟫ ∂μ +
      ∫ x, ⟪η x, f x⟫ ∂ν.singularPart μ := by
  rw [hi.integral_eq_integral_rnDeriv_smul_add_integral_singularPart (μ := μ), ← integral_neg]
  simp [inner_smul_left]

/-- If `μ` is σ-finite, `ν ≤ Λ μ` and the field `η` has norm at most one `ν`-almost everywhere, then
`h = -(dν/dμ) η` has norm at most `Λ` at `μ`-almost every point. -/
theorem ae_norm_neg_toReal_rnDeriv_smul_le_of_le_smul [∀ x, NormedSpace ℝ (F x)]
    [SigmaFinite μ] {Λ : ℝ≥0} (hν : ν ≤ Λ • μ) {η : (x : α) → F x}
    (hη : ∀ᵐ x ∂ν, ‖η x‖ ≤ 1) :
    ∀ᵐ x ∂μ, ‖-(ν.rnDeriv μ x).toReal • η x‖ ≤ Λ := by
  filter_upwards [Measure.rnDeriv_le_of_le_smul (μ := ν) (c := Λ) (by rwa [ENNReal.smul_def] at hν),
    Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := μ) (ae_iff.1 hη)] with x hx h0
  by_cases h1 : ‖η x‖ ≤ 1
  · rw [norm_smul, norm_neg, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg h1).trans
      (ENNReal.toReal_mono ENNReal.coe_ne_top hx)
  · simp [h0 h1]

section Piecewise

variable {Z : Set α} [DecidablePred (· ∈ Z)] {h η' : (x : α) → F x}

/-- The field equal to `-h/|h|` on `Z` and to a unit field `η'` off `Z` has norm one almost
everywhere for `|h| μ + σ`, if `μ` vanishes off `Z` and `σ` on `Z`. -/
theorem ae_norm_piecewise_withDensity_add_eq_one [∀ x, NormedSpace ℝ (F x)] (hσZ : σ Z = 0)
    (hμZ : μ Zᶜ = 0) (hf : AEMeasurable (fun x ↦ ‖h x‖ₑ) μ)
    (hη1 : ∀ᵐ x ∂σ, ‖η' x‖ = 1) :
    ∀ᵐ x ∂(μ.withDensity (fun x ↦ ‖h x‖ₑ) + σ),
      ‖Z.piecewise (fun x ↦ -(‖h x‖⁻¹ • h x)) η' x‖ = 1 := by
  rw [ae_add_measure_iff]
  refine ⟨(ae_withDensity_iff' hf).2 ?_, ?_⟩
  · filter_upwards [TauCeti.ae_piecewise_eq_of_measure_compl_eq_zero hμZ] with x hx hx0
    rw [hx, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa using hx0)]
  · filter_upwards [TauCeti.ae_piecewise_eq_of_measure_eq_zero hσZ, hη1] with x hx hx1
    rw [hx, hx1]

/-- Let `μ` vanish off `Z` and `σ` on `Z`, let `|h|` be a.e. measurable for `μ`, and let `ζ` be the
field equal to `-h/|h|` on `Z` and to `η'` off `Z`. If `⟪ζ, f⟫` is integrable for `|h| μ + σ`, then
its integral against `|h| μ + σ` is `-∫ ⟪h, f⟫ dμ + ∫ ⟪η', f⟫ dσ`. -/
theorem integral_inner_piecewise_withDensity_add [∀ x, InnerProductSpace ℝ (F x)] (hσZ : σ Z = 0)
    (hμZ : μ Zᶜ = 0) (hf : AEMeasurable (fun x ↦ ‖h x‖ₑ) μ) {f : (x : α) → F x}
    (hi : Integrable (fun x ↦ ⟪Z.piecewise (fun x ↦ -(‖h x‖⁻¹ • h x)) η' x, f x⟫)
      (μ.withDensity (fun x ↦ ‖h x‖ₑ) + σ)) :
    ∫ x, ⟪Z.piecewise (fun x ↦ -(‖h x‖⁻¹ • h x)) η' x, f x⟫
        ∂(μ.withDensity (fun x ↦ ‖h x‖ₑ) + σ) =
      -∫ x, ⟪h x, f x⟫ ∂μ + ∫ x, ⟪η' x, f x⟫ ∂σ := by
  have hζμ := TauCeti.ae_piecewise_eq_of_measure_compl_eq_zero
    (f := fun x ↦ -(‖h x‖⁻¹ • h x)) (g := η') hμZ
  have hζσ := TauCeti.ae_piecewise_eq_of_measure_eq_zero
    (f := fun x ↦ -(‖h x‖⁻¹ • h x)) (g := η') hσZ
  rw [TauCeti.MeasureTheory.integral_withDensity_add hf (ae_of_all _ fun _ ↦ eNorm_lt_top) hi,
    ← integral_neg]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hζμ] with x hx
    rcases eq_or_ne (h x) 0 with h0 | h0
    · simp [hx, h0]
    · simp [hx, inner_smul_left, h0]
  · exact integral_congr_ae (hζσ.mono fun x hx ↦ by simp only [hx])

variable {η : (x : α) → F x}

/-- **Identifying the density part.** Let `|h| μ` be σ-finite, `σ ⟂ₘ μ`, and let `μ` vanish off `Z`.
If `ν = |h| μ + σ` and `η` agrees `ν`-almost everywhere with the field that is `-h/|h|` on `Z` and
`η'` off `Z`, then `h = -(dν/dμ) η` at `μ`-almost every point. -/
theorem Measure.MutuallySingular.ae_eq_neg_toReal_rnDeriv_smul_of_eq_withDensity_add
    [∀ x, NormedSpace ℝ (F x)] [SigmaFinite (μ.withDensity fun x ↦ ‖h x‖ₑ)] (hσ : σ ⟂ₘ μ)
    (hμZ : μ Zᶜ = 0) (hf : AEMeasurable (fun x ↦ ‖h x‖ₑ) μ)
    (hν : ν = μ.withDensity (fun x ↦ ‖h x‖ₑ) + σ)
    (hη : ∀ᵐ x ∂ν, η x = Z.piecewise (fun x ↦ -(‖h x‖⁻¹ • h x)) η' x) :
    ∀ᵐ x ∂μ, h x = -(ν.rnDeriv μ x).toReal • η x := by
  have hr := (withDensity_eq_iff_of_sigmaFinite_withDensity hf
    (Measure.measurable_rnDeriv _ _).aemeasurable).1
      (Measure.eq_withDensity_rnDeriv₀ hf hσ (hν.trans (add_comm _ _)))
  have hη' := (ae_withDensity_iff' hf).1
    (Measure.absolutelyContinuous_of_le (hν ▸ Measure.le_add_right le_rfl) hη)
  filter_upwards [hr, hη', TauCeti.ae_piecewise_eq_of_measure_compl_eq_zero
    (f := fun x ↦ -(‖h x‖⁻¹ • h x)) (g := η') hμZ] with x hr hη hZ
  rw [← hr, toReal_eNorm]
  rcases eq_or_ne (h x) 0 with h0 | h0
  · simp [h0]
  · rw [hη (by simpa using h0), hZ]
    simp [smul_smul, h0]

end Piecewise

/-- **Identifying the singular part.** If `σ ≪ ν` vanishes on `Z` and `η` agrees `ν`-almost
everywhere with the function that is `f` on `Z` and `g` off `Z`, then `g = η` at `σ`-almost every
point. -/
theorem Measure.AbsolutelyContinuous.ae_eq_of_ae_eq_piecewise {β : α → Type*} {Z : Set α}
    [DecidablePred (· ∈ Z)] {f g η : (x : α) → β x} (hσν : σ ≪ ν) (hσZ : σ Z = 0)
    (hη : ∀ᵐ x ∂ν, η x = Z.piecewise f g x) : ∀ᵐ x ∂σ, g x = η x := by
  filter_upwards [hσν hη, TauCeti.ae_piecewise_eq_of_measure_eq_zero (f := f) (g := g) hσZ]
    with x hη hZ
  rw [hη, hZ]

end MeasureTheory
