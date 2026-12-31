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

Let `ν` and `μ` be measures on `α` and `η` a field of vectors `η x` in real inner product spaces
`F x`. The Lebesgue decomposition `ν = (dν/dμ) μ + ν_s` splits the integral of a `ν`-integrable
vector-valued function `g` as `∫ g dν = ∫ (dν/dμ) g dμ + ∫ g dν_s`
(`MeasureTheory.integral_eq_integral_rnDeriv_smul_add_integral_singularPart`), and so the integral
of a pairing `⟪η, f⟫` as

`∫ ⟪η, f⟫ dν = -∫ ⟪h, f⟫ dμ + ∫ ⟪η, f⟫ dν_s`, where `h = -(dν/dμ) η`

(`MeasureTheory.integral_inner_eq_neg_integral_add_integral_singularPart`). If `ν ≤ Λ μ` and
`|η| ≤ 1`, then `|h| ≤ Λ` (`MeasureTheory.ae_norm_neg_toReal_rnDeriv_smul_le_of_le_smul`).

Conversely, a field `h` and a measure `σ` concentrated on a `μ`-null set `Zᶜ`, carrying a unit field
`η'`, define the unit field `ζ`, equal to `-h/|h|` on `Z` and to `η'` off `Z`, with
`-∫ ⟪h, f⟫ dμ + ∫ ⟪η', f⟫ dσ = ∫ ⟪ζ, f⟫ d(|h| μ + σ)`
(`MeasureTheory.integral_inner_piecewise_withDensity_add`,
`MeasureTheory.ae_norm_piecewise_withDensity_add_eq_one`). If `|h| μ + σ = ν` and `ζ = η`
`ν`-almost everywhere, then `h = -(dν/dμ) η` `μ`-almost everywhere and `η' = η` `σ`-almost
everywhere (`MeasureTheory.ae_eq_neg_toReal_rnDeriv_smul_of_eq_withDensity_add`,
`MeasureTheory.ae_eq_of_eq_withDensity_add_of_ae_eq_piecewise`).

These are the measure-theoretic steps in the Riesz decomposition of the first variation of a
varifold into the generalized mean curvature and boundary measure, and in its uniqueness (Simon,
*Lectures on Geometric Measure Theory*, 39.4).
-/

public section

open Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {F : α → Type*} [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] {μ ν σ : Measure α}

/-- **Integration along the Lebesgue decomposition.** The integral of a `ν`-integrable function `g`
is `∫ (dν/dμ) g dμ + ∫ g dν_s`, with `ν_s` the singular part of `ν` with respect to `μ`. -/
theorem integral_eq_integral_rnDeriv_smul_add_integral_singularPart {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [ν.HaveLebesgueDecomposition μ] {g : α → G}
    (hg : Integrable g ν) :
    ∫ x, g x ∂ν = ∫ x, (ν.rnDeriv μ x).toReal • g x ∂μ + ∫ x, g x ∂ν.singularPart μ := by
  have hd := hg.mono_measure (Measure.withDensity_rnDeriv_le ν μ)
  rw [← hd.integral_withDensity_eq_integral_toReal_smul (ν.measurable_rnDeriv μ).aemeasurable,
    ← integral_add_measure hd (hg.mono_measure (Measure.singularPart_le ν μ)),
    Measure.rnDeriv_add_singularPart]

/-- **Pairing with a unit field along the Lebesgue decomposition.** The integral of `⟪η, f⟫`
against `ν` is `-∫ ⟪h, f⟫ dμ + ∫ ⟪η, f⟫ dν_s` with `h = -(dν/dμ) η` and `ν_s` the singular part
of `ν` with respect to `μ`. -/
theorem integral_inner_eq_neg_integral_add_integral_singularPart
    [ν.HaveLebesgueDecomposition μ] {η f : (x : α) → F x}
    (hi : Integrable (fun x ↦ ⟪η x, f x⟫) ν) :
    ∫ x, ⟪η x, f x⟫ ∂ν = -∫ x, ⟪-(ν.rnDeriv μ x).toReal • η x, f x⟫ ∂μ +
      ∫ x, ⟪η x, f x⟫ ∂ν.singularPart μ := by
  rw [integral_eq_integral_rnDeriv_smul_add_integral_singularPart (μ := μ) hi, ← integral_neg]
  simp [inner_smul_left]

/-- If `ν ≤ Λ μ` and the field `η` has norm at most one `ν`-almost everywhere, then
`h = -(dν/dμ) η` has norm at most `Λ` at `μ`-almost every point. -/
theorem ae_norm_neg_toReal_rnDeriv_smul_le_of_le_smul [SigmaFinite μ] {Λ : ℝ≥0}
    (hν : ν ≤ Λ • μ) {η : (x : α) → F x} (hη : ∀ᵐ x ∂ν, ‖η x‖ ≤ 1) :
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
theorem ae_norm_piecewise_withDensity_add_eq_one (hσZ : σ Z = 0) (hμZ : μ Zᶜ = 0)
    (hf : AEMeasurable (fun x ↦ ‖h x‖ₑ) μ) (hη1 : ∀ᵐ x ∂σ, ‖η' x‖ = 1) :
    ∀ᵐ x ∂(μ.withDensity (fun x ↦ ‖h x‖ₑ) + σ),
      ‖Z.piecewise (fun x ↦ -(‖h x‖⁻¹ • h x)) η' x‖ = 1 := by
  rw [ae_add_measure_iff]
  refine ⟨(ae_withDensity_iff' hf).2 ?_, ?_⟩
  · filter_upwards [TauCeti.ae_piecewise_eq_of_measure_compl_eq_zero hμZ] with x hx hx0
    rw [hx, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa using hx0)]
  · filter_upwards [TauCeti.ae_piecewise_eq_of_measure_eq_zero hσZ, hη1] with x hx hx1
    rw [hx, hx1]

/-- If `μ` vanishes off `Z` and `σ` on `Z`, then `-∫ ⟪h, f⟫ dμ + ∫ ⟪η', f⟫ dσ` is the integral of
`⟪ζ, f⟫` against `|h| μ + σ`, where `ζ` is `-h/|h|` on `Z` and `η'` off `Z`. -/
theorem integral_inner_piecewise_withDensity_add (hσZ : σ Z = 0) (hμZ : μ Zᶜ = 0)
    (hf : AEMeasurable (fun x ↦ ‖h x‖ₑ) μ) {f : (x : α) → F x}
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

/-- **Identifying the density part.** Let `ν` be σ-finite, `σ ⟂ₘ μ`, and let `μ` vanish off `Z`.
If `ν = |h| μ + σ` and `η` agrees `ν`-almost everywhere with the field that is `-h/|h|` on `Z` and
`η'` off `Z`, then `h = -(dν/dμ) η` at `μ`-almost every point. -/
theorem ae_eq_neg_toReal_rnDeriv_smul_of_eq_withDensity_add [SigmaFinite ν] (hσ : σ ⟂ₘ μ)
    (hμZ : μ Zᶜ = 0) (hf : AEMeasurable (fun x ↦ ‖h x‖ₑ) μ)
    (hν : ν = μ.withDensity (fun x ↦ ‖h x‖ₑ) + σ)
    (hη : ∀ᵐ x ∂ν, η x = Z.piecewise (fun x ↦ -(‖h x‖⁻¹ • h x)) η' x) :
    ∀ᵐ x ∂μ, h x = -(ν.rnDeriv μ x).toReal • η x := by
  have : SigmaFinite (μ.withDensity fun x ↦ ‖h x‖ₑ) :=
    Measure.sigmaFinite_of_le _ ((Measure.le_add_right le_rfl).trans_eq hν.symm)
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

/-- **Identifying the singular part.** If `σ` vanishes on `Z`, `ν = |h| μ + σ` and `η` agrees
`ν`-almost everywhere with the field that is `-h/|h|` on `Z` and `η'` off `Z`, then `η' = η` at
`σ`-almost every point. -/
theorem ae_eq_of_eq_withDensity_add_of_ae_eq_piecewise (hσZ : σ Z = 0)
    (hν : ν = μ.withDensity (fun x ↦ ‖h x‖ₑ) + σ)
    (hη : ∀ᵐ x ∂ν, η x = Z.piecewise (fun x ↦ -(‖h x‖⁻¹ • h x)) η' x) :
    ∀ᵐ x ∂σ, η' x = η x := by
  filter_upwards [Measure.absolutelyContinuous_of_le (hν ▸ Measure.le_add_left le_rfl) hη,
    TauCeti.ae_piecewise_eq_of_measure_eq_zero (f := fun x ↦ -(‖h x‖⁻¹ • h x)) (g := η') hσZ]
    with x hη hZ
  rw [hη, hZ]

end Piecewise

end MeasureTheory
