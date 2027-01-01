/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Convolution.Pointwise
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Integral.AddChar

/-!
# The compact Fourier transform

For a function `f : G → ℂ` on an additive commutative group with a measure `μ` and a character
`ψ : AddChar G Circle`, the Fourier coefficient of `f` at `ψ` is
`cft f μ ψ = ∫ x, f x * conj (ψ x) ∂μ`. The case of interest is a compact abelian group with its
Haar probability measure, where the characters form an orthonormal family; on a finite group with
the uniform measure this is the normalised discrete Fourier transform `𝔼 x, f x * conj (ψ x)`.

This file contains the algebra of the transform: linearity, the coefficients of the indicator
function of a point, the bound `‖cft f μ ψ‖ ≤ ‖f‖₁`, orthogonality of characters, the effect of
modulation, translation, reflection and conjugation, and the identity
`cft (f ⋆ g) = cft f * cft g`. The convolution identity holds on every σ-compact locally compact
abelian group, in particular on every compact one. Addition `G × G → G` is not assumed measurable
for the product σ-algebra, which can fail when `G` is not second countable.

## Main definitions

* `TauCeti.cft`: the compact Fourier transform.

## Main results

* `TauCeti.cft_indicator_singleton`: the Fourier coefficients of the indicator function of a point.
* `TauCeti.norm_cft_le_integral_norm`: `‖cft f μ ψ‖ ≤ ∫ ‖f‖`.
* `TauCeti.cft_addChar`: `cft χ μ ψ` is `1` if `χ = ψ` and `0` otherwise.
* `TauCeti.cft_conj_comp_neg`: the transform of `x ↦ conj (f (-x))` is `conj (cft f μ ψ)`.
* `TauCeti.cft_convolution`: the transform of a convolution is the product of the transforms.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), Chapter 1.
* The name and normalisation follow `cft` in
  [LeanAPAP](https://github.com/YaelDillies/LeanAPAP) (Yaël Dillies and Bhavik Mehta), which treats
  finite abelian groups.
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Convolution

namespace TauCeti

section Defs

variable {G : Type*} [AddMonoid G] [MeasurableSpace G]

/-- The **compact Fourier transform**: the Fourier coefficient
`∫ x, f x * conj (ψ x) ∂μ` of a function `f` at a character `ψ`, with respect to a measure `μ`,
typically the Haar probability measure of a compact abelian group. -/
def cft (f : G → ℂ) (μ : Measure G) (ψ : AddChar G Circle) : ℂ :=
  ∫ x, f x * conj (ψ x : ℂ) ∂μ

variable {f g : G → ℂ} {μ : Measure G} {ψ : AddChar G Circle}

/-- The defining formula of the compact Fourier transform. -/
theorem cft_def (f : G → ℂ) (μ : Measure G) (ψ : AddChar G Circle) :
    cft f μ ψ = ∫ x, f x * conj (ψ x : ℂ) ∂μ := (rfl)

/-- The Fourier coefficients only depend on the almost-everywhere class of the function. -/
theorem cft_congr_ae (h : f =ᵐ[μ] g) (ψ : AddChar G Circle) : cft f μ ψ = cft g μ ψ :=
  integral_congr_ae <| h.mono fun x hx ↦ by simp only [hx]

/-- The Fourier coefficient at the trivial character is the integral. -/
@[simp]
theorem cft_one_right (f : G → ℂ) (μ : Measure G) : cft f μ 1 = ∫ x, f x ∂μ := by
  simp [cft_def]

/-- The Fourier coefficients of the zero function vanish. -/
@[simp]
theorem cft_zero (μ : Measure G) (ψ : AddChar G Circle) : cft 0 μ ψ = 0 := by
  simp [cft_def]

/-- The Fourier coefficients of the indicator function of a point. -/
theorem cft_indicator_singleton [MeasurableSingletonClass G] (a : G) (μ : Measure G)
    (ψ : AddChar G Circle) :
    cft (({a} : Set G).indicator 1) μ ψ = μ.real {a} * conj (ψ a : ℂ) := by
  have h : (fun x ↦ ({a} : Set G).indicator (1 : G → ℂ) x * conj (ψ x : ℂ)) =
      ({a} : Set G).indicator fun x ↦ conj (ψ x : ℂ) := by
    ext x
    by_cases hx : x ∈ ({a} : Set G) <;> simp [hx]
  rw [cft_def, h, integral_indicator (measurableSet_singleton a), integral_singleton,
    Complex.real_smul]

/-- The compact Fourier transform commutes with scalar multiplication. -/
@[simp]
theorem cft_smul (c : ℂ) (f : G → ℂ) (μ : Measure G) (ψ : AddChar G Circle) :
    cft (c • f) μ ψ = c * cft f μ ψ := by
  simp [cft_def, mul_assoc, integral_const_mul]

/-- The compact Fourier transform commutes with negation. -/
@[simp]
theorem cft_neg (f : G → ℂ) (μ : Measure G) (ψ : AddChar G Circle) :
    cft (-f) μ ψ = -cft f μ ψ := by
  simp [cft_def, integral_neg]

/-- A Fourier coefficient is bounded by the `L¹` norm. -/
theorem norm_cft_le_integral_norm (f : G → ℂ) (μ : Measure G) (ψ : AddChar G Circle) :
    ‖cft f μ ψ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  (norm_integral_le_integral_norm _).trans_eq <| by simp

/-- The integrand of a Fourier coefficient of an integrable function is integrable. -/
theorem _root_.MeasureTheory.Integrable.mul_conj_addChar (hf : Integrable f μ)
    (hψ : AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) :
    Integrable (fun x ↦ f x * conj (ψ x : ℂ)) μ :=
  hf.mul_bdd (c := 1) (Complex.continuous_conj.comp_aestronglyMeasurable hψ)
    (.of_forall fun x ↦ by simp)

/-- The compact Fourier transform is additive on integrable functions. -/
theorem cft_add (hf : Integrable f μ) (hg : Integrable g μ)
    (hψ : AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) :
    cft (f + g) μ ψ = cft f μ ψ + cft g μ ψ := by
  simp only [cft_def, Pi.add_apply, add_mul]
  exact integral_add (hf.mul_conj_addChar hψ) (hg.mul_conj_addChar hψ)

/-- The compact Fourier transform commutes with subtraction of integrable functions. -/
theorem cft_sub (hf : Integrable f μ) (hg : Integrable g μ)
    (hψ : AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) :
    cft (f - g) μ ψ = cft f μ ψ - cft g μ ψ := by
  simp only [cft_def, Pi.sub_apply, sub_mul]
  exact integral_sub (hf.mul_conj_addChar hψ) (hg.mul_conj_addChar hψ)

end Defs

section Group

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] {μ : Measure G}

/-- Multiplying a function by a character translates its Fourier transform. -/
theorem cft_addChar_mul (χ : AddChar G Circle) (f : G → ℂ) (μ : Measure G)
    (ψ : AddChar G Circle) : cft (fun x ↦ (χ x : ℂ) * f x) μ ψ = cft f μ (ψ * χ⁻¹) := by
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [mul_apply, AddChar.inv_apply', Circle.coe_mul, Circle.coe_inv_eq_conj,
    map_mul, Complex.conj_conj]
  ring

/-- **Orthogonality of characters**: the Fourier coefficient of the character `χ` at `ψ` is `1` if
`χ = ψ` and `0` otherwise. -/
theorem cft_addChar [MeasurableAdd G] [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (χ ψ : AddChar G Circle) : cft (fun x ↦ (χ x : ℂ)) μ ψ = if χ = ψ then 1 else 0 := by
  have h (x : G) : (χ x : ℂ) * conj (ψ x : ℂ) = ((χ * ψ⁻¹ : AddChar G Circle) x : ℂ) := by
    rw [mul_apply, AddChar.inv_apply', Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp_rw [cft_def, h, AddChar.integral_eq_ite, mul_inv_eq_one]

/-- The Fourier coefficients of the complex conjugate of a function. -/
theorem cft_conj (f : G → ℂ) (μ : Measure G) (ψ : AddChar G Circle) :
    cft (fun x ↦ conj (f x)) μ ψ = conj (cft f μ ψ⁻¹) := by
  rw [cft_def, cft_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [AddChar.inv_apply', Circle.coe_inv_eq_conj, map_mul, Complex.conj_conj]

/-- The Fourier coefficients of `x ↦ f (-x)`. -/
theorem cft_comp_neg [MeasurableNeg G] [μ.IsNegInvariant] (f : G → ℂ) (ψ : AddChar G Circle) :
    cft (fun x ↦ f (-x)) μ ψ = cft f μ ψ⁻¹ := by
  rw [cft_def, cft_def, ← integral_neg_eq_self]
  simp

/-- **Reflection**: the Fourier coefficients of `x ↦ conj (f (-x))` are the complex conjugates of
those of `f`. -/
theorem cft_conj_comp_neg [MeasurableNeg G] [μ.IsNegInvariant] (f : G → ℂ)
    (ψ : AddChar G Circle) : cft (fun x ↦ conj (f (-x))) μ ψ = conj (cft f μ ψ) := by
  rw [cft_conj (fun x ↦ f (-x)), cft_comp_neg, inv_inv]

/-- Translating a function multiplies its Fourier transform by a character. -/
theorem cft_comp_add_right [MeasurableAdd G] [μ.IsAddLeftInvariant] (f : G → ℂ) (a : G)
    (ψ : AddChar G Circle) : cft (fun x ↦ f (x + a)) μ ψ = ψ a * cft f μ ψ := by
  rw [cft_def, cft_def, ← integral_const_mul,
    ← integral_add_right_eq_self (fun x ↦ (ψ a : ℂ) * (f x * conj (ψ x : ℂ))) a]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h : (ψ a : ℂ) * conj (ψ a : ℂ) = 1 := by simp [Complex.mul_conj]
  simp only [AddChar.map_add_eq_mul, Circle.coe_mul, map_mul]
  linear_combination (-(f (x + a) * conj (ψ x : ℂ))) * h

/-- The Fourier coefficients of `x ↦ f (a - x)`. -/
theorem cft_comp_sub_left [MeasurableAdd G] [MeasurableNeg G] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] (f : G → ℂ) (a : G) (ψ : AddChar G Circle) :
    cft (fun x ↦ f (a - x)) μ ψ = conj (ψ a : ℂ) * cft f μ ψ⁻¹ := by
  have h (x : G) : a - x = -x + a := by abel
  simp_rw [h, cft_comp_neg (fun x ↦ f (x + a)), cft_comp_add_right, AddChar.inv_apply',
    Circle.coe_inv_eq_conj]

/-- **The convolution identity** on a σ-compact locally compact abelian group: the Fourier
transform of the convolution of two integrable functions is the product of their Fourier transforms.
The hypotheses on `μ` hold for every Haar measure on a compact abelian group. -/
theorem cft_convolution [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [BorelSpace G] [μ.IsAddLeftInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    {ψ : AddChar G Circle} (hψ : Continuous ψ) :
    cft (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) μ ψ = cft f μ ψ * cft g μ ψ := by
  have hψ' : AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ :=
    (continuous_subtypeVal.comp hψ).aestronglyMeasurable
  -- Multiplying a convolution by a character multiplies both factors by it.
  have h (x : G) : (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) x * conj (ψ x : ℂ) =
      ∫ y, (f y * conj (ψ y : ℂ)) • (g (-y + x) * conj (ψ (-y + x) : ℂ)) ∂μ := by
    rw [convolution_def, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hx : ψ x = ψ y * ψ (-y + x) := by rw [← AddChar.map_add_eq_mul, add_neg_cancel_left]
    simp only [ContinuousLinearMap.mul_apply', smul_eq_mul, hx, Circle.coe_mul, map_mul,
      sub_eq_neg_add]
    ring
  -- Fubini's theorem for convolutions is stated for multiplicative groups. We apply it to
  -- `Multiplicative G`, a type synonym of `G` in which `y⁻¹ * x` is by definition `-y + x`.
  have : SigmaCompactSpace (Multiplicative G) := inferInstanceAs (SigmaCompactSpace G)
  have : IsLocallyFiniteMeasure (α := Multiplicative G) μ :=
    inferInstanceAs (IsLocallyFiniteMeasure μ)
  have : Measure.InnerRegularCompactLTTop (X := Multiplicative G) μ :=
    inferInstanceAs μ.InnerRegularCompactLTTop
  have h_fubini {u v : G → ℂ} (hu : Integrable u μ) (hv : Integrable v μ) :
      ∫ x, ∫ y, u y • v (-y + x) ∂μ ∂μ = (∫ y, u y ∂μ) • ∫ x, v x ∂μ :=
    Integrable.integral_integral_smul_comp_inv_mul (G := Multiplicative G) (μ := μ) hu hv
  simp_rw [cft_def _ μ ψ, h]
  exact h_fubini (hf.mul_conj_addChar hψ') (hg.mul_conj_addChar hψ')

end Group

end TauCeti

end
