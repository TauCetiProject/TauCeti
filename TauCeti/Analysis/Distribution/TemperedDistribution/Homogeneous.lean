/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Weighted
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Weighted

/-!
# Homogeneity of tempered distributions

A tempered distribution `u` is **homogeneous of degree `γ ∈ ℂ`** if `u (a ·) = a^γ u` for every
`a > 0` (`TemperedDistribution.IsHomogeneous`). The Fourier transform exchanges the degrees `γ`
and `-n - γ` (`TemperedDistribution.isHomogeneous_fourier_iff`), and the point mass at the origin
is homogeneous of degree `-n` (`TemperedDistribution.isHomogeneous_delta_zero`), consistently with
`𝓕 δ₀ = 1`, which is homogeneous of degree `0`. A function `g` with `g (a x) = a^γ g (x)` for
every `a > 0` gives a homogeneous distribution of degree `γ`
(`TemperedDistribution.isHomogeneous_ofIntegrableWeighted`), and for an admissible `g` this
characterizes homogeneity of its distribution
(`TemperedDistribution.isHomogeneous_ofIntegrableWeighted_iff`).

The proofs follow B. Braams, `lean-SFIT`, files `SFIT/Fourier/Basic/Distribution.lean` and
`SFIT/Fourier/Distribution.lean` (<https://github.com/bjbraams/lean-SFIT>).

## Main definitions

* `TemperedDistribution.IsHomogeneous`: homogeneity of degree `γ`.

## Main results

* `TemperedDistribution.isHomogeneous_iff_forall_apply`: homogeneity on test functions,
  `u (f (a⁻¹ ·)) = a^{n+γ} u f` for every `a > 0`.
* `TemperedDistribution.isHomogeneous_fourier_iff`: `𝓕 u` is homogeneous of degree `-n - γ` if
  and only if `u` is homogeneous of degree `γ`.
* `TemperedDistribution.isHomogeneous_delta_zero`: `δ₀` is homogeneous of degree `-n`.
* `TemperedDistribution.isHomogeneous_ofIntegrableWeighted`: the distribution of a homogeneous
  function of degree `γ` is homogeneous of degree `γ`.
* `TemperedDistribution.isHomogeneous_ofIntegrableWeighted_iff`: for an admissible function,
  homogeneity of its distribution is almost everywhere homogeneity of the function.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Definition 2.3.11
  (p. 124), Proposition 2.3.22 (7) (p. 130) and Exercise 2.3.9 (pp. 132–133).
-/

public noncomputable section

open Module FourierTransform
open scoped SchwartzMap

namespace TemperedDistribution

variable {E F : Type*}

section Dilation

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

/-- A tempered distribution `u` is **homogeneous of degree `γ`** if `u (a ·) = a^γ u` for every
`a > 0`. -/
def IsHomogeneous (u : 𝓢'(E, F)) (γ : ℂ) : Prop :=
  ∀ (a : ℝ) (ha : 0 < a), dilate F ha.ne' u = ((a : ℂ) ^ γ) • u

/-- Homogeneity of degree `γ` is `u (a ·) = a^γ u` for every `a > 0`. -/
theorem isHomogeneous_iff {u : 𝓢'(E, F)} {γ : ℂ} :
    IsHomogeneous u γ ↔ ∀ (a : ℝ) (ha : 0 < a), dilate F ha.ne' u = ((a : ℂ) ^ γ) • u :=
  Iff.rfl

/-- Homogeneity of degree `γ` on test functions, with the Jacobian absorbed into the exponent. -/
theorem isHomogeneous_iff_forall_apply [FiniteDimensional ℝ E] {u : 𝓢'(E, F)} {γ : ℂ} :
    IsHomogeneous u γ ↔ ∀ (a : ℝ) (ha : 0 < a) (f : 𝓢(E, ℂ)),
      u (f.dilate (inv_ne_zero ha.ne')) = (a : ℂ) ^ ((finrank ℝ E : ℂ) + γ) • u f := by
  rw [isHomogeneous_iff]
  refine forall_congr' fun a ↦ forall_congr' fun ha ↦ ?_
  have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have he (f : 𝓢(E, ℂ)) :
      dilate F ha.ne' u f = (((a : ℂ) ^ γ) • u) f ↔
        u (f.dilate (inv_ne_zero ha.ne')) = (a : ℂ) ^ ((finrank ℝ E : ℂ) + γ) • u f := by
    rw [dilate_apply_apply, smul_apply, abs_of_pos ha, Complex.ofReal_inv, Complex.ofReal_pow,
      inv_smul_eq_iff₀ (pow_ne_zero _ hc), Complex.cpow_add _ _ hc, Complex.cpow_natCast,
      smul_smul]
  exact ⟨fun h f ↦ (he f).mp (by rw [h]), fun h ↦ by ext f; exact (he f).mpr (h f)⟩

/-- The dilate of a distribution homogeneous of degree `γ` by `a > 0` is `a^γ u`. -/
theorem IsHomogeneous.dilate_eq {u : 𝓢'(E, F)} {γ : ℂ} (h : IsHomogeneous u γ) {a : ℝ}
    (ha : 0 < a) : dilate F ha.ne' u = ((a : ℂ) ^ γ) • u :=
  h a ha

/-- The zero distribution is homogeneous of every degree. -/
@[simp]
theorem isHomogeneous_zero (γ : ℂ) : IsHomogeneous (0 : 𝓢'(E, F)) γ := fun _ _ ↦ by
  simp

/-- A multiple of a distribution homogeneous of degree `γ` is homogeneous of degree `γ`. -/
theorem IsHomogeneous.smul {u : 𝓢'(E, F)} {γ : ℂ} (h : IsHomogeneous u γ) (c : ℂ) :
    IsHomogeneous (c • u) γ := fun a ha ↦ by
  rw [map_smul, h a ha, smul_comm]

/-- The sum of two distributions homogeneous of degree `γ` is homogeneous of degree `γ`. -/
theorem IsHomogeneous.add {u v : 𝓢'(E, F)} {γ : ℂ} (hu : IsHomogeneous u γ)
    (hv : IsHomogeneous v γ) : IsHomogeneous (u + v) γ := fun a ha ↦ by
  rw [map_add, hu a ha, hv a ha, smul_add]

/-- The difference of two distributions homogeneous of degree `γ` is homogeneous of degree `γ`. -/
theorem IsHomogeneous.sub {u v : 𝓢'(E, F)} {γ : ℂ} (hu : IsHomogeneous u γ)
    (hv : IsHomogeneous v γ) : IsHomogeneous (u - v) γ := fun a ha ↦ by
  rw [map_sub, hu a ha, hv a ha, smul_sub]

end TVS

variable [FiniteDimensional ℝ E]

/-- **`δ₀` is homogeneous of degree `-n`**, `n = dim E`. -/
theorem isHomogeneous_delta_zero : IsHomogeneous (delta (0 : E)) (-(finrank ℝ E : ℂ)) := by
  intro a ha
  rw [dilate_delta, smul_zero, abs_of_pos ha, Complex.cpow_neg, Complex.cpow_natCast]
  simp

end Dilation

section Fourier

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

/-- **Homogeneity under the Fourier transform**: `𝓕 u` is homogeneous of degree `-n - γ` if and
only if `u` is homogeneous of degree `γ`, `n = dim E`. -/
theorem isHomogeneous_fourier_iff {u : 𝓢'(E, F)} {γ : ℂ} :
    IsHomogeneous (𝓕 u) (-(finrank ℝ E : ℂ) - γ) ↔ IsHomogeneous u γ := by
  -- For `a > 0`, `u (a ·) = a^γ u` is equivalent to `(𝓕 u) (a⁻¹ ·) = (a⁻¹)^{-n-γ} 𝓕 u`.
  have he (a : ℝ) (ha : 0 < a) :
      dilate F ha.ne' u = ((a : ℂ) ^ γ) • u ↔
      dilate F (inv_ne_zero ha.ne') (𝓕 u) =
        ((↑(a⁻¹) : ℂ) ^ (-(finrank ℝ E : ℂ) - γ)) • 𝓕 u := by
    have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    -- The scalar identity `(a⁻¹)^{-n-γ} = aⁿ a^γ` for `a > 0`.
    have hs : (a : ℂ)⁻¹ ^ (-(finrank ℝ E : ℂ) - γ) = (a : ℂ) ^ finrank ℝ E * (a : ℂ) ^ γ := by
      rw [Complex.inv_cpow_ofReal_nonneg ha.le, ← Complex.cpow_neg,
        show -(-(finrank ℝ E : ℂ) - γ) = finrank ℝ E + γ by ring, Complex.cpow_add _ _ hc,
        Complex.cpow_natCast]
    rw [← (FourierTransform.fourierCLE ℂ 𝓢'(E, F)).injective.eq_iff,
      FourierTransform.fourierCLE_apply, FourierTransform.fourierCLE_apply, fourier_dilate,
      FourierTransform.fourier_smul, abs_of_pos ha]
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, hs]
    exact (inv_smul_eq_iff₀ (pow_ne_zero _ hc)).trans (by rw [smul_smul])
  refine ⟨fun h a ha ↦ (he a ha).mpr (h _ (inv_pos.mpr ha)), fun h a ha ↦ ?_⟩
  simpa only [inv_inv] using (he a⁻¹ (inv_pos.mpr ha)).mp (h _ (inv_pos.mpr ha))

end Fourier

section Weighted

open MeasureTheory

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {g : E → F} {k : ℕ} {γ : ℂ}

/-- **Homogeneous functions give homogeneous distributions**: if `g (a • x) = a^γ g x` for every
`a > 0` and almost every `x`, then the tempered distribution of `g` is homogeneous of degree `γ`
(Grafakos, Exercise 2.3.9(a)). -/
theorem isHomogeneous_ofIntegrableWeighted
    (hg : ∀ a : ℝ, 0 < a → ∀ᵐ x ∂μ, g (a • x) = ((a : ℂ) ^ γ) • g x) :
    IsHomogeneous (ofIntegrableWeighted g k μ) γ := fun a ha ↦ by
  rw [dilate_ofIntegrableWeighted, ofIntegrableWeighted_congr (g := ((a : ℂ) ^ γ) • g) (hg a ha),
    ofIntegrableWeighted_smul]

/-- For a function `g` admissible for the exponent `k`, the tempered distribution of `g` is
homogeneous of degree `γ` if and only if `g (a • x) = a^γ g x` for every `a > 0` and almost
every `x`. -/
theorem isHomogeneous_ofIntegrableWeighted_iff
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) :
    IsHomogeneous (ofIntegrableWeighted g k μ) γ ↔
      ∀ a : ℝ, 0 < a → ∀ᵐ x ∂μ, g (a • x) = ((a : ℂ) ^ γ) • g x := by
  refine forall₂_congr fun a ha ↦ ?_
  have hc : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • (((a : ℂ) ^ γ) • g) x) μ := by
    refine (hg.smul ((a : ℂ) ^ γ)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply]
    exact smul_comm _ _ _
  rw [dilate_ofIntegrableWeighted, ← ofIntegrableWeighted_smul,
    ofIntegrableWeighted_eq_iff (hg.inv_one_add_norm_sq_pow_smul_comp_smul ha.ne') hc]
  simp only [Filter.EventuallyEq, Pi.smul_apply]

end Weighted

end TemperedDistribution
