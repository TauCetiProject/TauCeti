/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Translation of tempered distributions and its Fourier rules

For `a ∈ E`, the translation `T ↦ T (· + a)` of tempered distributions is the pullback
`TemperedDistribution.compCLM` along the bijection `Equiv.addRight a`, `x ↦ x + a`. It acts on a
test function `f` by `T (· + a) f = T (f (· - a))`
(`TemperedDistribution.compCLM_addRight_apply_apply`).

The Fourier transform turns a translation into multiplication by the character `𝐞 ⟪a, ·⟫`, which
commutes with multiplication by any symbol. Hence every Fourier multiplier commutes with every
translation (`TemperedDistribution.fourierMultiplierCLM_compCLM_addRight`). No hypothesis on the
symbol is needed: a symbol without temperate growth gives the zero multiplier. For Schwartz
functions this is `SchwartzMap.fourierMultiplierCLM_compSubConstCLM`, and the transposed form used
here is `SchwartzMap.fourier_smulLeftCLM_fourierInv_compSubConstCLM`.

In particular the inhomogeneous Littlewood–Paley blocks `Δⱼ` and the homogeneous blocks `Pⱼ`
commute with translations (`TemperedDistribution.littlewoodPaleyBlock_compCLM_addRight` and
`TemperedDistribution.homogeneousLittlewoodPaleyBlock_compCLM_addRight`). Since translation also
preserves every `Lᵖ` norm, translations are isometries of the Besov spaces built from these blocks
(`TauCeti.BesovSpace.norm_translateEquiv_apply`).

In the notation of distribution theory, the translate of `u` by `y` is `τ_y u = u (· - y)`, the
pullback along `x ↦ x - y` (`TemperedDistribution.translate`). It acts on test functions by
`(τ_y u) f = u (f (· + y))` and sends `δ_x` to `δ_{x + y}`. With the convention
`𝓕 f ξ = ∫ e^{-2πi ⟪x, ξ⟫} f x dx`, the translation and modulation rules are

* `𝓕 (τ_y u) = e^{-2πi ⟪y, ξ⟫} 𝓕 u`,
* `𝓕 (e^{2πi ⟪x, y⟫} u) = τ_y 𝓕 u`.

These are the transposes of the corresponding identities for Schwartz functions, of which the
modulation identity is `SchwartzMap.fourier_smulLeftCLM_fourierChar_inner`. The translation
and modulation rules follow B. Braams, `lean-SFIT`, files
`SFIT/Fourier/Basic/Distribution.lean` and `SFIT/Fourier/Distribution.lean`
(<https://github.com/bjbraams/lean-SFIT>).

## Main declarations

* `TemperedDistribution.fourierMultiplierCLM_compCLM_addRight`: Fourier multipliers commute with
  translations.
* `TemperedDistribution.translate`, `TemperedDistribution.translate_apply_apply` and
  `TemperedDistribution.translate_delta`: translation and its action on tests and point masses.
* `TemperedDistribution.translate_neg_eq_compCLM_addRight`: translation by `-a` is pullback by
  addition of `a`.
* `TemperedDistribution.fourierMultiplierCLM_translate`: Fourier multipliers commute with `τ_y`.
* `TemperedDistribution.fourier_translate` and `TemperedDistribution.fourier_smulLeftCLM_exp_inner`:
  the translation and modulation rules.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, §2.2.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Definition 2.3.11 (p. 124)
  and Proposition 2.3.22 (p. 130).
-/

public noncomputable section

open FourierTransform
open scoped SchwartzMap Real RealInnerProductSpace

variable {E F : Type*}

namespace TemperedDistribution

section Multiplier

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Fourier multipliers commute with translations**: for every symbol `g`, the Fourier multiplier
`T_g` satisfies `T_g (T (· + a)) = (T_g T) (· + a)`. A symbol without temperate growth gives the
zero multiplier, so no hypothesis on `g` is needed. -/
theorem fourierMultiplierCLM_compCLM_addRight (g : E → ℂ) (a : E)
    (hφ : (Equiv.addRight a : E → E).HasTemperateGrowth)
    (hψ : ((Equiv.addRight a).symm : E → E).HasTemperateGrowth) (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (compCLM F (Equiv.addRight a) hφ hψ T) =
      compCLM F (Equiv.addRight a) hφ hψ (fourierMultiplierCLM F g T) := by
  ext f
  simp only [fourierMultiplierCLM_apply_apply, compCLM_addRight_apply_apply]
  by_cases hg : g.HasTemperateGrowth
  · rw [SchwartzMap.fourier_smulLeftCLM_fourierInv_compSubConstCLM hg]
  · simp [TauCeti.smulLeftCLM_of_not_hasTemperateGrowth hg]

end Multiplier

/-! ### Translation -/

section Operations

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

variable (F) in
/-- The **translation** `τ_y u = u (· - y)` of tempered distributions, the pullback
`TemperedDistribution.compCLM` along `x ↦ x - y`. It acts on test functions by
`(τ_y u) f = u (f (· + y))` (`TemperedDistribution.translate_apply_apply`), and on a function of
temperate growth it is composition with `x ↦ x - y`. -/
def translate (y : E) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  compCLM F (Equiv.subRight y) (Function.hasTemperateGrowth_sub_const y)
    (Function.hasTemperateGrowth_add_const y)

/-- The translation is the pullback along `x ↦ x - y`. -/
theorem translate_def (y : E) :
    translate F y = compCLM F (Equiv.subRight y) (Function.hasTemperateGrowth_sub_const y)
      (Function.hasTemperateGrowth_add_const y) := (rfl)

/-- Translation by `-a` is pullback along addition of `a`. -/
theorem translate_neg_eq_compCLM_addRight (a : E)
    (hφ : (Equiv.addRight a : E → E).HasTemperateGrowth)
    (hψ : ((Equiv.addRight a).symm : E → E).HasTemperateGrowth) :
    translate F (-a) = compCLM F (Equiv.addRight a) hφ hψ := by
  have h : Equiv.subRight (-a) = Equiv.addRight a := Equiv.ext fun x ↦ sub_neg_eq_add x a
  simp only [translate_def, h]

variable [FiniteDimensional ℝ E]

/-- The translate `τ_y u` acts on a test function `f` by `(τ_y u) f = u (f (· + y))`. -/
@[simp]
theorem translate_apply_apply (y : E) (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    translate F y u f = u (f.compSubConstCLM ℂ (-y)) := by
  rw [← neg_neg y, translate_neg_eq_compCLM_addRight (-y), neg_neg]
  · exact compCLM_addRight_apply_apply (-y) _ _ u f
  · exact Function.hasTemperateGrowth_add_const (-y)
  · exact Function.hasTemperateGrowth_add_const (- -y)

/-- Translation by zero fixes every distribution. -/
@[simp]
theorem translate_zero (u : 𝓢'(E, F)) : translate F 0 u = u := by
  ext f
  rw [translate_apply_apply]
  congr 1
  ext x
  simp

/-- Successive translations add the displacement vectors. -/
@[simp]
theorem translate_translate (y z : E) (u : 𝓢'(E, F)) :
    translate F y (translate F z u) = translate F (y + z) u := by
  ext f
  simp only [translate_apply_apply]
  congr 1
  ext x
  simp [add_comm]

end TVS

variable [FiniteDimensional ℝ E]

/-- The translate of the point mass at `x` by `y` is the point mass at `x + y`. -/
@[simp]
theorem translate_delta (y x : E) : translate ℂ y (delta x) = delta (x + y) := by
  ext f
  simp

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [MeasurableSpace E] [BorelSpace E]
  (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]

/-- Translation of a function of temperate growth is composition with subtraction of `y`. -/
@[simp]
theorem translate_toTemperedDistribution (y : E) {g : E → F} (hg : g.HasTemperateGrowth) :
    translate F y (hg.toTemperedDistribution μ) =
      (hg.comp (Function.hasTemperateGrowth_sub_const y)).toTemperedDistribution μ := by
  rw [translate_def]
  exact compCLM_toTemperedDistribution (φ := Equiv.subRight y) μ _ _ hg

end Operations

/-! ### The Fourier rules -/

section Rules

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- Fourier multipliers commute with translation by any vector. -/
theorem fourierMultiplierCLM_translate (g : E → ℂ) (y : E) (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (translate F y T) = translate F y (fourierMultiplierCLM F g T) := by
  rw [← neg_neg y, translate_neg_eq_compCLM_addRight (-y)]
  · exact fourierMultiplierCLM_compCLM_addRight g (-y) _ _ T
  · exact Function.hasTemperateGrowth_add_const (-y)
  · exact Function.hasTemperateGrowth_add_const (- -y)

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

/-- **The translation rule**: `𝓕 (τ_y u) = e^{-2πi ⟪y, ξ⟫} 𝓕 u`. -/
theorem fourier_translate (y : E) (u : 𝓢'(E, F)) :
    𝓕 (translate F y u) =
      smulLeftCLM F (fun ξ ↦ Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))) (𝓕 u) := by
  have hχ : (fun ξ : E ↦ Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))) =
      fun ξ ↦ (𝐞 ⟪ξ, -y⟫ : ℂ) := by
    ext ξ
    rw [Real.fourierChar_eq_exp_two_pi_I_mul, inner_neg_right, real_inner_comm]
    push_cast
    ring_nf
  ext f
  rw [fourier_apply, translate_apply_apply, smulLeftCLM_apply_apply, fourier_apply, hχ,
    SchwartzMap.fourier_smulLeftCLM_fourierChar_inner]

/-- **The modulation rule**: `𝓕 (e^{2πi ⟪x, y⟫} u) = τ_y 𝓕 u`. -/
theorem fourier_smulLeftCLM_exp_inner (y : E) (u : 𝓢'(E, F)) :
    𝓕 (smulLeftCLM F (fun x ↦ Complex.exp (2 * π * Complex.I * inner ℝ x y)) u) =
      translate F y (𝓕 u) := by
  ext f
  rw [fourier_apply, smulLeftCLM_apply_apply, translate_apply_apply, fourier_apply]
  congr 1
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (by simpa only [Real.fourierChar_eq_exp_two_pi_I_mul]
      using Real.hasTemperateGrowth_fourierChar_inner y),
    SchwartzMap.fourier_compSubConstCLM_apply, ← Real.fourierChar_eq_exp_two_pi_I_mul,
    inner_neg_left, neg_neg, real_inner_comm, Circle.smul_def]

end Rules

end TemperedDistribution
