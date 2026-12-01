/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fourier multipliers commute with translations

For `a ∈ E`, the translation `T ↦ T (· + a)` of tempered distributions is the pullback
`TemperedDistribution.compCLM` along the bijection `Equiv.addRight a`, `x ↦ x + a`. It acts on a
test function `f` by `T (· + a) f = T (f (· - a))`
(`TemperedDistribution.compCLM_addRight_apply_apply`).

The Fourier transform turns a translation into multiplication by the character `𝐞 ⟪a, ·⟫`, which
commutes with multiplication by any symbol. Hence every Fourier multiplier commutes with every
translation (`TemperedDistribution.fourierMultiplierCLM_compCLM_addRight`). No hypothesis on the
symbol is needed: a symbol without temperate growth gives the zero multiplier. For Schwartz
functions this is `SchwartzMap.fourierMultiplierCLM_compSubConstCLM`.

In particular the inhomogeneous Littlewood–Paley blocks `Δⱼ` and the homogeneous blocks `Pⱼ`
commute with translations. Since translation also preserves every `Lᵖ` norm, translations are
isometries of the Besov spaces built from these blocks
(`TauCeti.BesovSpace.norm_translateEquiv_apply`).

## Main declarations

* `TemperedDistribution.fourierMultiplierCLM_compCLM_addRight`: Fourier multipliers commute with
  translations.
* `TemperedDistribution.littlewoodPaleyBlock_compCLM_addRight` and
  `TemperedDistribution.homogeneousLittlewoodPaleyBlock_compCLM_addRight`: so do the
  Littlewood–Paley blocks.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, §2.2.
-/

public section

open FourierTransform
open scoped SchwartzMap RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace TemperedDistribution

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The transpose `f ↦ 𝓕 (g • 𝓕⁻ f)` of the Fourier multiplier with symbol `g` commutes with
translations of scalar Schwartz functions: translation becomes the modulation `𝐞 ⟪a, ·⟫` under
`𝓕⁻`, which `𝓕` turns back into the translation. -/
private theorem fourier_smulLeftCLM_fourierInv_compSubConstCLM {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (a : E) (f : 𝓢(E, ℂ)) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ (f.compSubConstCLM ℂ a))) =
      (𝓕 (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ f))).compSubConstCLM ℂ a := by
  ext x
  have hmod : (fun ξ ↦ g ξ • 𝓕⁻ (fun y ↦ f (y - a)) ξ) =
      fun ξ ↦ 𝐞 ⟪ξ, a⟫ • (g ξ • 𝓕⁻ (f : E → ℂ) ξ) := by
    ext ξ
    rw [TauCeti.fourierInv_comp_sub_const, real_inner_comm, smul_comm]
  rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    SchwartzMap.smulLeftCLM_apply hg, SchwartzMap.smulLeftCLM_apply hg, SchwartzMap.fourierInv_coe,
    SchwartzMap.fourierInv_coe, funext (SchwartzMap.compSubConstCLM_apply f a), hmod,
    TauCeti.fourier_fourierChar_smul]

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
  · rw [fourier_smulLeftCLM_fourierInv_compSubConstCLM hg]
  · simp [SchwartzMap.smulLeftCLM, hg]

/-- **The Littlewood–Paley blocks commute with translations**: `Δⱼ (T (· + a)) = (Δⱼ T) (· + a)`. -/
theorem littlewoodPaleyBlock_compCLM_addRight (φ : ContDiffBump (0 : E)) (j : ℕ) (a : E)
    (hφ : (Equiv.addRight a : E → E).HasTemperateGrowth)
    (hψ : ((Equiv.addRight a).symm : E → E).HasTemperateGrowth) (T : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (compCLM F (Equiv.addRight a) hφ hψ T) =
      compCLM F (Equiv.addRight a) hφ hψ (littlewoodPaleyBlock F φ j T) := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_compCLM_addRight _ a hφ hψ T

/-- **The homogeneous Littlewood–Paley blocks commute with translations**:
`Pⱼ (T (· + a)) = (Pⱼ T) (· + a)`. -/
theorem homogeneousLittlewoodPaleyBlock_compCLM_addRight (φ : ContDiffBump (0 : E)) (j : ℤ)
    (a : E) (hφ : (Equiv.addRight a : E → E).HasTemperateGrowth)
    (hψ : ((Equiv.addRight a).symm : E → E).HasTemperateGrowth) (T : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j (compCLM F (Equiv.addRight a) hφ hψ T) =
      compCLM F (Equiv.addRight a) hφ hψ (homogeneousLittlewoodPaleyBlock F φ j T) := by
  rw [homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_compCLM_addRight _ a hφ hψ T

end TemperedDistribution
