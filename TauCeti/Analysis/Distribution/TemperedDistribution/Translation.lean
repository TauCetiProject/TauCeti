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
functions this is `SchwartzMap.fourierMultiplierCLM_compSubConstCLM`, and the transposed form used
here is `SchwartzMap.fourier_smulLeftCLM_fourierInv_compSubConstCLM`.

In particular the inhomogeneous Littlewood–Paley blocks `Δⱼ` and the homogeneous blocks `Pⱼ`
commute with translations (`TemperedDistribution.littlewoodPaleyBlock_compCLM_addRight` and
`TemperedDistribution.homogeneousLittlewoodPaleyBlock_compCLM_addRight`). Since translation also
preserves every `Lᵖ` norm, translations are isometries of the Besov spaces built from these blocks
(`TauCeti.BesovSpace.norm_translateEquiv_apply`).

## Main declarations

* `TemperedDistribution.fourierMultiplierCLM_compCLM_addRight`: Fourier multipliers commute with
  translations.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, §2.2.
-/

public section

open FourierTransform
open scoped SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace TemperedDistribution

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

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

end TemperedDistribution
