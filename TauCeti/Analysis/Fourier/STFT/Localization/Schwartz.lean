/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Localization.Weyl
public import TauCeti.Analysis.Fourier.STFT.Schwartz
public import TauCeti.Analysis.Fourier.STFT.Weyl.Schwartz
public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Convolution.Basic

/-!
# Schwartz symbols and kernels of localization operators

For Schwartz windows and mask, the Weyl symbol of localization has a canonical Schwartz
representative. It is the convolution of the mask with the cross-Wigner distribution,
with the synthesis window first. Its midpoint kernel acts on every L² signal.

See Abreu–Gröchenig–Romero, *Harmonic analysis in phase space and finite Weyl–Heisenberg
ensembles*, (2.18), p. 18, for equal windows. For the mixed-window order compare the
twisted symbol in Luef–Skrettingland, *Convolutions for localization operators*,
Corollary 6.4.1, p. 21.
-/

public section

noncomputable section

open MeasureTheory
open scoped Convolution SchwartzMap

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "Z" => WithLp 2 (E × E)
local notation "H" => Lp ℂ 2 (volume : Measure E)

/-- The Schwartz Weyl symbol of localization with analysis window `g` and synthesis window
`h`, as a continuous linear map of the mask. -/
def localizationSymbolSchwartz (g h : 𝓢(E, ℂ)) : 𝓢(Z, ℂ) →L[ℂ] 𝓢(Z, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ).flip (wignerSchwartz h g)

variable (g h : 𝓢(E, ℂ)) (m : 𝓢(WithLp 2 (E × E), ℂ))

/-- The symbol is the Schwartz convolution of the mask with `W(h, g)`. -/
theorem localizationSymbolSchwartz_apply :
    localizationSymbolSchwartz g h m =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) m (wignerSchwartz h g) := by
  rw [localizationSymbolSchwartz, SchwartzMap.convolution_flip]

/-- In product coordinates the symbol agrees everywhere with the ordinary convolution. -/
theorem localizationSymbolSchwartz_apply_toLp (z : E × E) :
    localizationSymbolSchwartz g h m (WithLp.toLp 2 z) =
      ((⇑m ∘ WithLp.toLp 2) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        wigner (h.toLp 2 volume) (g.toLp 2 volume)) z := by
  rw [localizationSymbolSchwartz_apply, SchwartzMap.convolution_apply]
  have hw : ⇑(wignerSchwartz h g) ∘ WithLp.toLp 2 = wigner (h.toLp 2 volume) (g.toLp 2 volume) :=
    funext fun w ↦ wignerSchwartz_apply h g w.1 w.2
  have hc := convolution_comp_addEquiv (ContinuousLinearMap.mul ℂ ℂ)
    (WithLp.addEquiv 2 (E × E)).symm
    (WithLp.volume_preserving_toLp E E)
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toHomeomorph.measurableEmbedding
    m (wignerSchwartz h g)
  rw [WithLp.coe_symm_addEquiv, hw] at hc
  exact congrFun hc.symm z

/-- The Schwartz symbol represents the L² symbol of any L¹ class representing the mask. -/
theorem localizationSymbol_eq_phaseEuclidean_symm_toLp_localizationSymbolSchwartz
    {a : Lp ℂ 1 (volume : Measure (E × E))} (ha : ⇑a =ᵐ[volume] ⇑m ∘ WithLp.toLp 2) :
    localizationSymbol (g.toLp 2 volume) (h.toLp 2 volume) a =
      phaseEuclidean.symm ((localizationSymbolSchwartz g h m).toLp 2 volume) := by
  apply Lp.ext
  refine (coeFn_localizationSymbol _ _ _).trans ?_
  rw [convolution_congr _ ha .rfl]
  refine Filter.EventuallyEq.trans ?_ (coeFn_phaseEuclidean_symm_toLp _).symm
  exact .of_forall fun z ↦ (localizationSymbolSchwartz_apply_toLp g h m z).symm

/-- Weyl quantization of the Schwartz convolution satisfies the mixed-window
localization formula on all of L². -/
theorem isLocalization_weyl_localizationSymbolSchwartz :
    IsLocalization (g.toLp 2 volume) (h.toLp 2 volume) (⇑m ∘ WithLp.toLp 2)
      (weyl (phaseEuclidean.symm ((localizationSymbolSchwartz g h m).toLp 2 volume))) := by
  have hm := (WithLp.volume_preserving_toLp E E).integrable_comp_of_integrable m.integrable
  rw [← localizationSymbol_eq_phaseEuclidean_symm_toLp_localizationSymbolSchwartz g h m
    hm.coeFn_toL1, weyl_localizationSymbol]
  exact (isLocalization_localizationL1 _ _ _).congr hm.coeFn_toL1

variable {g h m} in
/-- A localization operator with Schwartz data has the Schwartz midpoint kernel
of its symbol. -/
theorem IsLocalization.isKernelOperatorL2_weylKernelSchwartz {T : H →L[ℂ] H}
    (hT : IsLocalization (g.toLp 2 volume) (h.toLp 2 volume) (⇑m ∘ WithLp.toLp 2) T) :
    IsKernelOperatorL2 T (weylKernelSchwartz (localizationSymbolSchwartz g h m)) := by
  rw [hT.unique (isLocalization_weyl_localizationSymbolSchwartz g h m)]
  exact isKernelOperatorL2_weyl_phaseEuclidean_symm_toLp _

end TauCeti.TimeFrequencyAnalysis
