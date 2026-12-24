/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Wigner
public import TauCeti.Analysis.Fourier.LpSpace.PartialFourier
public import TauCeti.MeasureTheory.Measure.Lebesgue.DifferenceMidpoint
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# From Weyl symbols to kernels

An inverse Fourier transform in momentum followed by the change to midpoint and
displacement gives a unitary map on product L². It takes the Wigner distribution
of two signals to their elementary kernel, with the second signal conjugated.
This fixes the order of the two arguments in the weak Weyl formula.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate ENNReal

namespace TauCeti.TimeFrequencyAnalysis

open TauCeti.MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

/-- The unitary change from a square-integrable Weyl symbol to its integral kernel. -/
def weylKernel : K ≃ₗᵢ[ℂ] K :=
  Lp.partialFourierInvSnd.trans (Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_midpointDifferenceEquiv volume)
    (measurePreserving_midpointDifferenceEquiv_symm volume)
    (Filter.Eventually.of_forall midpointDifferenceEquiv.apply_symm_apply))

theorem coeFn_weylKernel (a : K) :
    ⇑(weylKernel a) =ᵐ[volume] ⇑(Lp.partialFourierInvSnd a) ∘ midpointDifferenceEquiv :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_midpointDifferenceEquiv volume)
    (measurePreserving_midpointDifferenceEquiv_symm volume)
    (Filter.Eventually.of_forall midpointDifferenceEquiv.apply_symm_apply) _

/-- Recover the symbol by writing the kernel in midpoint and displacement coordinates
and taking the forward Fourier transform in the displacement. -/
theorem weylKernel_symm_apply (b : K) :
    weylKernel.symm b = Lp.partialFourierInvSnd.symm
      (Lp.compMeasurePreserving midpointDifferenceEquiv.symm
        (measurePreserving_midpointDifferenceEquiv_symm volume) b) := by
  rw [weylKernel, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
  exact congrArg Lp.partialFourierInvSnd.symm
    (Lp.compMeasurePreservingₗᵢEquiv_symm_apply ℂ _ _ _ b)

/-- The kernel of a Wigner symbol is the product of the signal with the conjugate window. -/
@[simp] theorem weylKernel_wignerL2 (f g : H) :
    weylKernel (wignerL2 f g) = Lp.prodMul f (star g) := by
  rw [← LinearIsometryEquiv.eq_symm_apply, weylKernel_symm_apply,
    LinearIsometryEquiv.eq_symm_apply]
  refine Lp.partialFourierInvSnd_eq (u := fun z ↦
    f (z.1 + (2 : ℝ)⁻¹ • z.2) * conj (g (z.1 - (2 : ℝ)⁻¹ • z.2))) ?_
    (Filter.Eventually.of_forall (integrable_wigner_slice f g)) ?_
  · refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    have he : ⇑(Lp.prodMul f (star g)) =ᵐ[volume] fun x ↦ f x.1 * conj (g x.2) := by
      filter_upwards [Lp.coeFn_prodMul f (star g),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star g)] with x hx hg
      simp only [Function.comp_apply] at hg
      simp [hx, hg]
    simpa [Function.comp_def, Measure.volume_eq_prod] using
      (measurePreserving_midpointDifferenceEquiv_symm volume).quasiMeasurePreserving.ae_eq_comp he
  · exact (coeFn_wignerL2 f g).trans
      (Filter.Eventually.of_forall fun z ↦ wigner_eq_fourier f g z.1 z.2)

end TauCeti.TimeFrequencyAnalysis
