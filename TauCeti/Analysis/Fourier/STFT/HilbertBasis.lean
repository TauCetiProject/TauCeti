/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Fourier.STFT.Moyal
import TauCeti.Analysis.Fourier.STFT.Weyl.Kernel
-- The proof of stft_apply unfolds wignerL2 to cancel the phase-space dilation.
import all TauCeti.Analysis.Fourier.STFT.Wigner
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.L2.Star
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Unimodular
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Hilbert bases of phase space from the short-time Fourier transform

For Hilbert bases `b` and `c` of `L²(E)`, the transforms `V_{b i} (c j)` form a Hilbert basis
of `L²(E × E)`. The inverse Weyl kernel map takes the product basis of signals and conjugated
reflected windows to Wigner distributions. Undoing the dilation and the ambiguity phase gives
the short-time Fourier transforms, so completeness follows from that of the product basis.

## Main definitions

* `HilbertBasis.stft b c`: the Hilbert basis `V_{b i} (c j)` of
  `L²(E × E)`.

## Main results

* `TauCeti.TimeFrequencyAnalysis.eq_zero_of_forall_inner_analysis_eq_zero`: completeness of the
  short-time Fourier transforms.
* `HilbertBasis.stft_apply`,
  `HilbertBasis.coeFn_stft`: the vectors of the basis.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory Complex TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

open TauCeti.TimeFrequencyAnalysis

namespace HilbertBasis

variable {ι κ : Type*}

private def removePhase : K ≃ₗᵢ[ℂ] K :=
  Lp.mulUnimodularₗᵢ ℂ 2 (fun z : E × E ↦ (Real.fourierChar (-(⟪z.1, z.2⟫_ℝ / 2)) : ℂ))
    (((continuous_subtypeVal.comp Real.continuous_fourierChar).comp
      ((continuous_fst.inner continuous_snd).div_const 2).neg).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ Circle.norm_coe _)

private theorem removePhase_ambiguityL2 (f g : H) :
    removePhase (ambiguityL2 f g) = analysis g f := by
  apply Lp.ext
  unfold removePhase
  refine (Lp.coeFn_mulUnimodularₗᵢ _ _ _).trans ?_
  filter_upwards [coeFn_ambiguityL2 f g, coeFn_analysis g f] with z hz ha
  rw [smul_eq_mul, hz, ha, ambiguity_eq_stft, ← mul_assoc, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]

/-- For Hilbert bases `b` and `c` of `L²(E)`, the Hilbert basis of `L²(E × E)` whose vector at
`(i, j)` is the short-time Fourier transform of `c j` with window `b i`. -/
def stft (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    HilbertBasis (ι × κ) ℂ K :=
  ((c.prod (b.mapₗᵢ (negLpₗᵢ ℂ).symm).star).mapₗᵢ
    (((Measure.dilateLp volume ℂ 2 (2 : ℝ)⁻¹ (by norm_num)).trans weylKernel).symm.trans
      removePhase)).reindex (Equiv.prodComm _ _)

/-- The vector of `stft b c` at `(i, j)` is the transform of `c j` with window
`b i`. -/
@[simp]
theorem stft_apply (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (i : ι × κ) :
    stft b c i = analysis (b i.1) (c i.2) := by
  rw [stft, HilbertBasis.reindex_apply, mapₗᵢ_apply, prod_apply, star_apply, mapₗᵢ_apply,
    LinearIsometryEquiv.trans_apply, ← weylKernel_wignerL2, wignerL2,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  exact removePhase_ambiguityL2 _ _

/-- The vector of `stft b c` at `(i, j)` is represented by the continuous function
`TimeFrequencyAnalysis.stft (b i) (c j)`. -/
theorem coeFn_stft (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (i : ι × κ) :
    ⇑(stft b c i) =ᵐ[volume] TimeFrequencyAnalysis.stft (b i.1) (c i.2) := by
  rw [stft_apply]
  exact coeFn_analysis _ _

end HilbertBasis

namespace TauCeti.TimeFrequencyAnalysis

/-- **Completeness of the short-time Fourier transforms.** Only `F = 0` in `L²(E × E)` is
orthogonal to the transforms `V_g f` of all windows `g` and all signals `f`. -/
theorem eq_zero_of_forall_inner_analysis_eq_zero {F : K}
    (hF : ∀ g f : H, ⟪analysis g f, F⟫_ℂ = 0) : F = 0 := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  apply (b.stft b).eq_zero_of_forall_inner_eq_zero
  intro i
  rw [HilbertBasis.stft_apply, ← inner_conj_symm, hF, map_zero]

end TauCeti.TimeFrequencyAnalysis
