/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Translation invariance of bounded Fourier multipliers

A bounded operator between complex Bochner spaces that acts on Schwartz functions by
`f ↦ 𝓕⁻ (m · (𝓕 f ·))` commutes with spatial translations. The input exponent is finite;
the output exponent may be infinite. Neither fibre needs to be a Hilbert space, and the
operator-valued symbol need not be smooth. For Banach fibres, agreement on the full inverse
Fourier core implies the Schwartz agreement used here by Fourier inversion.

The theorem applies directly to any bounded extension of a Fourier multiplier, without
depending on how that extension is constructed. In particular it provides the translation
invariance used to represent scalar multipliers on `L¹` by measures.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

open MeasureTheory
open scoped ENNReal FourierTransform Real RealInnerProductSpace SchwartzMap

namespace ContinuousLinearMap

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A bounded operator with the operator-valued Fourier multiplier formula on Schwartz
functions commutes with translations on all of `Lᵖ`, for `p < ∞`. The target exponent may
be infinite. No measurability or boundedness assumptions on the symbol are needed beyond
the asserted agreement with the bounded operator. -/
theorem apply_translateLp_of_fourier
    (T : Lp X p (volume : Measure E) →L[ℂ] Lp Y q (volume : Measure E))
    {m : E → X →L[ℂ] Y} (hp : p ≠ ∞)
    (hT : ∀ φ : 𝓢(E, X), ⇑(T (φ.toLp p volume)) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ (𝓕 (φ : E → X) ξ)))
    (h : E) (f : Lp X p (volume : Measure E)) :
    T (volume.translateLp p h f) = volume.translateLp q h (T f) := by
  -- The two continuous operators agree on the dense subspace of Schwartz functions.
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (F := X) (p := p) hp) f
    (isClosed_eq (T.continuous.comp (volume.translateLp p h).continuous)
      ((volume.translateLp q h).continuous.comp T.continuous)) fun φ ↦ ?_
  let ψ := φ.compSubConstCLM ℂ (-h)
  have hψ : ψ.toLp p volume = volume.translateLp p h (φ.toLp p volume) := by
    apply Lp.ext
    filter_upwards [ψ.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume,
      Measure.coeFn_translateLp h (φ.toLp p volume),
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume)] with x hx hy hz
    simpa [ψ, hx, hy, Function.comp_apply] using hz.symm
  have hfreq : (fun ξ ↦ m ξ (𝓕 (ψ : E → X) ξ)) =
      fun ξ ↦ 𝐞 ⟪ξ, h⟫ • m ξ (𝓕 (φ : E → X) ξ) := by
    have hcoe : (ψ : E → X) = (fun x ↦ φ (x - -h)) :=
      funext (SchwartzMap.compSubConstCLM_apply φ (-h))
    funext ξ
    rw [hcoe, TauCeti.fourier_comp_sub_const, inner_neg_left, neg_neg, real_inner_comm,
      Circle.smul_def, map_smul, Circle.smul_def]
  have houtput (x : E) :
      𝓕⁻ (fun ξ ↦ m ξ (𝓕 (ψ : E → X) ξ)) x =
        𝓕⁻ (fun ξ ↦ m ξ (𝓕 (φ : E → X) ξ)) (x + h) := by
    simp only [hfreq, Real.fourierInv_eq_fourier_neg, TauCeti.fourier_fourierChar_smul,
      neg_add, sub_eq_add_neg]
  rw [SchwartzMap.toLpCLM_apply, ← hψ]
  apply Lp.ext
  filter_upwards [hT ψ, Measure.coeFn_translateLp h (T (φ.toLp p volume)),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp (hT φ)]
    with x hx hy hz
  simp only [Function.comp_apply] at hy hz
  rw [hx, hy, hz, houtput]

end ContinuousLinearMap
