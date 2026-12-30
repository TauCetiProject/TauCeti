/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm
import TauCeti.Analysis.Fourier.Multiplier.SymbolLowerBound
import TauCeti.Basic.Real.Sign

/-!
# Squaring the Hilbert transform on Bochner Lp

Every bounded realization of the line Hilbert symbol on Bochner `Lᵖ`, for `1 ≤ p < ∞`,
squares to minus the identity. The fibre may be any complex Banach space. Agreement with
the symbol is required on inverse Fourier transforms of integrable frequency data, rather
than a Fourier transform on all of `Lᵖ`.

A full-core multiplier bound therefore gives an automorphism whose inverse is its negative,
with the same bound for the operator and its inverse. This is the algebraic identity used in
frequency projections and in reconstructing a function from its Hilbert transform. Boundedness
of the Hilbert transform is an explicit hypothesis; no UMD characterization is assumed here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.4.
-/

public section

noncomputable section

open MeasureTheory
open TauCeti.fourierInvLpDomain
open scoped ENNReal NNReal FourierTransform

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A bounded realization of the Hilbert symbol on Bochner `Lᵖ` squares to minus the identity.
Only its action on the full inverse Fourier core is required, with no spatial integrability
assumption on that core. -/
theorem comp_self_eq_neg_id_of_hilbert
    (T : Lp X p (volume : Measure ℝ) →L[ℂ] Lp X p (volume : Measure ℝ))
    (hp : p ≠ ∞)
    (hT : ∀ (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p),
      (T (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • a ξ)) :
    T.comp T = -ContinuousLinearMap.id ℂ (Lp X p (volume : Measure ℝ)) := by
  apply DFunLike.coe_injective
  refine (TauCeti.fourierInvLpDomain.denseRange_toLp (V := ℝ) (X := X) hp).equalizer
    (T.comp T).continuous (-ContinuousLinearMap.id ℂ (Lp X p (volume : Measure ℝ))).continuous ?_
  funext a
  let b : ℝ → X := fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • (a : ℝ → X) ξ
  have hb : Integrable b := (integrable a).smul_of_top_right
    (TauCeti.memLp_rieszSymbol (1 : ℝ) volume)
  have hsymbol : (fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • b ξ) =ᵐ[volume]
      -(a : ℝ → X) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with ξ hξ
    simp only [b, smul_smul, TauCeti.rieszSymbol_real, one_mul]
    rcases hξ.lt_or_gt with hξ | hξ <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, hξ, Complex.I_mul_I]
  apply Lp.ext
  have hTT : (T (T (TauCeti.fourierInvLpDomain.toLp a)) : ℝ → X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • b ξ) := by
    rw [toLp_def]
    exact T.comp_apply_of_fourier T (m := fun ξ ↦
      TauCeti.rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)
      (n := fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)
      hT hT a (integrable a) (memLp a) hb
  have hneg : (-TauCeti.fourierInvLpDomain.toLp a : Lp X p volume) =ᵐ[volume]
      -(𝓕⁻ (a : ℝ → X)) :=
    (Lp.coeFn_neg _).trans ((toLp_ae a).mono fun x hx ↦ congrArg Neg.neg hx)
  exact (hTT.trans (Filter.Eventually.of_forall
    (Real.fourierInv_congr_ae hsymbol))).trans (by
      simpa only [Real.fourierInv_neg, Function.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply] using hneg.symm)

end ContinuousLinearMap

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

omit [Fact (1 ≤ p)] in
/-- On a nonzero fibre every Hilbert multiplier bound is at least one, at any nonzero
exponent. -/
theorem FourierMultiplierBound.one_le_of_hilbert [Nontrivial X]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (hp : p ≠ 0) :
    1 ≤ C := by
  obtain ⟨ξ, hξ, hne⟩ := ((h.ae_norm_le hp
    ((measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable.smul aestronglyMeasurable_const)).and
      (Measure.ae_ne volume 0)).exists
  rw [← NNReal.coe_le_coe, NNReal.coe_one]
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, rieszSymbol_real] at hξ
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_sign_of_ne_zero hne] using hξ

/-- A full-core bound for the Hilbert symbol yields a bounded automorphism of Bochner `Lᵖ`.
Its inverse is its negative, so both directions satisfy the original bound. -/
theorem exists_hilbertTransform_equiv (hp : p ≠ ∞)
    (h : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) :
    ∃ H : Lp X p (volume : Measure ℝ) ≃L[ℂ] Lp X p (volume : Measure ℝ),
      ‖H.toContinuousLinearMap‖ ≤ C ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ C ∧
      H.symm.toContinuousLinearMap = -H.toContinuousLinearMap ∧
      ∀ (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p),
        (H (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) := by
  obtain ⟨T, hnorm, hT, _⟩ := h.exists_continuousLinearMap hp
  have hsquare := T.comp_self_eq_neg_id_of_hilbert hp hT
  have hright : T.comp (-T) = ContinuousLinearMap.id ℂ (Lp X p (volume : Measure ℝ)) := by
    simp [hsquare]
  have hleft : (-T).comp T = ContinuousLinearMap.id ℂ (Lp X p (volume : Measure ℝ)) := by
    simp [hsquare]
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap T (-T) hright hleft, hnorm, ?_, ?_, hT⟩
  · simpa using hnorm
  · rfl

end TauCeti
