/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.Norm
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Frequency translations and dilations of Banach-valued Fourier multipliers

An estimate for `𝓕⁻ (m g)` in terms of `𝓕⁻ g`, on all integrable frequency data whose inverse
transform belongs to `Lᵖ`, has exactly the same admissible constants after translating or
nontrivially dilating the symbol. The fibres may be arbitrary complex normed spaces.

The estimates are stated directly on the full inverse Fourier core. Consequently they apply
before constructing bounded extensions and do not require spatial integrability of the input.
For uniformly essentially bounded symbols, integrability of `m g` follows from strong
measurability on vectors. The statements themselves need no regularity of the symbol. In particular,
they apply to discontinuous interval symbols. Translating and dilating such symbols is the
operation used to compare norms of interval projections. Frequency reflection also preserves
`FourierMultiplierBound` and `fourierMultiplierNorm` at every exponent, retaining the
`Lᵖ` membership clause even at exponent zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Sections 5.2–5.3.
-/

public section

open MeasureTheory Module
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p C : ℝ≥0∞} {m : V → X →L[ℂ] Y}

/-- A bound on the full inverse Fourier core passes, with the same constant, to every
frequency translate of an operator-valued symbol. -/
theorem eLpNorm_fourierInv_symbol_comp_sub_const_le
    (hm : ∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume)
    (a : V) {g : V → X} (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (𝓕⁻ fun ξ ↦ m (ξ - a) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume := by
  let v : V → X := fun ξ ↦ g (ξ + a)
  have hv : Integrable v := hg.comp_add_right a
  have hn : eLpNorm (𝓕⁻ v) p volume = eLpNorm (𝓕⁻ g) p volume := by
    simpa [v, sub_neg_eq_add] using eLpNorm_fourierInv_comp_sub_const g (-a) p
  have hvp : MemLp (𝓕⁻ v) p volume := by
    refine hgp.congr_norm hv.continuous_fourierInv.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp [v, ← sub_neg_eq_add, fourierInv_comp_sub_const, Circle.norm_smul]
  have h := hm v hv hvp
  have hout := eLpNorm_fourierInv_comp_sub_const (fun ξ ↦ m ξ (v ξ)) a p
  simpa [v, hn, ← hout] using h

/-- Translating a symbol preserves exactly the admissible constants of its full-core
`Lᵖ` estimate. Equivalently, modulation preserves the multiplier norm. -/
theorem eLpNorm_fourierInv_symbol_comp_sub_const_le_iff (m : V → X →L[ℂ] Y) (a : V) :
    (∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m (ξ - a) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) ↔
    (∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) := by
  constructor
  · intro hm g hg hgp
    simpa using eLpNorm_fourierInv_symbol_comp_sub_const_le hm (-a) hg hgp
  · intro hm g hg hgp
    exact eLpNorm_fourierInv_symbol_comp_sub_const_le hm a hg hgp

/-- A bound on the full inverse Fourier core passes, with the same constant, to every
nonzero real dilation of an operator-valued symbol. Negative factors include reflection. -/
theorem eLpNorm_fourierInv_symbol_comp_smul_le
    (hm : ∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume)
    {c : ℝ} (hc : c ≠ 0) {g : V → X} (hg : Integrable g)
    (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (𝓕⁻ fun ξ ↦ m (c • ξ) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume := by
  let v : V → X := fun ξ ↦ g (c⁻¹ • ξ)
  have hv : Integrable v := hg.comp_smul (inv_ne_zero hc)
  have hvp : MemLp (𝓕⁻ v) p volume := by
    have hv_eq : 𝓕⁻ v = |c⁻¹ ^ finrank ℝ V|⁻¹ • fun x ↦ 𝓕⁻ g (c • x) := by
      ext x
      simp only [v, fourierInv_comp_smul, inv_inv, Pi.smul_apply]
    rw [hv_eq]
    have h := (hgp.comp_continuousLinearEquiv
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))).const_smul
        (|c⁻¹ ^ finrank ℝ V|⁻¹ : ℝ)
    simpa using h
  have h := hm v hv hvp
  have hout : (fun ξ ↦ m ξ (v ξ)) =
      fun ξ ↦ (fun η ↦ m (c • η) (g η)) (c⁻¹ • ξ) := by
    funext ξ
    simp [v, smul_smul, hc]
  rw [hout, eLpNorm_fourierInv_comp_smul (fun η ↦ m (c • η) (g η)) (inv_ne_zero hc),
    eLpNorm_fourierInv_comp_smul g (inv_ne_zero hc)] at h
  have hK : 0 < |c⁻¹| ^ ((finrank ℝ V : ℝ) / p.toReal - finrank ℝ V) :=
    Real.rpow_pos_of_pos (abs_pos.2 (inv_ne_zero hc)) _
  rw [mul_left_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.2 hK))
    ENNReal.ofReal_ne_top).1 h

/-- Nonzero real dilations preserve exactly the admissible constants of the full-core
`Lᵖ` estimate, including reflection and the endpoint exponents. -/
theorem eLpNorm_fourierInv_symbol_comp_smul_le_iff (m : V → X →L[ℂ] Y) {c : ℝ} (hc : c ≠ 0) :
    (∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m (c • ξ) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) ↔
    (∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) := by
  constructor
  · intro hm g hg hgp
    simpa [smul_smul, hc] using
      eLpNorm_fourierInv_symbol_comp_smul_le hm (inv_ne_zero hc) hg hgp
  · intro hm g hg hgp
    exact eLpNorm_fourierInv_symbol_comp_smul_le hm hc hg hgp

section Reflection

variable [CompleteSpace X] [CompleteSpace Y] {D : ℝ≥0}

/-- Reflecting the frequency variable preserves every full-core multiplier bound. -/
theorem FourierMultiplierBound.comp_neg (h : FourierMultiplierBound p m D) :
    FourierMultiplierBound p (fun ξ ↦ m (-ξ)) D := by
  have hneg := Measure.measurePreserving_neg (volume : Measure V)
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
  have hs : IsFourierSymbol volume (fun ξ ↦ m (-ξ)) := isFourierSymbol_iff.mpr
    ⟨⟨B, hneg.quasiMeasurePreserving.ae hB⟩, fun x ↦
      ((isFourierSymbol_iff.mp h.isFourierSymbol).2 x).comp_measurePreserving hneg⟩
  refine ⟨hs, fun {a} ha hap ↦ ?_⟩
  have hFi : 𝓕⁻ (fun ξ ↦ a (-ξ)) = fun x ↦ 𝓕⁻ a (-x) :=
    funext (Real.fourierInv_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) a)
  obtain ⟨hout, _⟩ := h.memLp_and_eLpNorm_le ha.comp_neg
    (hFi.symm ▸ hap.comp_measurePreserving hneg)
  have hFo : 𝓕⁻ (fun ξ ↦ m (-ξ) (a ξ)) =
      fun x ↦ 𝓕⁻ (fun ξ ↦ m ξ (a (-ξ))) (-x) := by
    simpa only [Function.comp_def, LinearIsometryEquiv.coe_neg, neg_neg] using
      funext (Real.fourierInv_comp_linearIsometry (LinearIsometryEquiv.neg ℝ)
        (fun ξ ↦ m ξ (a (-ξ))))
  refine ⟨hFo.symm ▸ hout.comp_measurePreserving hneg, ?_⟩
  simpa only [neg_one_smul] using eLpNorm_fourierInv_symbol_comp_smul_le
    (fun _ hv hvp ↦ (h.memLp_and_eLpNorm_le hv hvp).2) (c := -1) (by norm_num) ha hap

/-- Frequency reflection preserves the optimal multiplier norm at every exponent. -/
@[simp]
theorem fourierMultiplierNorm_comp_neg (m : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (fun ξ ↦ m (-ξ)) = fourierMultiplierNorm p m := by
  apply le_antisymm
  · exact le_fourierMultiplierNorm_iff.mpr fun D h ↦ h.comp_neg.norm_le
  · apply le_fourierMultiplierNorm_iff.mpr
    intro D h
    simpa only [neg_neg] using h.comp_neg.norm_le

end Reflection

end TauCeti
