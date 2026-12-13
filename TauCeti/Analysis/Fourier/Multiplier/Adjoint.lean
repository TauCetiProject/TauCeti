/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Fourier.Multiplier.Duality
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Fourier multipliers on the embedded dual Bochner space

For conjugate finite exponents, the Banach adjoint of an operator-norm Bochner measurable
Fourier multiplier preserves the embedded dual Bochner space. Under the bilinear integral
pairing, its restriction is the multiplier with reflected adjoint symbol
`ξ ↦ ContinuousLinearMap.precomp ℂ (m (-ξ))`. This identifies the operators themselves,
beyond the conjugate-exponent estimate on frequency data. No reflexivity or
Radon–Nikodým property is required.

The operator identity is proved for any pair of bounded realizations on Schwartz functions.
A full-core multiplier bound then constructs the dual realization, with the same bound,
and identifies it with the restricted Banach adjoint. This uses
`exists_fourierMultiplier_extension`, `eLpNorm_fourierInv_precomp_le` and the integral identity
`integral_fourierInv_precomp_fourier_apply_eq`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

private theorem pairing_fourierMultiplier_schwartz (m : V → X →L[ℂ] Y)
    (hm : AEStronglyMeasurable m) {B : ℝ} (hb : ∀ᵐ ξ, ‖m ξ‖ ≤ B)
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))
    (S : Lp (StrongDual ℂ Y) q (volume : Measure V) →L[ℂ]
      Lp (StrongDual ℂ X) q (volume : Measure V))
    (hT : ∀ f : 𝓢(V, X), (T (f.toLp p volume) : V → Y) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ (𝓕 (f : V → X) ξ)))
    (hS : ∀ g : 𝓢(V, StrongDual ℂ Y),
      (S (g.toLp q volume) : V → StrongDual ℂ X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ precomp ℂ (m (-ξ)) (𝓕 (g : V → StrongDual ℂ Y) ξ)))
    (f : 𝓢(V, X)) (g : 𝓢(V, StrongDual ℂ Y)) :
    bochnerDualMap ℂ X volume p q (S (g.toLp q volume)) (f.toLp p volume) =
      bochnerDualMap ℂ Y volume p q (g.toLp q volume) (T (f.toLp p volume)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  simp only [bochnerDualMap_apply]
  calc
    _ = ∫ x, (𝓕⁻ (fun ξ ↦ precomp ℂ (m (-ξ))
        (𝓕 (g : V → StrongDual ℂ Y) ξ)) x) (f x) := by
      apply integral_congr_ae
      filter_upwards [hS g, f.coeFn_toLp hp0] with x hx hfx
      rw [hx, hfx]
    _ = ∫ x, g x (𝓕⁻ (fun ξ ↦ m ξ (𝓕 (f : V → X) ξ)) x) := ?_
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [g.coeFn_toLp hq0, hT f] with x hgx hx
      rw [hgx, hx]
  apply integral_fourierInv_precomp_fourier_apply_eq m f.integrable g.integrable
  · simpa only [SchwartzMap.fourier_coe] using (𝓕 f).integrable.clm_apply_of_forall
      (fun x ↦ (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable hm) hb
  · simpa only [precomp_apply, compL_apply, SchwartzMap.fourier_coe, Function.comp_def] using
      (compL ℂ X Y ℂ).integrable_of_bilin_of_bdd_right B (𝓕 g).integrable
        (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
        ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb)

/-- Bounded realizations of a symbol and its reflected adjoint on Schwartz functions intertwine
with the canonical embeddings of the dual Bochner spaces. Thus the second realization is the
restriction of the Banach adjoint of the first, without a representation theorem for the full
Bochner dual. -/
theorem bochnerDualMap_comp_fourierMultiplier_eq (m : V → X →L[ℂ] Y)
    (hm : AEStronglyMeasurable m) {B : ℝ} (hb : ∀ᵐ ξ, ‖m ξ‖ ≤ B)
    (hp : p ≠ ∞) (hq : q ≠ ∞)
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))
    (S : Lp (StrongDual ℂ Y) q (volume : Measure V) →L[ℂ]
      Lp (StrongDual ℂ X) q (volume : Measure V))
    (hT : ∀ f : 𝓢(V, X), (T (f.toLp p volume) : V → Y) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ (𝓕 (f : V → X) ξ)))
    (hS : ∀ g : 𝓢(V, StrongDual ℂ Y),
      (S (g.toLp q volume) : V → StrongDual ℂ X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ precomp ℂ (m (-ξ)) (𝓕 (g : V → StrongDual ℂ Y) ξ))) :
    (bochnerDualMap ℂ X volume p q).comp S =
      (precomp ℂ T).comp (bochnerDualMap ℂ Y volume p q) := by
  apply DFunLike.coe_injective
  apply (SchwartzMap.denseRange_toLpCLM (F := StrongDual ℂ Y) hq).equalizer
    ((bochnerDualMap ℂ X volume p q).comp S).continuous
    ((precomp ℂ T).comp (bochnerDualMap ℂ Y volume p q)).continuous
  funext g
  apply DFunLike.coe_injective
  apply (SchwartzMap.denseRange_toLpCLM (F := X) hp).equalizer
    (((bochnerDualMap ℂ X volume p q).comp S) (g.toLp q volume)).continuous
    (((precomp ℂ T).comp (bochnerDualMap ℂ Y volume p q)) (g.toLp q volume)).continuous
  funext f
  exact pairing_fourierMultiplier_schwartz m hm hb T S hT hS f g

/-- A full-core multiplier bound gives bounded realizations on both conjugate Bochner spaces.
The realization of the reflected adjoint symbol is the restriction of the Banach adjoint to
the embedded dual Bochner space, and retains the original bound. Both actions are specified
on every integrable frequency datum whose inverse transform belongs to the respective space. -/
theorem FourierMultiplierBound.exists_adjoint_extension {m : V → X →L[ℂ] Y} {C : ℝ≥0}
    (h : FourierMultiplierBound p m C) (hm : AEStronglyMeasurable m)
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    ∃ T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V),
      ‖T‖ ≤ C ∧
      (∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
        (T (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ))) ∧
      ∃ S : Lp (StrongDual ℂ Y) q (volume : Measure V) →L[ℂ]
          Lp (StrongDual ℂ X) q (volume : Measure V),
        ‖S‖ ≤ C ∧
        (∀ (a : V → StrongDual ℂ Y) (_ha : Integrable a) (haq : MemLp (𝓕⁻ a) q volume),
          (S (haq.toLp (𝓕⁻ a)) : V → StrongDual ℂ X) =ᵐ[volume]
            𝓕⁻ (fun ξ ↦ precomp ℂ (m (-ξ)) (a ξ))) ∧
        (bochnerDualMap ℂ X volume p q).comp S =
          (precomp ℂ T).comp (bochnerDualMap ℂ Y volume p q) := by
  obtain ⟨B, hb⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
  have hbound := fun a ha hap ↦ (h.memLp_and_eLpNorm_le (a := a) ha hap).2
  obtain ⟨T, hTnorm, hT, _⟩ := exists_fourierMultiplier_extension hp
    (fun _ ha _ ↦ h.isFourierSymbol.integrable_apply ha) hbound
  have hint (a : V → StrongDual ℂ Y) (ha : Integrable a) :
      Integrable (fun ξ ↦ precomp ℂ (m (-ξ)) (a ξ)) := by
    simpa only [precomp_apply, compL_apply, Function.comp_def] using
      (compL ℂ X Y ℂ).integrable_of_bilin_of_bdd_right B ha
        (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
        ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb)
  obtain ⟨S, hSnorm, hS, _⟩ := exists_fourierMultiplier_extension (p := q) hq
    (fun a ha _ ↦ hint a ha)
    (fun _ ha haq ↦ eLpNorm_fourierInv_precomp_le hp hq hm hb hbound ha haq)
  refine ⟨T, hTnorm, hT, S, hSnorm, hS,
    bochnerDualMap_comp_fourierMultiplier_eq m hm hb hp hq T S ?_ ?_⟩
  · intro f
    have hF : 𝓕⁻ (𝓕 (f : V → X)) = (f : V → X) := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hf := hT (𝓕 (f : V → X)) (by simpa only [SchwartzMap.fourier_coe] using
      (𝓕 f).integrable) (hF.symm ▸ f.memLp p hp0 volume)
    simpa only [hF, ← SchwartzMap.toLp_of_ne_zero f hp0] using hf
  · intro g
    have hF : 𝓕⁻ (𝓕 (g : V → StrongDual ℂ Y)) = (g : V → StrongDual ℂ Y) := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have hg := hS (𝓕 (g : V → StrongDual ℂ Y)) (by simpa only [SchwartzMap.fourier_coe] using
      (𝓕 g).integrable) (hF.symm ▸ g.memLp q hq0 volume)
    simpa only [hF, ← SchwartzMap.toLp_of_ne_zero g hq0] using hg

end TauCeti
