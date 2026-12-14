/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Fourier.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.WithLpVolume
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Fourier multipliers independent of an extra variable

An operator-valued Fourier multiplier on a finite-dimensional real inner product space
has exactly the same bound on its Euclidean product with another such space, when its
symbol ignores the second frequency variable and the exponent is nonzero. The bounds are
tested on the full inverse Fourier core and the fibres may be arbitrary complex Banach spaces.

This identifies a multiplier independent of an auxiliary frequency with the original
multiplier, including when their norms are infinite. In particular it allows estimates
obtained by regularization in one extra dimension to return to the original dimension.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (dimension reduction for regularized Riesz transforms).
-/

public noncomputable section

open MeasureTheory WithLp
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti

variable {E D X Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {m : E → X →L[ℂ] Y} {C : ℝ≥0}

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Ignoring a Euclidean frequency variable preserves and reflects the Fourier symbol
condition, including fixed-vector strong measurability. -/
@[simp]
theorem isFourierSymbol_prod_fst_iff :
    IsFourierSymbol volume (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) ↔
      IsFourierSymbol volume m := by
  constructor
  · intro hm
    obtain ⟨⟨B, hB⟩, hmeas⟩ := isFourierSymbol_iff.mp hm
    refine isFourierSymbol_iff.mpr ⟨⟨B, ?_⟩, fun x ↦ ?_⟩
    · have hB' := (volume_preserving_toLp E D).quasiMeasurePreserving.ae hB
      filter_upwards [Measure.ae_ae_of_ae_prod hB'] with ξ hξ
      exact hξ.exists.choose_spec
    · exact ((hmeas x).comp_measurePreserving
        (volume_preserving_toLp E D)).of_comp_fst (NeZero.ne _)
  · intro hm
    obtain ⟨⟨B, hB⟩, hmeas⟩ := isFourierSymbol_iff.mp hm
    refine isFourierSymbol_iff.mpr ⟨⟨B, ?_⟩, fun x ↦ ?_⟩
    · exact (volume_preserving_ofLp E D).quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_fst.ae hB)
    · exact (hmeas x).comp_fst.comp_measurePreserving (volume_preserving_ofLp E D)

private theorem fourierInv_prod_fst_apply {a : WithLp 2 (E × D) → X}
    (ha : Integrable a) (hb : Integrable (fun ξ ↦ m ξ.fst (a ξ))) (x : E) (y : D) :
    𝓕⁻ (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst (a ξ)) (toLp 2 (x, y)) =
      𝓕⁻ (fun ξ ↦ m ξ (𝓕⁻ (fun η ↦ a (toLp 2 (ξ, η))) y)) x := by
  let A : E × D → X := fun z ↦ a (toLp 2 z)
  let B : E × D → Y := fun z ↦ m z.1 (A z)
  have hA : Integrable A := by
    simpa only [A, Measure.volume_eq_prod] using ha.comp_toLp_prod
  have hB : Integrable B := by
    simpa only [B, A, toLp_fst, Measure.volume_eq_prod] using hb.comp_toLp_prod
  -- Fubini gives integrable sections almost everywhere; on these sections the symbol
  -- commutes with the integral.
  have h := Real.fourier_comp_addEquiv_symm_apply_snd hB (-x) (-y)
  have heq : (fun ξ ↦ 𝓕 (fun η ↦ B (ξ, η)) (-y)) =ᵐ[volume]
      fun ξ ↦ m ξ (𝓕 (fun η ↦ A (ξ, η)) (-y)) := by
    filter_upwards [hA.prod_right_ae] with ξ hξ
    exact (m ξ).fourier_comp hξ (-y)
  rw [Real.fourier_congr_ae heq] at h
  simpa only [Real.fourierInv_eq_fourier_neg, B, A, Function.comp_def,
    WithLp.addEquiv_apply, WithLp.addEquiv_symm_apply, toLp_ofLp,
    ← toLp_neg, Prod.neg_mk, ofLp_fst] using h

/-- A Fourier multiplier bound is preserved on adjoining an unused Euclidean frequency
variable. No operator-norm measurability of the symbol is required. -/
theorem FourierMultiplierBound.prod_fst (h : FourierMultiplierBound p m C) (hp : p ≠ 0) :
    FourierMultiplierBound p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) C := by
  have hm : IsFourierSymbol volume (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) :=
    isFourierSymbol_prod_fst_iff.mpr h.isFourierSymbol
  apply FourierMultiplierBound.of_eLpNorm_le hp hm
  intro a ha hap
  have hb := hm.integrable_apply ha
  let A : E × D → X := fun z ↦ a (toLp 2 z)
  have hA : Integrable A := by
    simpa only [A, Measure.volume_eq_prod] using ha.comp_toLp_prod
  have hinput (x : E) (y : D) :
      𝓕⁻ a (toLp 2 (x, y)) = 𝓕⁻ (fun ξ ↦ 𝓕⁻ (fun η ↦ A (ξ, η)) y) x := by
    simpa only [Real.fourierInv_eq_fourier_neg, A, Function.comp_def,
      WithLp.addEquiv_apply, WithLp.addEquiv_symm_apply, toLp_ofLp, ← toLp_neg, Prod.neg_mk] using
      Real.fourier_comp_addEquiv_symm_apply_snd hA (-x) (-y)
  have hmeasA := ha.continuous_fourierInv.aestronglyMeasurable (μ := volume)
  have hmeasB := hb.continuous_fourierInv.aestronglyMeasurable (μ := volume)
  have hAp := hap.comp_measurePreserving (volume_preserving_toLp E D)
  have hsec := (hAp.comp_measurePreserving Measure.measurePreserving_swap).ae_memLp_prod_right
  -- Apply the original core estimate on almost every section, then take the outer seminorm.
  rw [← eLpNorm_comp_measurePreserving hmeasB (volume_preserving_toLp E D),
    ← eLpNorm_comp_measurePreserving hmeasA (volume_preserving_toLp E D)]
  rw [Measure.volume_eq_prod]
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm_left
      (hmeasB.comp_measurePreserving (volume_preserving_toLp E D)),
    eLpNorm_prod_eq_eLpNorm_eLpNorm_left
      (hmeasA.comp_measurePreserving (volume_preserving_toLp E D)),
    ← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.mpr hp)]
  apply eLpNorm_mono_eNorm_ae
    (hmeasB.comp_measurePreserving (volume_preserving_toLp E D)).eLpNorm_prod_left
  filter_upwards [hsec] with y hy
  have hai : Integrable (fun ξ ↦ 𝓕⁻ (fun η ↦ A (ξ, η)) y) := by
    simpa only [Real.fourierInv_eq_fourier_neg] using Real.integrable_fourier_snd hA (-y)
  simp only [Function.comp_def, hinput] at hy ⊢
  simpa only [fourierInv_prod_fst_apply ha hb, A, eNorm_eq_self] using
    (h.memLp_and_eLpNorm_le hai hy).2

private theorem prod_fst_tensor_bound
    (h : FourierMultiplierBound p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) C)
    (hm : IsFourierSymbol volume m) (hp : p ≠ 0) (φ : 𝓢(D, ℂ))
    (hφ0 : eLpNorm (𝓕⁻ (φ : D → ℂ)) p volume ≠ 0)
    {a : E → X} (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume := by
  have hdata : Integrable (fun z : WithLp 2 (E × D) ↦ φ z.snd • a z.fst) := by
    apply integrable_comp_toLp_prod_iff.mp
    simpa only [toLp_fst, toLp_snd, Measure.volume_eq_prod, Function.comp_def,
      Prod.fst_swap, Prod.snd_swap] using
      (φ.integrable.smul_prod ha).swap
  have hinput : MemLp (𝓕⁻ (fun z : WithLp 2 (E × D) ↦ φ z.snd • a z.fst)) p volume := by
    rw [funext (Real.fourierInv_prod_smul_right a (φ : D → ℂ))]
    exact (memLp_iff_eLpNorm_of_ne_zero hp).2 (by
      rw [eLpNorm_withLp_prod_smul_right ha.continuous_fourierInv.aestronglyMeasurable
        φ.integrable.continuous_fourierInv.aestronglyMeasurable]
      exact ENNReal.mul_lt_top hap.eLpNorm_lt_top (by
        simpa only [← SchwartzMap.fourierInv_coe] using
          (𝓕⁻ φ : 𝓢(D, ℂ)).eLpNorm_lt_top p volume))
  have hle := (h.memLp_and_eLpNorm_le hdata hinput).2
  simp only [map_smul] at hle
  rw [funext (Real.fourierInv_prod_smul_right (fun ξ ↦ m ξ (a ξ)) (φ : D → ℂ)),
    funext (Real.fourierInv_prod_smul_right a (φ : D → ℂ))] at hle
  rw [eLpNorm_withLp_prod_smul_right
      (hm.integrable_apply ha).continuous_fourierInv.aestronglyMeasurable
      φ.integrable.continuous_fourierInv.aestronglyMeasurable,
    eLpNorm_withLp_prod_smul_right ha.continuous_fourierInv.aestronglyMeasurable
      φ.integrable.continuous_fourierInv.aestronglyMeasurable, ← mul_assoc] at hle
  -- The nonzero finite scalar window factor cancels even if the output seminorm is infinite.
  exact (ENNReal.mul_le_mul_iff_left hφ0 (by simpa only [← SchwartzMap.fourierInv_coe] using
    ((𝓕⁻ φ : 𝓢(D, ℂ)).eLpNorm_lt_top p volume).ne)).mp hle

/-- A bound for a symbol independent of the second frequency variable implies the same
bound in the original dimension. -/
theorem FourierMultiplierBound.of_prod_fst
    (h : FourierMultiplierBound p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) C) (hp : p ≠ 0) :
    FourierMultiplierBound p m C := by
  have hm := isFourierSymbol_prod_fst_iff.mp h.isFourierSymbol
  apply FourierMultiplierBound.of_eLpNorm_le hp hm
  intro a ha hap
  let b : ContDiffBump (0 : D) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓢(D, ℂ) := b.lowPassSchwartz one_ne_zero
  have hφ : (φ : D → ℂ) = fun ξ ↦ (b ξ : ℂ) := by
    ext ξ
    simp [φ, ContDiffBump.lowPassSchwartz_apply]
  have hφ0 : eLpNorm (𝓕⁻ (φ : D → ℂ)) p volume ≠ 0 := by
    intro hz
    have hae := (eLpNorm_eq_zero_iff hp).1 hz
    have hint : ∫ z, 𝓕⁻ (φ : D → ℂ) z = 0 := by
      simpa using integral_congr_ae hae
    rw [hφ, b.integral_fourierInv] at hint
    exact one_ne_zero hint
  exact prod_fst_tensor_bound h hm hp φ hφ0 ha hap

/-- Adjoining unused Euclidean frequencies preserves exactly the finite multiplier bounds. -/
@[simp]
theorem fourierMultiplierBound_prod_fst_iff (hp : p ≠ 0) :
    FourierMultiplierBound p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) C ↔
      FourierMultiplierBound p m C :=
  ⟨fun h ↦ h.of_prod_fst hp, fun h ↦ h.prod_fst hp⟩

/-- Adding an unused Euclidean frequency variable preserves the optimal multiplier norm,
including when no bounded multiplier exists. -/
@[simp]
theorem fourierMultiplierNorm_prod_fst (hp : p ≠ 0) :
    fourierMultiplierNorm p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) =
      fourierMultiplierNorm p m := by
  simp only [fourierMultiplierNorm_def, iInf_subtype, fourierMultiplierBound_prod_fst_iff hp]

end TauCeti
