/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Duality.Series
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Bilinear forms from two square functions of Schwartz convolutions

Let `k i` and `l i` be Schwartz functions on a finite-dimensional real inner product space `V` and
let `b i` be functions on `V`. If the square functions `(∑ i, |b i| ^ 2 |k i ⋆ f| ^ 2) ^ (1 / 2)`
and `(∑ i, |l i ⋆ g| ^ 2) ^ (1 / 2)` are bounded on `L²`, then
`(f, g) ↦ ∑ i, ∫ b i (k i ⋆ f) (l i ⋆ g)` is a bilinear form on the Schwartz functions, bounded by
the `L²` norms of `f` and `g`
(`TauCeti.exists_linearMap_hasSum_integral_mul_convolution_and_norm_le`). For instance, a dyadic
paraproduct is such a form.
-/

public section

open ContinuousLinearMap MeasureTheory SchwartzMap
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **A bilinear form from two square functions.** Let `k i` and `l i` be Schwartz functions and
`b i` almost everywhere strongly measurable functions on `V`. If
`∑ i, ∫ |b i| ^ 2 |k i ⋆ f| ^ 2 ≤ B ‖f‖₂²` and `∑ i, ‖l i ⋆ g‖₂² ≤ D ‖g‖₂²` for all Schwartz
functions `f` and `g`, there is a bilinear form `P` such that `∑ i, ∫ b i (k i ⋆ f) (l i ⋆ g)`
converges to `P f g` and `|P f g| ≤ √(B D) ‖f‖₂ ‖g‖₂`. -/
theorem exists_linearMap_hasSum_integral_mul_convolution_and_norm_le {ι : Type*}
    {b : ι → V → ℂ} {k l : ι → 𝓢(V, ℂ)} {B D : ℝ≥0} (hb : ∀ i, AEStronglyMeasurable (b i))
    (hk : ∀ f : 𝓢(V, ℂ), ∑' i, ∫⁻ x, ‖b i x‖ₑ ^ 2 * ‖convolution (lsmul ℂ ℂ) (k i) f x‖ₑ ^ 2 ≤
      B * eLpNorm f 2 volume ^ 2)
    (hl : ∀ g : 𝓢(V, ℂ), ∑' i, eLpNorm (convolution (lsmul ℂ ℂ) (l i) g) 2 volume ^ 2 ≤
      D * eLpNorm g 2 volume ^ 2) :
    ∃ P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ,
      (∀ f g, HasSum (fun i ↦ ∫ x, b i x * convolution (lsmul ℂ ℂ) (k i) f x *
        convolution (lsmul ℂ ℂ) (l i) g x) (P f g)) ∧
      ∀ f g, ‖P f g‖ ≤
        NNReal.sqrt (B * D) * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  -- The two factors, as linear maps into the functions on `V`.
  obtain ⟨u, hu⟩ : ∃ u : ι → 𝓢(V, ℂ) →ₗ[ℂ] (V → ℂ),
      ∀ i f, u i f = fun x ↦ b i x * convolution (lsmul ℂ ℂ) (k i) f x :=
    ⟨fun i ↦
      { toFun f x := b i x * convolution (lsmul ℂ ℂ) (k i) f x
        map_add' f f' := by ext x; simp [mul_add]
        map_smul' c f := by ext x; simp [mul_left_comm] }, fun _ _ ↦ rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → 𝓢(V, ℂ) →ₗ[ℂ] (V → ℂ),
      ∀ i g, v i g = ⇑(convolution (lsmul ℂ ℂ) (l i) g) :=
    ⟨fun i ↦
      { toFun g := ⇑(convolution (lsmul ℂ ℂ) (l i) g)
        map_add' g g' := by ext x; simp
        map_smul' c g := by ext x; simp }, fun _ _ ↦ rfl⟩
  have hu₂ (f : 𝓢(V, ℂ)) : ∑' i, eLpNorm (u i f) 2 volume ^ 2 ≤ B * eLpNorm f 2 volume ^ 2 := by
    refine (tsum_congr fun i ↦ ?_).trans_le (hk f)
    have hm : AEStronglyMeasurable (u i f) volume := by
      rw [hu]
      exact (hb i).mul (convolution (lsmul ℂ ℂ) (k i) f).continuous.aestronglyMeasurable
    rw [eLpNorm_two_sq_eq_lintegral hm]
    simp only [hu, eNorm_mul, mul_pow]
  have hCS (f g : 𝓢(V, ℂ)) : ∑' i, eLpNorm (u i f) 2 volume * eLpNorm (v i g) 2 volume ≤
      NNReal.sqrt (B * D) * eLpNorm f 2 volume * eLpNorm g 2 volume := by
    have h := ENNReal.inner_le_Lp_mul_Lq_tsum (fun i ↦ eLpNorm (u i f) 2 volume)
      (fun i ↦ eLpNorm (v i g) 2 volume) Real.HolderConjugate.two_two
    simp only [ENNReal.rpow_two, hv] at h
    simp only [hv]
    refine h.trans <| (mul_le_mul' (ENNReal.rpow_le_rpow (hu₂ f) (by positivity))
      (ENNReal.rpow_le_rpow (hl g) (by positivity))).trans_eq ?_
    have hsq : B * eLpNorm f 2 volume ^ 2 * (D * eLpNorm g 2 volume ^ 2) =
        (NNReal.sqrt (B * D) * eLpNorm f 2 volume * eLpNorm g 2 volume) ^ 2 := by
      rw [mul_pow, mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_mul]
      ring
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hsq, one_div, ← ENNReal.rpow_two,
      ENNReal.rpow_rpow_inv two_ne_zero]
  have hfin (f g : 𝓢(V, ℂ)) :
      NNReal.sqrt (B * D) * eLpNorm f 2 volume * eLpNorm g 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (f.eLpNorm_lt_top 2).ne)
      (g.eLpNorm_lt_top 2).ne
  obtain ⟨P, hP, hPle⟩ := exists_linearMap_hasSum_integral_mul_and_enorm_le (p := 2) (q := 2)
    (μ := volume) (u := u) (v := v)
    (fun f g ↦ ne_top_of_le_ne_top (hfin f g) (hCS f g))
  refine ⟨P, fun f g ↦ by simpa only [hu, hv] using hP f g, fun f g ↦ ?_⟩
  simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (hfin f g) ((hPle f g).trans (hCS f g))

end TauCeti
