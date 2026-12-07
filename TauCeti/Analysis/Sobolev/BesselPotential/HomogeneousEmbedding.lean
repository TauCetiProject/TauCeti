/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierWeight
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.Homogeneous

/-!
# The Sobolev embedding with the homogeneous seminorm

Let `E` be a real inner product space of finite dimension `n`, let `F` be a complex Hilbert space,
let `0 < s ≤ 1` and let `1 / q = 1 / 2 - s / n`. There is a constant `C` such that every
`f ∈ L²(E, F)` satisfies

`‖f‖_q ≤ C (‖f‖₂ + |f|_{\dot H^s})`

(`MeasureTheory.Lp.exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm`), where
`|f|_{\dot H^s} = ‖ ‖2πξ‖ˢ 𝓕 f ‖_{L²}` is `MeasureTheory.Lp.eHomogeneousSobolevNorm`. For `n = 3`
and `s = 1 / 2` this is `H^{1/2} ⊆ L³`.

## The argument

When `|f|_{\dot H^s}` is finite, `f` lies in the Bessel-potential space `H^s`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev`), and its `H^s` norm satisfies
`‖f‖²_{H^s} ≤ ‖f‖₂² + |f|²_{\dot H^s}` (`MeasureTheory.Lp.enorm_toBesselPotentialSpace_sq_le`): on
the Fourier side `(1 + ‖ξ‖²)ˢ ≤ 1 + ‖ξ‖^{2s} ≤ 1 + (2π‖ξ‖)^{2s}` for `s ≤ 1`. The Sobolev embedding
of Bessel-potential spaces (`TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le`)
bounds `‖f‖_q` by `C ‖f‖_{H^s}`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution BesselPotentialSpace
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace FourierTransform Real

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace MeasureTheory.Lp

/-- For `0 ≤ s ≤ 1` the Bessel weight is at most the homogeneous one plus one:
`(1 + x²)ˢ ≤ 1 + (2πx)^{2s}` for `x ≥ 0`. -/
private theorem ofReal_one_add_sq_rpow_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (1 + x ^ 2) ^ s ≤ 1 + ENNReal.ofReal (2 * π * x) ^ (2 * s) := by
  have hξ : x ≤ 2 * π * x :=
    le_mul_of_one_le_left hx (by linarith [Real.two_le_pi])
  have h : ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (2 * π * x) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx hξ 2)
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.rpow_mul]
  calc (1 + ENNReal.ofReal (x ^ 2)) ^ s ≤ 1 ^ s + ENNReal.ofReal (x ^ 2) ^ s :=
        ENNReal.rpow_add_le_add_rpow _ _ hs hs1
    _ ≤ _ := by
        rw [ENNReal.one_rpow]
        exact add_le_add le_rfl (ENNReal.rpow_le_rpow h hs)

/-- **The `H^s` norm by the `L²` norm and the homogeneous seminorm.** For `0 ≤ s ≤ 1` and
`f ∈ L²(E, F)` in `H^s`, `‖f‖²_{H^s} ≤ ‖f‖₂² + |f|²_{\dot H^s}`. -/
theorem enorm_toBesselPotentialSpace_sq_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {f : Lp F 2 (volume : Measure E)} (hf : MemSobolev s 2 (f : 𝓢'(E, F))) :
    ‖hf.toBesselPotentialSpace‖ₑ ^ 2 ≤ ‖f‖ₑ ^ 2 + eHomogeneousSobolevNorm f s ^ 2 := by
  set u := hf.toBesselPotentialSpace
  have hu : inclusionLp hs u = f := by
    refine toTemperedDistribution_injective ?_
    dsimp only
    rw [toTemperedDistribution_inclusionLp]
    exact MemSobolev.toBesselPotentialSpace_toDistr hf
  have hF : ⇑(𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] u.fourierFun :=
    hu ▸ coeFn_fourier_inclusionLp hs u
  have h0 : ‖f‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    simpa using eHomogeneousSobolevNorm_sq le_rfl f
  have hL : ‖u‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourierFun ξ‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_sq_eq_integral_one_add_norm_sq_rpow_mul_norm_fourierFun_sq,
      ofReal_integral_eq_lintegral_ofReal (integrable_one_add_norm_sq_rpow_mul_norm_fourierFun_sq u)
        (ae_of_all _ fun ξ ↦ by positivity)]
  have hmeas : AEMeasurable (fun ξ ↦ ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  rw [hL, h0, eHomogeneousSobolevNorm_sq hs, ← lintegral_add_left' hmeas]
  refine lintegral_mono_ae ?_
  filter_upwards [hF] with ξ hξ
  rw [← hξ, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 ≤
        (1 + ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * s)) *
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
        gcongr
        exact ofReal_one_add_sq_rpow_le hs hs1 (norm_nonneg ξ)
    _ = _ := by rw [add_mul, one_mul]

/-- **The Sobolev embedding with the homogeneous seminorm.** Let `E` have dimension `n`, let
`0 < s ≤ 1` and let `1 / q = 1 / 2 - s / n`. There is `C` such that every `f ∈ L²(E, F)` satisfies
`‖f‖_q ≤ C (‖f‖₂ + |f|_{\dot H^s})`. For `n = 3` and `s = 1 / 2` this is `H^{1/2} ⊆ L³`. -/
theorem exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : (q : ℝ)⁻¹ = 2⁻¹ - s / Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm f q volume ≤ C * (‖f‖ₑ + eHomogeneousSobolevNorm f s) := by
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C, hC⟩ := exists_besselPotential_neg_eq_and_norm_le (E := E) (F := F) hs (p := 2)
    (q := q) (by norm_num) (by simpa using hq)
  -- The exponent `((2 : ℝ≥0) : ℝ≥0∞)` of the Sobolev embedding is `2`.
  have key : ∀ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), p = 2 →
      (∀ f : Lp F p (volume : Measure E), ∃ g : Lp F q (volume : Measure E),
        besselPotential E F (-s) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖) →
      ∀ f : Lp F 2 (volume : Measure E), ∃ g : Lp F q (volume : Measure E),
        besselPotential E F (-s) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
    rintro p _ rfl h
    exact h
  replace hC := key _ this (by norm_num) hC
  refine ⟨C.toNNReal + 1, fun f ↦ ?_⟩
  rcases eq_or_ne (eHomogeneousSobolevNorm f s) ∞ with h | h
  · rw [h, add_top, ENNReal.mul_top (by simp)]
    exact le_top
  have hf := (eHomogeneousSobolevNorm_ne_top_iff_memSobolev hs.le f).1 h
  set u := hf.toBesselPotentialSpace
  obtain ⟨g, hg, hgn⟩ := hC u.toLp
  have hgf : (g : 𝓢'(E, F)) = f := by
    rw [← hg, ← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply, add_neg_cancel,
      besselPotential_zero, ContinuousLinearMap.id_apply]
    exact MemSobolev.toBesselPotentialSpace_toDistr hf
  have hae : (g : E → F) =ᵐ[volume] f :=
    ae_eq_of_toTemperedDistribution_apply_eq g ((Lp.memLp f).locallyIntegrable one_le_two)
      fun φ ↦ by rw [hgf, Lp.toTemperedDistribution_apply]
  have hu : ‖u‖ₑ ≤ ‖f‖ₑ + eHomogeneousSobolevNorm f s := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
    refine (enorm_toBesselPotentialSpace_sq_le hs.le hs1 hf).trans ?_
    rw [add_sq]
    exact add_le_add le_self_add le_rfl
  calc eLpNorm f q volume = ENNReal.ofReal ‖g‖ := by
        rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hae]
    _ ≤ ENNReal.ofReal (C.toNNReal * ‖u‖) := by
        refine ENNReal.ofReal_le_ofReal (hgn.trans ?_)
        rw [norm_toLp_eq]
        exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)
    _ = C.toNNReal * ‖u‖ₑ := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ofReal_norm]
    _ ≤ (C.toNNReal + 1 : ℝ≥0) * (‖f‖ₑ + eHomogeneousSobolevNorm f s) := by
        gcongr
        · exact_mod_cast le_self_add

end MeasureTheory.Lp
