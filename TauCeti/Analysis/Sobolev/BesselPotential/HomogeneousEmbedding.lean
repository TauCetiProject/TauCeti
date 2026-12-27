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
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic

/-!
# The Sobolev embedding with the homogeneous seminorm

Let `E` be a real inner product space of finite dimension `n`, let `F` be a complex Hilbert space,
let `s > 0` and let `1 / q = 1 / 2 - s / n`. There is a constant `C` such that every
`f ∈ L²(E, F)` satisfies

`‖f‖_q ≤ C (‖f‖₂ + |f|_{\dot H^s})`

(`MeasureTheory.Lp.exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm`), where
`|f|_{\dot H^s} = ‖ ‖2πξ‖ˢ 𝓕 f ‖_{L²}` is `MeasureTheory.Lp.eHomogeneousSobolevNorm`. For `n = 3`
and `s = 1 / 2` this is `H^{1/2} ⊆ L³`.

At order one this gives the embedding `H¹ ⊆ L^q` for every exponent `q ≥ 2` with
`(n - 2) q ≤ 2n`, that is `2 ≤ q ≤ 2n / (n - 2)` when `n ≥ 3` and every finite `q ≥ 2` when
`n ≤ 2`: `‖f‖_q ≤ C (‖f‖₂ + |f|_{\dot H^1})`
(`MeasureTheory.Lp.exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm_one`), so every `f ∈ L²`
with finite `|f|_{\dot H^1}` lies in `L^q`
(`MeasureTheory.Lp.memLp_of_eHomogeneousSobolevNorm_one_ne_top`). This is the bound that makes
power nonlinearities `|f|^{q - 2} f` and potential energies `∫ |f|^q` meaningful on `H¹`.

## The argument

When `|f|_{\dot H^s}` is finite, `f` lies in the Bessel-potential space `H^s`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev`), and its `H^s` norm satisfies
`‖f‖²_{H^s} ≤ 2ˢ (‖f‖₂² + |f|²_{\dot H^s})` (`MeasureTheory.Lp.enorm_toBesselPotentialSpace_sq_le`):
on the Fourier side `(1 + ‖ξ‖²)ˢ ≤ 2ˢ (1 + ‖ξ‖^{2s}) ≤ 2ˢ (1 + (2π‖ξ‖)^{2s})`. The Sobolev embedding
of Bessel-potential spaces (`TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le`)
bounds `‖f‖_q` by `C ‖f‖_{H^s}`.

For order one and `q > 2`, the embedding at the order `s = n (1 / 2 - 1 / q) ∈ (0, 1]` applies,
and the interpolation inequality
`|f|_{\dot H^s} ≤ ‖f‖₂^{1-s} |f|_{\dot H^1}^s ≤ ‖f‖₂ + |f|_{\dot H^1}`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm_le_enorm_add`) bounds the right-hand side. In dimension
`0` the function is constant and `volume` is a finite nonzero measure, so every `L^q` norm is a
fixed multiple of the `L²` norm.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution BesselPotentialSpace
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace FourierTransform Real

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace MeasureTheory.Lp

/-- The Bessel weight is at most a multiple of the homogeneous one plus one:
`(1 + x²)ˢ ≤ 2ˢ (1 + (2πx)^{2s})` for `s ≥ 0` and `x ≥ 0`. -/
private theorem ofReal_one_add_sq_rpow_le {s : ℝ} (hs : 0 ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (1 + x ^ 2) ^ s ≤ 2 ^ s * (1 + ENNReal.ofReal (2 * π * x) ^ (2 * s)) := by
  have hξ : x ≤ 2 * π * x :=
    le_mul_of_one_le_left hx (by linarith [Real.two_le_pi])
  have h : ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (2 * π * x) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx hξ 2)
  -- `(a + b)ˢ ≤ aˢ + bˢ` for `s ≤ 1` and `(a + b)ˢ ≤ 2^{s - 1} (aˢ + bˢ)` for `s ≥ 1`.
  have hadd : (1 + ENNReal.ofReal (x ^ 2)) ^ s ≤ 2 ^ s * (1 ^ s + ENNReal.ofReal (x ^ 2) ^ s) := by
    rcases le_total s 1 with hs1 | hs1
    · refine (ENNReal.rpow_add_le_add_rpow _ _ hs hs1).trans (le_mul_of_one_le_left' ?_)
      simpa using ENNReal.rpow_le_rpow_of_exponent_le one_le_two hs
    · refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs1).trans
        (mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) _)
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.rpow_mul]
  refine hadd.trans ?_
  rw [ENNReal.one_rpow]
  gcongr

/-- **The `H^s` norm by the `L²` norm and the homogeneous seminorm.** For `s ≥ 0` and
`f ∈ L²(E, F)` in `H^s`, `‖f‖²_{H^s} ≤ 2ˢ (‖f‖₂² + |f|²_{\dot H^s})`. -/
theorem enorm_toBesselPotentialSpace_sq_le {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemSobolev s 2 (f : 𝓢'(E, F))) :
    ‖hf.toBesselPotentialSpace‖ₑ ^ 2 ≤ 2 ^ s * (‖f‖ₑ ^ 2 + eHomogeneousSobolevNorm f s ^ 2) := by
  set u := hf.toBesselPotentialSpace
  have hu : inclusionLp hs u = f := by
    refine toTemperedDistribution_injective ?_
    dsimp only
    rw [toTemperedDistribution_inclusionLp]
    exact MemSobolev.toBesselPotentialSpace_toDistr hf
  have hF : ⇑(𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] u.fourierFun :=
    hu ▸ coeFn_fourier_inclusionLp hs u
  have hL : ‖u‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourierFun ξ‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_sq_eq_integral_one_add_norm_sq_rpow_mul_norm_fourierFun_sq,
      ofReal_integral_eq_lintegral_ofReal (integrable_one_add_norm_sq_rpow_mul_norm_fourierFun_sq u)
        (ae_of_all _ fun ξ ↦ by positivity)]
  have hmeas : AEMeasurable (fun ξ ↦ ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  rw [hL, enorm_sq_eq_lintegral_fourier, eHomogeneousSobolevNorm_sq hs,
    ← lintegral_add_left' hmeas,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofNat_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [hF] with ξ hξ
  rw [← hξ, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 ≤
        2 ^ s * (1 + ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * s)) *
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
        gcongr
        exact ofReal_one_add_sq_rpow_le hs (norm_nonneg ξ)
    _ = _ := by rw [mul_assoc, add_mul, one_mul]

/-- **The Sobolev embedding with the homogeneous seminorm.** Let `E` have dimension `n`, let
`s > 0` and let `1 / q = 1 / 2 - s / n`. There is `C` such that every `f ∈ L²(E, F)` satisfies
`‖f‖_q ≤ C (‖f‖₂ + |f|_{\dot H^s})`. For `n = 3` and `s = 1 / 2` this is `H^{1/2} ⊆ L³`. -/
theorem exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm {s : ℝ} (hs : 0 < s)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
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
  refine ⟨(C.toNNReal + 1) * 2 ^ (s / 2), fun f ↦ ?_⟩
  rcases eq_or_ne (eHomogeneousSobolevNorm f s) ∞ with h | h
  · rw [h, add_top, ENNReal.mul_top (by positivity)]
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
  have hu : ‖u‖ₑ ≤ 2 ^ (s / 2) * (‖f‖ₑ + eHomogeneousSobolevNorm f s) := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← ENNReal.rpow_mul_natCast,
      Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]
    refine (enorm_toBesselPotentialSpace_sq_le hs.le hf).trans ?_
    gcongr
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
    _ ≤ (C.toNNReal + 1 : ℝ≥0) * (2 ^ (s / 2) * (‖f‖ₑ + eHomogeneousSobolevNorm f s)) := by
        gcongr
        · exact_mod_cast le_self_add
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_ofNat,
          mul_assoc]


/-- **Lower homogeneous seminorms by the `L²` norm and a higher one.** For `0 ≤ s ≤ t` and
`f ∈ L²(E, F)`, `|f|_{\dot H^s} ≤ ‖f‖₂ + |f|_{\dot H^t}`. -/
theorem eHomogeneousSobolevNorm_le_enorm_add {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f s ≤ ‖f‖ₑ + eHomogeneousSobolevNorm f t := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [eHomogeneousSobolevNorm_zero]
    exact le_self_add
  have ht : 0 < t := hs.trans_le hst
  set θ := s / t
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ₁ : θ ≤ 1 := (div_le_one ht).2 hst
  -- Interpolate between `0` and `t`, then bound the geometric mean by the arithmetic mean.
  have h := eHomogeneousSobolevNorm_le_rpow_mul_rpow le_rfl ht.le hθ₀ hθ₁ f
  rw [mul_zero, zero_add, div_mul_cancel₀ s ht.ne', eHomogeneousSobolevNorm_zero] at h
  have h1 := ENNReal.geom_mean_le_arith_mean2_weighted (1 - θ).toNNReal θ.toNNReal ‖f‖ₑ
    (eHomogeneousSobolevNorm f t) (by rw [← Real.toNNReal_add (by linarith) hθ₀]; simp)
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hθ₀] at h1
  refine h.trans (h1.trans (add_le_add ?_ ?_)) <;>
  · exact mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 (Real.toNNReal_le_one.2 (by linarith)))

/-- **The Sobolev embedding `H¹ ⊆ L^q`.** Let `E` have dimension `n` and let `q ≥ 2` with
`(n - 2) q ≤ 2n`: `q ≤ 2n / (n - 2)` when `n ≥ 3`, and any finite `q ≥ 2` when `n ≤ 2`. There is
`C` such that every `f ∈ L²(E, F)` satisfies `‖f‖_q ≤ C (‖f‖₂ + |f|_{\dot H^1})`. -/
theorem exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm_one {q : ℝ≥0} (hq : 2 ≤ q)
    (hqn : ((Module.finrank ℝ E : ℝ) - 2) * q ≤ 2 * Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm f q volume ≤ C * (‖f‖ₑ + eHomogeneousSobolevNorm f 1) := by
  rcases hq.eq_or_lt with rfl | hq
  · refine ⟨1, fun f ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul, ENNReal.coe_ofNat, ← Lp.eNorm_def]
    exact le_self_add
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hE | hE
  · -- In dimension zero `f` is constant and `volume` is a nonzero finite measure, so the `L^q`
    -- norm is a fixed multiple of the `L²` norm.
    have : Subsingleton E := Module.finrank_zero_iff.1 hE
    have hne : (volume : Measure E) ≠ 0 := NeZero.ne _
    have hpos : volume (Set.univ : Set E) ≠ 0 := by simpa using hne
    refine ⟨(volume (Set.univ : Set E) ^ (1 / (q : ℝ) - 1 / 2)).toNNReal, fun f ↦ ?_⟩
    have hc : (f : E → F) = fun _ ↦ f 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right le_self_add _)
    rw [Lp.eNorm_def, hc, eLpNorm_const _ (by exact_mod_cast (zero_lt_two.trans hq).ne') hne,
      eLpNorm_const _ two_ne_zero hne, ENNReal.coe_toNNReal (by finiteness), mul_left_comm,
      ← ENNReal.rpow_add _ _ hpos (measure_ne_top _ _)]
    simp
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hE
  have hq2 : (2 : ℝ) < q := by exact_mod_cast hq
  -- The embedding at the order `s = n (1 / 2 - 1 / q) ∈ (0, 1]`.
  set s : ℝ := Module.finrank ℝ E * (2⁻¹ - (q : ℝ)⁻¹)
  have hs : 0 < s := mul_pos hn (sub_pos.2 (inv_strictAnti₀ two_pos hq2))
  have hs1 : s ≤ 1 := by
    have : s = (Module.finrank ℝ E * q - 2 * Module.finrank ℝ E) / (2 * q) := by
      simp only [s]
      field_simp
    rw [this, div_le_one (by positivity)]
    linarith
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast (one_le_two.trans hq.le)⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm (F := F) hs
    (q := q) (by simp only [s]; field_simp; ring)
  refine ⟨2 * C, fun f ↦ (hC f).trans ?_⟩
  calc (C : ℝ≥0∞) * (‖f‖ₑ + eHomogeneousSobolevNorm f s)
      ≤ C * (‖f‖ₑ + (‖f‖ₑ + eHomogeneousSobolevNorm f 1)) := by
        gcongr
        exact eHomogeneousSobolevNorm_le_enorm_add hs.le hs1 f
    _ ≤ C * (2 * (‖f‖ₑ + eHomogeneousSobolevNorm f 1)) := by
        gcongr
        rw [two_mul]
        exact add_le_add_left le_self_add _
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_ofNat]; ring

/-- **`H¹ ⊆ L^q`.** If `f ∈ L²(E, F)` has finite seminorm `|f|_{\dot H^1}`, then `f ∈ L^q` for every
`q ≥ 2` with `(n - 2) q ≤ 2n`, where `n` is the dimension of `E`. -/
theorem memLp_of_eHomogeneousSobolevNorm_one_ne_top {q : ℝ≥0} (hq : 2 ≤ q)
    (hqn : ((Module.finrank ℝ E : ℝ) - 2) * q ≤ 2 * Module.finrank ℝ E)
    {f : Lp F 2 (volume : Measure E)} (hf : eHomogeneousSobolevNorm f 1 ≠ ∞) :
    MemLp f q volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm_one (F := F) hq hqn
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (two_pos.trans_le hq).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero hq0).2 ((hC f).trans_lt (by finiteness))

end MeasureTheory.Lp
