/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.MetricSpace.LogLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# The derivative of a convolution and the oscillation of a function

Let `ρ` be a compactly supported `C¹` kernel and `f` a locally integrable function. The integral
of the derivative of `ρ` vanishes, so a constant may be subtracted from `f` in

`D(ρ ⋆ f)(x) = ∫ Dρ(t) f(x - t) dt`.

Hence the derivative at `x` is bounded by the oscillation of `f` around `x` at the scale of the
support of `ρ` (`HasCompactSupport.norm_fderiv_convolution_left_le_of_dist_le`). This bounds the
derivative of the mollification of a function which is neither bounded nor Lipschitz, if it has a
modulus of continuity. For example, the convolution of `ρ` with a log-Lipschitz map `f` is
Lipschitz, with a constant that depends only on `ρ` and on the constant of `f`
(`TauCeti.LogLipschitzWith.lipschitzWith_convolution_left`).

The same subtraction bounds the error of a convolution itself. For a continuous compactly supported
kernel `k` and a bilinear map `L`,

`(k ⋆ f)(x) - L (∫ k) (f x) = ∫ L (k t) (f (x - t) - f x) dt`,

so this error is at most `C ∫ ‖k t‖ ‖f (x - t) - f x‖ dt` when `‖L a b‖ ≤ C ‖a‖ ‖b‖`
(`HasCompactSupport.eNorm_convolution_sub_le_lintegral`). Minkowski's integral inequality turns the
pointwise bound into the `Lᵖ` bound

`‖k ⋆ f - L (∫ k) f‖ₚ ≤ C ∫ ‖k t‖ ‖f (· + t) - f‖ₚ dt`

for `1 ≤ p < ∞` (`HasCompactSupport.eLpNorm_convolution_sub_le_lintegral`). For a normalized
mollifier, `∫ k = 1`, this controls the mollification error by the `Lᵖ` modulus of continuity of
`f`. For the derivative of a mollifier, `∫ k = 0`, it controls the derivative of the mollification
by the same modulus (`HasCompactSupport.eLpNorm_fderiv_convolution_left_le_lintegral`).

## Implementation notes

The bilinear map `L` enters through a constant `C` with `‖L a b‖ ≤ C ‖a‖ ‖b‖` rather than through
its operator norm `‖L‖`: for the derivative of a mollifier `L` lives in the space
`(E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] F`, on which instance search does not find the operator norm.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton,
  1970, §A.1 (Minkowski's integral inequality).
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ρ : E → ℝ} {f : E → F}

/-- **The derivative of a convolution is bounded by the oscillation.** Let `ρ` be a compactly
supported `C¹` kernel and `f` a locally integrable function. If `f (x - t)` is within `M` of `f x`
for every `t` in the support of `ρ`, then `‖D(ρ ⋆ f)(x)‖ ≤ M ∫ ‖Dρ‖`. -/
theorem HasCompactSupport.norm_fderiv_convolution_left_le_of_dist_le
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hf : LocallyIntegrable f μ) {x : E}
    {M : ℝ} (hM : ∀ t ∈ tsupport ρ, dist (f (x - t)) (f x) ≤ M) :
    ‖fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] f) x‖ ≤ M * ∫ t, ‖fderiv ℝ ρ t‖ ∂μ := by
  have hDc := hρ.continuous_fderiv one_ne_zero
  have hD : Integrable (fderiv ℝ ρ) μ := hDc.integrable_of_hasCompactSupport (hρc.fderiv ℝ)
  set L := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E
  -- Subtract the constant `f x`, against which the derivative of `ρ` integrates to `0`.
  have hconst : ∫ t, L (fderiv ℝ ρ t) (f x) ∂μ = 0 := by
    simpa [TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hρ hρc] using
      (L.flip (f x)).integral_comp_comm hD
  have hintc : Integrable (fun t ↦ L (fderiv ℝ ρ t) (f x)) μ := (L.flip (f x)).integrable_comp hD
  have hint : Integrable (fun t ↦ L (fderiv ℝ ρ t) (f (x - t))) μ :=
    (hρc.fderiv ℝ).convolutionExists_left L hDc hf x
  rw [(hρc.hasFDerivAt_convolution_left _ hρ hf x).fderiv, convolution_def, ← sub_zero (∫ _, _ ∂μ),
    ← hconst, ← integral_sub hint hintc, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hD.norm.const_mul M) (.of_forall fun t ↦ ?_)
  rw [← map_sub, mul_comm M]
  by_cases ht : t ∈ tsupport ρ
  · refine opNorm_le_bound _ (by positivity [dist_nonneg.trans (hM t ht)]) fun v ↦ ?_
    have hMt : ‖f (x - t) - f x‖ ≤ M := by simpa [dist_eq_norm] using hM t ht
    calc ‖L (fderiv ℝ ρ t) (f (x - t) - f x) v‖ = ‖fderiv ℝ ρ t v‖ * ‖f (x - t) - f x‖ := by
          simp [L, norm_smul, -map_sub]
      _ ≤ ‖fderiv ℝ ρ t‖ * ‖v‖ * M := by
          gcongr
          exact le_opNorm _ _
      _ = ‖fderiv ℝ ρ t‖ * M * ‖v‖ := by ring
  · simp [fderiv_of_notMem_tsupport ℝ ht]

/-- **The convolution of a log-Lipschitz map with a compactly supported `C¹` kernel is
Lipschitz.** If the support of `ρ` lies in the closed ball of radius `R` around `0` and `f` is
log-Lipschitz with constant `C`, then `ρ ⋆ f` is Lipschitz with constant `C (R + 1) ∫ ‖Dρ‖`. -/
theorem TauCeti.LogLipschitzWith.lipschitzWith_convolution_left {C : ℝ≥0}
    (hf : LogLipschitzWith C f) (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) {R : ℝ}
    (hR : ∀ t ∈ tsupport ρ, ‖t‖ ≤ R) :
    LipschitzWith (C * (R + 1) * ∫ t, ‖fderiv ℝ ρ t‖ ∂μ).toNNReal (ρ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hloc : LocallyIntegrable f μ := hf.continuous.locallyIntegrable
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((hρc.contDiff_convolution_left _ hρ hloc).differentiable one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine (hρc.norm_fderiv_convolution_left_le_of_dist_le hρ hloc fun t ht ↦ ?_).trans
    (Real.le_coe_toNNReal _)
  refine (hf.dist_le_mul_add_one _ _).trans ?_
  gcongr
  simpa using hR t ht

section Translation

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {k : E → G}

omit [CompleteSpace F] in
/-- **The error of a convolution is bounded by the oscillation.** For a continuous compactly
supported kernel `k`, a continuous bilinear map `L` with `‖L a b‖ ≤ C ‖a‖ ‖b‖` and a locally
integrable `f`, `‖(k ⋆ f)(x) - L (∫ k) (f x)‖ ≤ C ∫ ‖k t‖ ‖f (x - t) - f x‖ dt`. -/
theorem HasCompactSupport.eNorm_convolution_sub_le_lintegral (hkc : HasCompactSupport k)
    (hk : Continuous k) {L : G →L[ℝ] F →L[ℝ] H} {C : ℝ≥0} (hL : ∀ a b, ‖L a b‖ ≤ C * ‖a‖ * ‖b‖)
    (hf : LocallyIntegrable f μ) (x : E) :
    ‖(k ⋆[L, μ] f) x - L (∫ t, k t ∂μ) (f x)‖ₑ ≤
      C * ∫⁻ t, ‖k t‖ₑ * ‖f (x - t) - f x‖ₑ ∂μ := by
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport hkc
  have hint : Integrable (fun t ↦ L (k t) (f (x - t))) μ := hkc.convolutionExists_left L hk hf x
  have hintc : Integrable (fun t ↦ L (k t) (f x)) μ := (L.flip (f x)).integrable_comp hki
  have hconst : L (∫ t, k t ∂μ) (f x) = ∫ t, L (k t) (f x) ∂μ :=
    ((L.flip (f x)).integral_comp_comm hki).symm
  rw [convolution_def, hconst, ← integral_sub hint hintc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
  rw [← map_sub, ← mul_assoc, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hL _ _)

omit [CompleteSpace F] in
/-- **The `Lᵖ` error of a convolution is bounded by the `Lᵖ` modulus of continuity.** For a
continuous compactly supported kernel `k`, a continuous bilinear map `L` with
`‖L a b‖ ≤ C ‖a‖ ‖b‖`, a locally integrable `f` and `1 ≤ p < ∞`,
`‖k ⋆ f - L (∫ k) f‖ₚ ≤ C ∫ ‖k t‖ ‖f (· + t) - f‖ₚ dt`. -/
theorem HasCompactSupport.eLpNorm_convolution_sub_le_lintegral (hkc : HasCompactSupport k)
    (hk : Continuous k) {L : G →L[ℝ] F →L[ℝ] H} {C : ℝ≥0} (hL : ∀ a b, ‖L a b‖ ≤ C * ‖a‖ * ‖b‖)
    (hf : LocallyIntegrable f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ (k ⋆[L, μ] f) x - L (∫ t, k t ∂μ) (f x)) p μ ≤
      C * ∫⁻ t, ‖k t‖ₑ * eLpNorm (fun x ↦ f (x + t) - f x) p μ ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  -- The integrand of the pointwise bound, as a function of `(x, t)`.
  set g : E → E → ℝ≥0∞ := fun x t ↦ ‖‖k t‖ • (f (x - t) - f x)‖ₑ with hg_def
  have hg (x t : E) : g x t = ‖k t‖ₑ * ‖f (x - t) - f x‖ₑ := by
    simp only [hg_def, eNorm_smul, eNorm_norm]
  have hgm : AEMeasurable (Function.uncurry g) (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun z : E × E ↦ f (z.1 - z.2)) (μ.prod μ) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)
    have h2 : AEStronglyMeasurable (fun z : E × E ↦ f z.1) (μ.prod μ) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact ((hk.comp continuous_snd).norm.aestronglyMeasurable.smul (h1.sub h2)).eNorm
  have hm (t : E) : AEStronglyMeasurable (fun x ↦ ‖k t‖ • (f (x - t) - f x)) μ :=
    ((hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_right μ t)).sub
      hf.aestronglyMeasurable).const_smul _
  -- At a fixed step `t`, the inner `Lᵖ` norm is that of a translation increment.
  have htr (t : E) : eLpNorm (fun x ↦ g x t) p μ =
      ‖k t‖ₑ * eLpNorm (fun x ↦ f (x + t) - f x) p μ := by
    rw [hg_def, eLpNorm_eNorm _ (hm t)]
    refine (eLpNorm_const_smul (‖k t‖) (fun x ↦ f (x - t) - f x) p μ).trans ?_
    rw [eNorm_norm, ← eLpNorm_comp_add_right (fun x ↦ f (x - t) - f x) t, ← eLpNorm_neg]
    simp only [add_sub_cancel_right, Pi.neg_def, neg_sub]
  have hG : AEStronglyMeasurable (fun x ↦ ∫⁻ t, g x t ∂μ) μ :=
    hgm.lintegral_prod_right'.aestronglyMeasurable
  have hconv : AEStronglyMeasurable (fun x ↦ (k ⋆[L, μ] f) x - L (∫ t, k t ∂μ) (f x)) μ :=
    (hkc.continuous_convolution_left L hk hf).aestronglyMeasurable.sub
      ((L (∫ t, k t ∂μ)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  -- The pointwise bound, then Minkowski's integral inequality.
  calc eLpNorm (fun x ↦ (k ⋆[L, μ] f) x - L (∫ t, k t ∂μ) (f x)) p μ
      ≤ eLpNorm (fun x ↦ (C : ℝ≥0∞) * ∫⁻ t, g x t ∂μ) p μ := by
        refine eLpNorm_mono_eNorm hconv fun x ↦ ?_
        simpa only [hg, eNorm_eq_self] using hkc.eNorm_convolution_sub_le_lintegral hk hL hf x
    _ = C * eLpNorm (fun x ↦ ∫⁻ t, g x t ∂μ) p μ :=
        eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hp)
    _ ≤ C * ∫⁻ t, eLpNorm (fun x ↦ g x t) p μ ∂μ := by
        gcongr
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG]
        simp only [eNorm_eq_self]
        refine (TauCeti.lintegral_Lp_lintegral_le hgm hP).trans_eq (lintegral_congr fun t ↦ ?_)
        have hgt : AEStronglyMeasurable (fun x ↦ g x t) μ := (hm t).eNorm.aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hgt]
        simp only [eNorm_eq_self]
    _ = C * ∫⁻ t, ‖k t‖ₑ * eLpNorm (fun x ↦ f (x + t) - f x) p μ ∂μ := by
        simp only [htr]

/-- **The derivative of a mollification is bounded by the `Lᵖ` modulus of continuity.** For a
compactly supported `C¹` kernel `ρ`, a locally integrable `f` and `1 ≤ p < ∞`,
`‖D(ρ ⋆ f)‖ₚ ≤ ∫ ‖Dρ(t)‖ ‖f (· + t) - f‖ₚ dt`. -/
theorem HasCompactSupport.eLpNorm_fderiv_convolution_left_le_lintegral (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ 1 ρ) (hf : LocallyIntegrable f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] f)) p μ ≤
      ∫⁻ t, ‖fderiv ℝ ρ t‖ₑ * eLpNorm (fun x ↦ f (x + t) - f x) p μ ∂μ := by
  set L : (E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] F := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E
  have hL (a : E →L[ℝ] ℝ) (b : F) : ‖L a b‖ ≤ (1 : ℝ≥0) * ‖a‖ * ‖b‖ := by
    refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [L, precompL_apply, lsmul_apply, norm_smul, NNReal.coe_one, one_mul]
    rw [mul_right_comm]
    gcongr
    exact le_opNorm a v
  -- The derivative of `ρ` integrates to zero, so `D(ρ ⋆ f) = Dρ ⋆ f - (∫ Dρ) f`.
  have hD : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] f) =
      fun x ↦ (fderiv ℝ ρ ⋆[L, μ] f) x - L (∫ t, fderiv ℝ ρ t ∂μ) (f x) := by
    simp only [TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hρ hρc, map_zero, zero_apply,
      sub_zero]
    exact funext fun x ↦ (hρc.hasFDerivAt_convolution_left _ hρ hf x).fderiv
  rw [hD]
  simpa only [ENNReal.coe_one, one_mul] using (hρc.fderiv ℝ).eLpNorm_convolution_sub_le_lintegral
    (hρ.continuous_fderiv one_ne_zero) hL hf hp hp_top

end Translation
