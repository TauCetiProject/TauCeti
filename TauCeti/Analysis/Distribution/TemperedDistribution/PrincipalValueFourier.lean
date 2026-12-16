/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Distribution.TemperedDistribution.PrincipalValue
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.PrincipalValue
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Fourier transform of the principal value of `1 / x`

With Mathlib's normalization `𝓕 f ξ = ∫ e^{-2πi x ξ} f(x) dx`, extended to tempered distributions
by duality, this file computes the Fourier transforms of the elementary singular distributions on
the real line:

* `𝓕 (PV(1/x)) = -iπ sgn ξ` (`TemperedDistribution.fourier_principalValueInv`);
* `𝓕 (sgn x) = (iπ)⁻¹ PV(1/ξ)` (`TemperedDistribution.fourier_toLp_sign`);
* `𝓕 (1_{[0, ∞)}) = δ / 2 + (2πi)⁻¹ PV(1/ξ)` (`TemperedDistribution.fourier_toLp_indicator_Ici`);
* `𝓕 (1 / (x + i0)) = -2πi 1_{[0, ∞)}` and `𝓕 (1 / (x - i0)) = 2πi 1_{(-∞, 0]}`
  (`TemperedDistribution.fourier_invAddI0`, `TemperedDistribution.fourier_invSubI0`).

The bounded functions `sgn` and `1_{[0, ∞)}` are regarded as tempered distributions through their
classes in `L^∞`, so their values at the origin do not matter.

The first formula is the symbol `-i sgn ξ` of the Hilbert transform, read at the origin: for a
Schwartz function `φ` the annular integrals `∫_{ε ≤ |x| ≤ R} 𝓕 φ(x) / x dx` converge to
`PV(1/x) (𝓕 φ)` as `ε → 0⁺` and `R → ∞` independently
(`TemperedDistribution.tendsto_setIntegral_annulus_div_principalValueInv`), and by the theorem on
principal values of inverse Fourier transforms they converge to `-iπ ∫ sgn(ξ) φ(ξ) dξ`. The other
formulas follow by linearity, the oddness of `PV(1/x)` and `𝓕 δ = 1`.

## Main results

* `TemperedDistribution.tendsto_setIntegral_annulus_div_principalValueInv`: `PV(1/x)` as the limit
  of integrals over annuli.
* `TemperedDistribution.principalValueInv_fourier_apply`:
  `PV(1/x) (𝓕 φ) = -iπ ∫ φ(ξ) sgn(ξ) dξ`.
* `TemperedDistribution.fourier_principalValueInv`, `TemperedDistribution.fourier_toLp_sign`,
  `TemperedDistribution.fourier_toLp_indicator_Ici`, `TemperedDistribution.fourier_invAddI0`,
  `TemperedDistribution.fourier_invSubI0`: the five transforms above.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Section 5.1.1.
* V. Serov, *Fourier Series, Fourier Transform and Their Applications to Mathematical Physics*,
  Springer, 2017, Chapter 18.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real SchwartzMap

/-- The `Lᵖ` class of a function `f` is, as a tempered distribution, integration against `f`. -/
theorem MeasureTheory.MemLp.toTemperedDistribution_toLp_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → F}
    (hf : MemLp f p μ) (φ : 𝓢(E, ℂ)) :
    ((hf.toLp f : Lp F p μ) : 𝓢'(E, F)) φ = ∫ x, φ x • f x ∂μ := by
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp only [hx])

/-- The sign function, with complex values, is essentially bounded for every measure on `ℝ`. -/
theorem TauCeti.memLp_top_ofReal_sign (μ : Measure ℝ) :
    MemLp (fun x : ℝ ↦ (Real.sign x : ℂ)) ∞ μ :=
  memLp_top_of_bound (measurable_ofReal.comp measurable_real_sign).aestronglyMeasurable 1
    (.of_forall fun x ↦ by simpa using Real.abs_sign_le_one x)

namespace TemperedDistribution

open SchwartzMap TauCeti

/-! ### The transform of the principal value -/

/-- **`PV(1/x)` as a limit of integrals over annuli.** For a Schwartz function `f`,
`∫_{ε ≤ |x| ≤ R} f(x) / x dx → PV(1/x) f` as `ε → 0⁺` and `R → ∞` independently. -/
theorem tendsto_setIntegral_annulus_div_principalValueInv (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun q : ℝ × ℝ ↦ ∫ x in {x : ℝ | q.1 ≤ |x| ∧ |x| ≤ q.2}, f x / x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (principalValueInv f)) := by
  set k : ℝ × ℝ → ℝ → ℂ := fun q ↦ {x : ℝ | q.1 ≤ |x| ∧ |x| ≤ q.2}.indicator fun x ↦ (x : ℂ)⁻¹
    with hk
  have hs : ∀ q : ℝ × ℝ, MeasurableSet {x : ℝ | q.1 ≤ |x| ∧ |x| ≤ q.2} := fun q ↦ by measurability
  have hmeas : ∀ q, AEStronglyMeasurable (k q) volume := fun q ↦
    (measurable_ofReal.inv.indicator (hs q)).aestronglyMeasurable
  have hodd : ∀ q x, k q (-x) = -k q x := fun q x ↦ by
    simp only [hk, indicator_apply, mem_ofPred_eq, abs_neg, ofReal_neg, inv_neg]
    split_ifs
    · rfl
    · exact neg_zero.symm
  have hbound : ∀ q, ∀ x > 0, ‖k q x‖ ≤ x⁻¹ := fun q x hx ↦
    (norm_indicator_le_norm_self (fun x : ℝ ↦ (x : ℂ)⁻¹) x).trans_eq
      (by simp [abs_of_pos hx])
  have hlim : ∀ x > 0, Tendsto (fun q ↦ k q x) (𝓝[>] 0 ×ˢ atTop) (𝓝 (x : ℂ)⁻¹) := fun x hx ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_fst.eventually (nhdsWithin_le_nhds (gt_mem_nhds hx)),
      tendsto_snd.eventually (eventually_ge_atTop x)] with q hq₁ hq₂
    have hx' : x ∈ {x : ℝ | q.1 ≤ |x| ∧ |x| ≤ q.2} := by
      simpa [abs_of_pos hx] using And.intro (le_of_lt hq₁) hq₂
    exact (indicator_of_mem hx' fun x : ℝ ↦ (x : ℂ)⁻¹).symm
  refine (tendsto_setIntegral_Ioi_mul_principalValueInv f (.of_forall fun q ↦ (hmeas q).restrict)
    (.of_forall hbound) hlim).congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with q (hq : 0 < q.1)
  have hint : Integrable fun x ↦ f x * k q x := by
    refine f.integrable.mul_bdd (c := q.1⁻¹) (hmeas q) (.of_forall fun x ↦ ?_)
    by_cases h : x ∈ {x : ℝ | q.1 ≤ |x| ∧ |x| ≤ q.2}
    · simpa [hk, indicator_of_mem h] using inv_anti₀ hq h.1
    · simpa [hk, indicator_of_notMem h] using hq.le
  rw [← integral_mul_eq_setIntegral_Ioi_of_odd (.of_forall (hodd q)) hint,
    ← integral_indicator (hs q)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hk, indicator_apply, div_eq_mul_inv, mul_ite, mul_zero]

/-- **The principal value of a Fourier transform.** For a Schwartz function `φ`,
`PV(1/x) (𝓕 φ) = -iπ ∫ φ(ξ) sgn(ξ) dξ`. -/
theorem principalValueInv_fourier_apply (φ : 𝓢(ℝ, ℂ)) :
    principalValueInv (𝓕 φ) = -(π * I) * ∫ ξ, φ ξ * (Real.sign ξ : ℂ) := by
  -- The principal-value theorem on inverse Fourier transforms, at the origin.
  have h := ((tendstoUniformly_integral_hilbertKernel_fourierInv φ.integrable).tendsto_at
    0).const_mul (π : ℂ)
  refine tendsto_nhds_unique (tendsto_setIntegral_annulus_div_principalValueInv (𝓕 φ))
    (Tendsto.congr (fun q ↦ ?_) (h.trans_eq ?_))
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [zero_sub, Real.fourierInv_eq_fourier_neg, neg_neg, fourier_coe, real_smul,
      mul_inv, ofReal_mul, ofReal_inv]
    rw [mul_assoc, mul_inv_cancel_left₀ hπ, mul_comm, div_eq_mul_inv]
  · congr 1
    simp only [Real.fourierInv_apply_zero, rieszSymbol_real, one_mul, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    ring

/-- **The Fourier transform of the principal value**: `𝓕 (PV(1/x)) = -iπ sgn ξ`. -/
theorem fourier_principalValueInv :
    𝓕 principalValueInv =
      (-(π * I)) • ((memLp_top_ofReal_sign volume).toLp _ : 𝓢'(ℝ, ℂ)) := by
  ext φ
  rw [fourier_apply, principalValueInv_fourier_apply, _root_.smul_apply,
    MemLp.toTemperedDistribution_toLp_apply]
  simp only [smul_eq_mul]

/-! ### The transforms of the sign and of the Heaviside function -/

/-- **The Fourier transform of the sign function**: `𝓕 (sgn x) = (iπ)⁻¹ PV(1/ξ)`. -/
theorem fourier_toLp_sign :
    𝓕 ((memLp_top_ofReal_sign volume).toLp _ : 𝓢'(ℝ, ℂ)) = (π * I)⁻¹ • principalValueInv := by
  have hπ : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  ext φ
  -- `𝓕 (𝓕 φ)` is the reflection of `φ`, and `PV(1/x)` is odd.
  have hodd : principalValueInv (𝓕 (𝓕 φ)) = -principalValueInv φ := by
    simp only [principalValueInv_apply, fourier_fourier_apply, neg_neg, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [principalValueInv_fourier_apply, neg_mul, neg_inj] at hodd
  rw [fourier_apply, MemLp.toTemperedDistribution_toLp_apply, _root_.smul_apply, ← hodd,
    smul_eq_mul, inv_mul_cancel_left₀ hπ]
  simp only [smul_eq_mul]

/-- A bounded function equal to `(1 + c sgn x) / 2` almost everywhere defines the tempered
distribution `(1 + c sgn) / 2`. -/
private theorem toLp_eq_smul_add_sign {g : ℝ → ℂ} (hg : MemLp g ∞ volume) (c : ℂ)
    (h : g =ᵐ[volume] fun x ↦ 2⁻¹ * (1 + c * (Real.sign x : ℂ))) :
    (hg.toLp g : 𝓢'(ℝ, ℂ)) = (2⁻¹ : ℂ) •
      (volume.toTemperedDistribution + c • ((memLp_top_ofReal_sign volume).toLp _ : 𝓢'(ℝ, ℂ))) := by
  ext φ
  have hsign : Integrable fun x ↦ φ x * (Real.sign x : ℂ) :=
    φ.integrable.mul_bdd (c := 1) (memLp_top_ofReal_sign volume).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa using Real.abs_sign_le_one x)
  simp only [_root_.smul_apply, _root_.add_apply, MemLp.toTemperedDistribution_toLp_apply,
    Measure.toTemperedDistribution_apply, smul_eq_mul]
  rw [← integral_const_mul c, ← integral_add φ.integrable (hsign.const_mul c),
    ← integral_const_mul]
  refine integral_congr_ae (h.mono fun x hx ↦ ?_)
  simp only [hx]
  ring

/-- Almost everywhere, `1_{[0, ∞)} = (1 + sgn) / 2`. -/
private theorem indicator_Ici_ae_eq :
    (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      fun x ↦ 2⁻¹ * (1 + 1 * (Real.sign x : ℂ)) := by
  filter_upwards [volume.ae_ne 0] with x hx
  rcases hx.lt_or_gt with h | h
  · simp [h, Real.sign_of_neg h]
  · simp [h.le, Real.sign_of_pos h, one_add_one_eq_two]

/-- Almost everywhere, `1_{(-∞, 0]} = (1 - sgn) / 2`. -/
private theorem indicator_Iic_ae_eq :
    (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      fun x ↦ 2⁻¹ * (1 + -1 * (Real.sign x : ℂ)) := by
  filter_upwards [volume.ae_ne 0] with x hx
  rcases hx.lt_or_gt with h | h
  · simp [h.le, Real.sign_of_neg h, one_add_one_eq_two]
  · simp [h, Real.sign_of_pos h]

/-- **The Fourier transform of the Heaviside function**:
`𝓕 (1_{[0, ∞)}) = δ / 2 + (2πi)⁻¹ PV(1/ξ)`. -/
theorem fourier_toLp_indicator_Ici :
    𝓕 (((memLp_top_const (μ := volume) (1 : ℂ)).indicator measurableSet_Ici.nullMeasurableSet).toLp
      ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℂ)) : 𝓢'(ℝ, ℂ)) =
      (2⁻¹ : ℂ) • delta 0 + (2 * π * I)⁻¹ • principalValueInv := by
  rw [toLp_eq_smul_add_sign _ 1 indicator_Ici_ae_eq, FourierTransform.fourier_smul,
    FourierTransform.fourier_add, one_smul, fourier_toLp_sign, ← fourierInv_delta_zero,
    FourierTransform.fourier_fourierInv_eq, smul_add]
  simp only [smul_smul, mul_inv, mul_assoc]

/-! ### The transforms of the boundary values `1 / (x ± i0)` -/

/-- **The Fourier transform of `1 / (x + i0)`** is `-2πi 1_{[0, ∞)}`. -/
theorem fourier_invAddI0 :
    𝓕 invAddI0 = (-(2 * π * I)) •
      (((memLp_top_const (μ := volume) (1 : ℂ)).indicator measurableSet_Ici.nullMeasurableSet).toLp
        ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℂ)) : 𝓢'(ℝ, ℂ)) := by
  rw [toLp_eq_smul_add_sign _ 1 indicator_Ici_ae_eq, invAddI0_def, FourierTransform.fourier_sub,
    FourierTransform.fourier_smul, fourier_principalValueInv, fourier_delta_zero]
  module

/-- **The Fourier transform of `1 / (x - i0)`** is `2πi 1_{(-∞, 0]}`. -/
theorem fourier_invSubI0 :
    𝓕 invSubI0 = (2 * π * I) •
      (((memLp_top_const (μ := volume) (1 : ℂ)).indicator measurableSet_Iic.nullMeasurableSet).toLp
        ((Iic (0 : ℝ)).indicator fun _ ↦ (1 : ℂ)) : 𝓢'(ℝ, ℂ)) := by
  rw [toLp_eq_smul_add_sign _ (-1) indicator_Iic_ae_eq, invSubI0_def, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, fourier_principalValueInv, fourier_delta_zero]
  module

end TemperedDistribution
