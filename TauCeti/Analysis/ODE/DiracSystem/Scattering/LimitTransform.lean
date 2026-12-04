/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Transform
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential.Basic
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential.Limit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.FirstOrder.Reflection
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Integrable
public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Elementary rules of the non-linear Fourier transform

For a potential `q` square-integrable on `[0, ∞)` and `z` in the open upper half-plane, the
finite-time translation, modulation, dilation and conjugation rules of the scattering functions
(Transform.lean, RealPotential/Basic.lean) pass to the infinite-time data `a(∞, ·)`, `b(∞, ·)`
and the non-linear Fourier transform `q^ = ρ(∞, ·)`:

* **translation**, for `t₀ ≥ 0` and `q^{t₀}(u) = q(u - t₀) 1_{u ≥ t₀}`:
  `a_{q^{t₀}}(∞, z) = a_q(∞, z)` and `(q^{t₀})^(z) = e^{2izt₀} q^(z)`
  (`TauCeti.diracScatteringALimit_indicator_comp_sub`,
  `TauCeti.diracScatteringRhoLimit_indicator_comp_sub`,
  `TauCeti.diracScatteringBLimit_indicator_comp_sub`);
* **modulation**, for `ξ ∈ ℝ`: `(q e^{2iξ·})^(z) = q^(z + ξ)`, and likewise for `a`, `b`
  (`TauCeti.diracScatteringRhoLimit_mul_exp` and its companions);
* **dilation**, for `c > 0`: `(c q(c ·))^(z) = q^(z / c)`, and likewise for `a`, `b`
  (`TauCeti.diracScatteringRhoLimit_mul_comp_mul` and its companions);
* **conjugation**: `(conj q)^(-conj z) = conj q^(z)`, and for potentials real almost everywhere
  `q^(-conj z) = conj q^(z)` (`TauCeti.diracScatteringRhoLimit_conj_potential`,
  `TauCeti.diracScatteringRhoLimit_neg_conj_of_ae_im_eq_zero` and the companions for `b`).

For a potential integrable on `[0, ∞)` with `L = ∫₀^∞ |q|`, the **first-order approximation**
`|q^(z) - ∫₀^∞ q(s) e^{2izs} ds| ≤ sinh L - L + L (cosh L - 1)` holds on the closed half-plane
(`TauCeti.norm_diracScatteringRhoLimit_sub_integral_le_of_integrable`), and at real `x` the linear
term is Mathlib's Fourier transform `𝓕(q 1_{[0, ∞)})(-x / π)`
(`TauCeti.integral_mul_exp_eq_fourier_indicator`).

The transformed potentials are again square-integrable on `[0, ∞)`
(`TauCeti.memLp_restrict_Ici_indicator_comp_sub`, `TauCeti.memLp_restrict_Ici_mul_exp`,
`TauCeti.memLp_restrict_Ici_mul_comp_mul`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate Interval Real

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

/-! ### The transformed potentials are square-integrable -/

/-- If `q` is square-integrable on `[0, ∞)` and `t₀ ≥ 0`, then so is the translate
`q^{t₀}(u) = q(u - t₀) 1_{u ≥ t₀}`. -/
theorem memLp_restrict_Ici_indicator_comp_sub (hq : MemLp q 2 (volume.restrict (Ici 0)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    MemLp ((Ici t₀).indicator fun u ↦ q (u - t₀)) 2 (volume.restrict (Ici 0)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ u - t₀) (volume.restrict (Ici t₀))
      (volume.restrict (Ici 0)) := by
    have h := (measurePreserving_sub_right (volume : Measure ℝ) t₀).restrict_preimage
      (measurableSet_Ici (a := (0 : ℝ)))
    have hpre : (fun u : ℝ ↦ u - t₀) ⁻¹' Ici 0 = Ici t₀ := by
      ext u
      simp
    rwa [hpre] at h
  rw [memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ici, Ici_inter_Ici, max_eq_left ht₀]
  exact hq.comp_measurePreserving hmp

/-- If `q` is square-integrable on `[0, ∞)` and `ξ ∈ ℝ`, then so is the modulated potential
`q e^{2iξ·}`. -/
theorem memLp_restrict_Ici_mul_exp (hq : MemLp q 2 (volume.restrict (Ici 0))) (ξ : ℝ) :
    MemLp (fun u ↦ q u * exp (2 * I * (u * ξ))) 2 (volume.restrict (Ici 0)) := by
  refine hq.of_le (hq.aestronglyMeasurable.mul (by fun_prop : Continuous fun u : ℝ ↦
    exp (2 * I * (u * ξ))).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, show 2 * I * ((u : ℂ) * ξ) = ((2 * u * ξ : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one]

/-- If `q` is square-integrable on `[0, ∞)` and `c > 0`, then so is the dilated potential
`c q(c ·)`. -/
theorem memLp_restrict_Ici_mul_comp_mul (hq : MemLp q 2 (volume.restrict (Ici 0))) {c : ℝ}
    (hc : 0 < c) :
    MemLp (fun u ↦ (c : ℂ) * q (c * u)) 2 (volume.restrict (Ici 0)) := by
  have hmeas : Measurable fun u : ℝ ↦ c * u := measurable_const_mul c
  have hmap : Measure.map (fun u : ℝ ↦ c * u) (volume.restrict (Ici 0)) =
      ENNReal.ofReal |c⁻¹| • volume.restrict (Ici 0) := by
    have hpre : (fun u : ℝ ↦ c * u) ⁻¹' Ici 0 = Ici 0 := by
      ext u
      simp [mul_nonneg_iff_of_pos_left hc]
    rw [← hpre, ← Measure.restrict_map hmeas measurableSet_Ici, Real.map_volume_mul_left hc.ne',
      Measure.restrict_smul, hpre]
  have hq' : MemLp q 2 (Measure.map (fun u : ℝ ↦ c * u) (volume.restrict (Ici 0))) := by
    rw [hmap]
    exact hq.smul_measure ENNReal.ofReal_ne_top
  exact (hq'.comp_of_map hmeas.aemeasurable).const_mul (c : ℂ)

/-! ### Auxiliary limits -/

private theorem tendsto_comp_add (t₀ : ℝ) {f : ℝ → ℂ} {w : ℂ} (hf : Tendsto f atTop (𝓝 w)) :
    Tendsto (fun t ↦ f (t + t₀)) atTop (𝓝 w) :=
  hf.comp (tendsto_atTop_add_const_right _ t₀ tendsto_id)

private theorem tendsto_comp_mul {c : ℝ} (hc : 0 < c) {f : ℝ → ℂ} {w : ℂ}
    (hf : Tendsto f atTop (𝓝 w)) : Tendsto (fun t ↦ f (c * t)) atTop (𝓝 w) :=
  hf.comp (tendsto_id.const_mul_atTop hc)

private theorem integrableOn_Icc (hq : MemLp q 2 (volume.restrict (Ici 0))) (t : ℝ) :
    IntegrableOn q (Icc 0 t) :=
  hq.integrableOn_Icc_of_Ici one_le_two

private theorem integrableOn_uIcc (hq : MemLp q 2 (volume.restrict (Ici 0))) {c : ℝ}
    (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) : IntegrableOn q (uIcc 0 (c * t)) := by
  rw [uIcc_of_le (mul_nonneg hc.le ht)]
  exact integrableOn_Icc hq _

private theorem im_add_ofReal_pos (ξ : ℝ) (hz : 0 < z.im) : 0 < (z + ξ).im := by
  simpa using hz

private theorem im_div_pos {c : ℝ} (hc : 0 < c) (hz : 0 < z.im) : 0 < (z / c).im := by
  rw [div_ofReal_im]
  exact div_pos hz hc

private theorem im_neg_conj_pos (hz : 0 < z.im) : 0 < (-conj z).im := by
  simpa using hz

/-! ### Translation -/

section Translation

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hz : 0 < z.im)
include hq ht₀ hz

/-- **Translation of `a(∞, ·)`.** For `t₀ ≥ 0` and `Im z > 0`, `a_{q^{t₀}}(∞, z) = a_q(∞, z)`
with `q^{t₀}(u) = q(u - t₀) 1_{u ≥ t₀}`. -/
theorem diracScatteringALimit_indicator_comp_sub :
    diracScatteringALimit ((Ici t₀).indicator fun u ↦ q (u - t₀)) z =
      diracScatteringALimit q z := by
  refine tendsto_nhds_unique (tendsto_comp_add t₀ <| tendsto_diracScatteringA
    (memLp_restrict_Ici_indicator_comp_sub hq ht₀) hz) ((tendsto_diracScatteringA hq hz).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (diracScatteringA_indicator_comp_sub (integrableOn_Icc hq t) ht ht₀ z).symm

/-- **Translation of `q^`.** For `t₀ ≥ 0` and `Im z > 0`, `(q^{t₀})^(z) = e^{2izt₀} q^(z)` with
`q^{t₀}(u) = q(u - t₀) 1_{u ≥ t₀}`. -/
theorem diracScatteringRhoLimit_indicator_comp_sub :
    diracScatteringRhoLimit ((Ici t₀).indicator fun u ↦ q (u - t₀)) z =
      exp (2 * I * (t₀ * z)) * diracScatteringRhoLimit q z := by
  refine tendsto_nhds_unique (tendsto_comp_add t₀ <| tendsto_diracScatteringRho
    (memLp_restrict_Ici_indicator_comp_sub hq ht₀) hz)
    (((tendsto_diracScatteringRho hq hz).const_mul _).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [diracScatteringRho_def, diracScatteringRho_def,
    diracScatteringA_indicator_comp_sub (integrableOn_Icc hq t) ht ht₀ z,
    diracScatteringB_indicator_comp_sub (integrableOn_Icc hq t) ht ht₀ z, mul_div_assoc]

/-- **Translation of `b(∞, ·)`.** For `t₀ ≥ 0` and `Im z > 0`,
`b_{q^{t₀}}(∞, z) = e^{2izt₀} b_q(∞, z)` with `q^{t₀}(u) = q(u - t₀) 1_{u ≥ t₀}`. -/
theorem diracScatteringBLimit_indicator_comp_sub :
    diracScatteringBLimit ((Ici t₀).indicator fun u ↦ q (u - t₀)) z =
      exp (2 * I * (t₀ * z)) * diracScatteringBLimit q z := by
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def,
    diracScatteringRhoLimit_indicator_comp_sub hq ht₀ hz,
    diracScatteringALimit_indicator_comp_sub hq ht₀ hz, mul_assoc]

end Translation

/-! ### Modulation -/

section Modulation

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) (ξ : ℝ) (hz : 0 < z.im)
include hq hz

/-- **Modulation of `a(∞, ·)`.** For `ξ ∈ ℝ` and `Im z > 0`,
`a_{q e^{2iξ·}}(∞, z) = a_q(∞, z + ξ)`. -/
theorem diracScatteringALimit_mul_exp :
    diracScatteringALimit (fun u ↦ q u * exp (2 * I * (u * ξ))) z =
      diracScatteringALimit q (z + ξ) :=
  tendsto_nhds_unique (tendsto_diracScatteringA (memLp_restrict_Ici_mul_exp hq ξ) hz)
    ((tendsto_diracScatteringA hq (im_add_ofReal_pos ξ hz)).congr fun t ↦
      (diracScatteringA_mul_exp q ξ t z).symm)

/-- **Modulation of `q^`.** For `ξ ∈ ℝ` and `Im z > 0`, `(q e^{2iξ·})^(z) = q^(z + ξ)`. -/
theorem diracScatteringRhoLimit_mul_exp :
    diracScatteringRhoLimit (fun u ↦ q u * exp (2 * I * (u * ξ))) z =
      diracScatteringRhoLimit q (z + ξ) :=
  tendsto_nhds_unique (tendsto_diracScatteringRho (memLp_restrict_Ici_mul_exp hq ξ) hz)
    ((tendsto_diracScatteringRho hq (im_add_ofReal_pos ξ hz)).congr fun t ↦ by
      rw [diracScatteringRho_def, diracScatteringRho_def, diracScatteringA_mul_exp,
        diracScatteringB_mul_exp])

/-- **Modulation of `b(∞, ·)`.** For `ξ ∈ ℝ` and `Im z > 0`,
`b_{q e^{2iξ·}}(∞, z) = b_q(∞, z + ξ)`. -/
theorem diracScatteringBLimit_mul_exp :
    diracScatteringBLimit (fun u ↦ q u * exp (2 * I * (u * ξ))) z =
      diracScatteringBLimit q (z + ξ) := by
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def, diracScatteringRhoLimit_mul_exp hq ξ hz,
    diracScatteringALimit_mul_exp hq ξ hz]

end Modulation

/-! ### Dilation -/

section Dilation

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) {c : ℝ} (hc : 0 < c) (hz : 0 < z.im)
include hq hc hz

/-- **Dilation of `a(∞, ·)`.** For `c > 0` and `Im z > 0`, `a_{c q(c ·)}(∞, z) = a_q(∞, z / c)`. -/
theorem diracScatteringALimit_mul_comp_mul :
    diracScatteringALimit (fun u ↦ (c : ℂ) * q (c * u)) z = diracScatteringALimit q (z / c) := by
  refine tendsto_nhds_unique (tendsto_diracScatteringA (memLp_restrict_Ici_mul_comp_mul hq hc) hz)
    ((tendsto_comp_mul hc (tendsto_diracScatteringA hq (im_div_pos hc hz))).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (diracScatteringA_mul_comp_mul (integrableOn_uIcc hq hc ht) z).symm

/-- **Dilation of `q^`.** For `c > 0` and `Im z > 0`, `(c q(c ·))^(z) = q^(z / c)`. -/
theorem diracScatteringRhoLimit_mul_comp_mul :
    diracScatteringRhoLimit (fun u ↦ (c : ℂ) * q (c * u)) z =
      diracScatteringRhoLimit q (z / c) := by
  refine tendsto_nhds_unique
    (tendsto_diracScatteringRho (memLp_restrict_Ici_mul_comp_mul hq hc) hz)
    ((tendsto_comp_mul hc (tendsto_diracScatteringRho hq (im_div_pos hc hz))).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [diracScatteringRho_def, diracScatteringRho_def,
    diracScatteringA_mul_comp_mul (integrableOn_uIcc hq hc ht),
    diracScatteringB_mul_comp_mul (integrableOn_uIcc hq hc ht)]

/-- **Dilation of `b(∞, ·)`.** For `c > 0` and `Im z > 0`, `b_{c q(c ·)}(∞, z) = b_q(∞, z / c)`. -/
theorem diracScatteringBLimit_mul_comp_mul :
    diracScatteringBLimit (fun u ↦ (c : ℂ) * q (c * u)) z = diracScatteringBLimit q (z / c) := by
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def,
    diracScatteringRhoLimit_mul_comp_mul hq hc hz, diracScatteringALimit_mul_comp_mul hq hc hz]

end Dilation

/-! ### Conjugation and real potentials -/

section Conjugation

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) (hz : 0 < z.im)
include hq hz

/-- **The conjugate potential.** For `Im z > 0`, `(conj q)^(-conj z) = conj q^(z)`. -/
theorem diracScatteringRhoLimit_conj_potential :
    diracScatteringRhoLimit (fun s ↦ conj (q s)) (-conj z) =
      conj (diracScatteringRhoLimit q z) := by
  have hq' : MemLp (fun s ↦ conj (q s)) 2 (volume.restrict (Ici 0)) :=
    hq.of_le (continuous_conj.comp_aestronglyMeasurable hq.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ (RCLike.norm_conj (q s)).le)
  refine tendsto_nhds_unique (tendsto_diracScatteringRho hq' (im_neg_conj_pos hz))
    (((continuous_conj.tendsto _).comp (tendsto_diracScatteringRho hq hz)).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hqt := hq.integrableOn_Icc_of_Ici one_le_two (b := t)
  simp only [Function.comp_apply, diracScatteringRho_def, map_div₀,
    diracScatteringA_conj_potential hqt ht, diracScatteringB_conj_potential hqt ht]

/-- **The conjugate potential.** For `Im z > 0`, `b_{conj q}(∞, -conj z) = conj b_q(∞, z)`. -/
theorem diracScatteringBLimit_conj_potential :
    diracScatteringBLimit (fun s ↦ conj (q s)) (-conj z) = conj (diracScatteringBLimit q z) := by
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def, map_mul,
    diracScatteringRhoLimit_conj_potential hq hz,
    diracScatteringALimit_conj_potential (hq.locallyIntegrableOn one_le_two)]

variable (hre : ∀ᵐ s ∂volume.restrict (Ici 0), (q s).im = 0)
include hre

/-- **Real potentials.** For a potential real almost everywhere and `Im z > 0`,
`q^(-conj z) = conj q^(z)`. -/
theorem diracScatteringRhoLimit_neg_conj_of_ae_im_eq_zero :
    diracScatteringRhoLimit q (-conj z) = conj (diracScatteringRhoLimit q z) := by
  have hc : q =ᵐ[volume.restrict (Ici 0)] fun s ↦ conj (q s) :=
    hre.mono fun _ hs ↦ (conj_eq_iff_im.mpr hs).symm
  have hq' : MemLp (fun s ↦ conj (q s)) 2 (volume.restrict (Ici 0)) := hq.ae_eq hc
  refine tendsto_nhds_unique (tendsto_diracScatteringRho hq (im_neg_conj_pos hz)) ?_
  rw [← diracScatteringRhoLimit_conj_potential hq hz]
  refine (tendsto_diracScatteringRho hq' (im_neg_conj_pos hz)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hct : ∀ᵐ u, u ∈ Ι 0 t → q u = conj (q u) := by
    rw [uIoc_of_le ht]
    exact (ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self) hc)
  rw [diracScatteringRho_def, diracScatteringRho_def, diracScatteringA_congr_ae hct,
    diracScatteringB_congr_ae hct]

/-- **Real potentials.** For a potential real almost everywhere and `Im z > 0`,
`b(∞, -conj z) = conj b(∞, z)`. -/
theorem diracScatteringBLimit_neg_conj_of_ae_im_eq_zero :
    diracScatteringBLimit q (-conj z) = conj (diracScatteringBLimit q z) := by
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def, map_mul,
    diracScatteringRhoLimit_neg_conj_of_ae_im_eq_zero hq hz hre,
    diracScatteringALimit_neg_conj_of_ae_im_eq_zero (hq.locallyIntegrableOn one_le_two) hre]

end Conjugation

/-! ### First-order approximation -/

/-- **First-order approximation of `q^`.** For a potential integrable on `[0, ∞)` with
`L = ∫₀^∞ |q|` and `Im z ≥ 0`, `|q^(z) - ∫₀^∞ q(s) e^{2izs} ds| ≤ sinh L - L + L (cosh L - 1)`. -/
theorem norm_diracScatteringRhoLimit_sub_integral_le_of_integrable
    (hq : IntegrableOn q (Ici 0)) (hz : 0 ≤ z.im) :
    ‖diracScatteringRhoLimit q z - ∫ s in Ioi (0 : ℝ), q s * exp (2 * I * (s * z))‖ ≤
      Real.sinh (∫ s in Ioi (0 : ℝ), ‖q s‖) - (∫ s in Ioi (0 : ℝ), ‖q s‖) +
        (∫ s in Ioi (0 : ℝ), ‖q s‖) * (Real.cosh (∫ s in Ioi (0 : ℝ), ‖q s‖) - 1) :=
  norm_sub_diracScattering_firstOrder_le_of_tendsto hq hz
    (tendsto_diracScatteringRho_of_integrable hq hz)

/-- **The Fourier convention.** At real `x`, the linear term `∫₀^∞ q(s) e^{2ixs} ds` of the
first-order approximation is Mathlib's Fourier transform `𝓕(q 1_{[0, ∞)})(-x / π)`, since
`e^{2ixs} = e^{-2πi s w}` exactly for `w = -x / π`. -/
theorem integral_mul_exp_eq_fourier_indicator (q : ℝ → ℂ) (x : ℝ) :
    ∫ s in Ioi (0 : ℝ), q s * exp (2 * I * (s * x)) =
      FourierTransform.fourier ((Ici 0).indicator q) (-x / π) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  by_cases hv : v ∈ Ici (0 : ℝ)
  · simp only [indicator_of_mem hv, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    field_simp
  · simp [indicator_of_notMem hv]

end TauCeti
