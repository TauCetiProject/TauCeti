/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Transform
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.FirstOrder.Reflection
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Integrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Modulation
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Elementary rules of the non-linear Fourier transform

For a potential `q` square-integrable on `[0, ∞)` and `z` in the open upper half-plane, the
finite-time translation, modulation and dilation rules of the scattering functions
(Transform.lean) pass to the infinite-time data `a(∞, ·)`, `b(∞, ·)` and the non-linear Fourier
transform `q^ = ρ(∞, ·)`:

* **translation**, for `t₀ ≥ 0` and `q^{t₀}(u) = q(u - t₀) 1_{u ≥ t₀}`:
  `a_{q^{t₀}}(∞, z) = a_q(∞, z)` and `(q^{t₀})^(z) = e^{2izt₀} q^(z)`
  (`TauCeti.diracScatteringALimit_indicator_comp_sub`,
  `TauCeti.diracScatteringRhoLimit_indicator_comp_sub`,
  `TauCeti.diracScatteringBLimit_indicator_comp_sub`);
* **modulation**, for `ξ ∈ ℝ`: `(q e^{2iξ·})^(z) = q^(z + ξ)`, and likewise for `a`, `b`
  (`TauCeti.diracScatteringRhoLimit_mul_exp` and its companions);
* **dilation**, for `c > 0`: `(c q(c ·))^(z) = q^(z / c)`, and likewise for `a`, `b`
  (`TauCeti.diracScatteringRhoLimit_mul_comp_mul` and its companions).

The conjugation rule `(conj q)^(-conj z) = conj q^(z)` and its consequence
`q^(-conj z) = conj q^(z)` for potentials real almost everywhere are in RealPotential/Limit.lean.

For a potential integrable on `[0, ∞)` with `L = ∫₀^∞ |q|`, the **first-order approximation**
`|q^(z) - ∫₀^∞ q(s) e^{2izs} ds| ≤ sinh L - L + L (cosh L - 1)` holds on the closed half-plane
(`TauCeti.norm_diracScatteringRhoLimit_sub_integral_le_of_integrable`), and at real `x` the linear
term is Mathlib's Fourier transform `𝓕(q 1_{[0, ∞)})(-x / π)`
(`TauCeti.integral_Ioi_mul_exp_eq_fourier_indicator` in `TauCeti.Analysis.Fourier.HalfLine`).

The transformed potentials are again square-integrable on `[0, ∞)`
(`MeasureTheory.MemLp.restrict_Ici_indicator_comp_sub`,
`MeasureTheory.MemLp.cexp_I_mul_ofReal_mul`, `MeasureTheory.MemLp.restrict_Ici_smul_comp_mul`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology Interval Real

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

/-! ### Auxiliary lemmas -/

private theorem memLp_mul_exp (hq : MemLp q 2 (volume.restrict (Ici 0))) (ξ : ℝ) :
    MemLp (fun u ↦ q u * exp (2 * I * (u * ξ))) 2 (volume.restrict (Ici 0)) :=
  (hq.cexp_I_mul_ofReal_mul (2 * ξ)).ae_eq (ae_of_all _ fun u ↦ by
    rw [mul_comm]
    congr 2
    push_cast
    ring)

private theorem memLp_mul_comp_mul (hq : MemLp q 2 (volume.restrict (Ici 0))) {c : ℝ}
    (hc : 0 < c) : MemLp (fun u ↦ (c : ℂ) * q (c * u)) 2 (volume.restrict (Ici 0)) := by
  simpa only [Complex.real_smul] using hq.restrict_Ici_smul_comp_mul hc

private theorem tendsto_comp_add (t₀ : ℝ) {f : ℝ → ℂ} {w : ℂ} (hf : Tendsto f atTop (𝓝 w)) :
    Tendsto (fun t ↦ f (t + t₀)) atTop (𝓝 w) :=
  hf.comp (tendsto_atTop_add_const_right _ t₀ tendsto_id)

private theorem tendsto_comp_mul {c : ℝ} (hc : 0 < c) {f : ℝ → ℂ} {w : ℂ}
    (hf : Tendsto f atTop (𝓝 w)) : Tendsto (fun t ↦ f (c * t)) atTop (𝓝 w) :=
  hf.comp (tendsto_id.const_mul_atTop hc)

private theorem integrableOn_uIcc (hq : MemLp q 2 (volume.restrict (Ici 0))) {c : ℝ}
    (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) : IntegrableOn q (uIcc 0 (c * t)) := by
  rw [uIcc_of_le (mul_nonneg hc.le ht)]
  exact hq.integrableOn_Icc_of_Ici one_le_two

private theorem im_add_ofReal_pos (ξ : ℝ) (hz : 0 < z.im) : 0 < (z + ξ).im := by
  simpa using hz

private theorem im_div_pos {c : ℝ} (hc : 0 < c) (hz : 0 < z.im) : 0 < (z / c).im := by
  rw [div_ofReal_im]
  exact div_pos hz hc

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
    (hq.restrict_Ici_indicator_comp_sub ht₀) hz) ((tendsto_diracScatteringA hq hz).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (diracScatteringA_indicator_comp_sub (hq.integrableOn_Icc_of_Ici one_le_two) ht ht₀
    z).symm

/-- **Translation of `q^`.** For `t₀ ≥ 0` and `Im z > 0`, `(q^{t₀})^(z) = e^{2izt₀} q^(z)` with
`q^{t₀}(u) = q(u - t₀) 1_{u ≥ t₀}`. -/
theorem diracScatteringRhoLimit_indicator_comp_sub :
    diracScatteringRhoLimit ((Ici t₀).indicator fun u ↦ q (u - t₀)) z =
      exp (2 * I * (t₀ * z)) * diracScatteringRhoLimit q z := by
  refine tendsto_nhds_unique (tendsto_comp_add t₀ <| tendsto_diracScatteringRho
    (hq.restrict_Ici_indicator_comp_sub ht₀) hz)
    (((tendsto_diracScatteringRho hq hz).const_mul _).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [diracScatteringRho_def, diracScatteringRho_def,
    diracScatteringA_indicator_comp_sub (hq.integrableOn_Icc_of_Ici one_le_two) ht ht₀ z,
    diracScatteringB_indicator_comp_sub (hq.integrableOn_Icc_of_Ici one_le_two) ht ht₀ z,
    mul_div_assoc]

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
  tendsto_nhds_unique (tendsto_diracScatteringA (memLp_mul_exp hq ξ) hz)
    ((tendsto_diracScatteringA hq (im_add_ofReal_pos ξ hz)).congr fun t ↦
      (diracScatteringA_mul_exp q ξ t z).symm)

/-- **Modulation of `q^`.** For `ξ ∈ ℝ` and `Im z > 0`, `(q e^{2iξ·})^(z) = q^(z + ξ)`. -/
theorem diracScatteringRhoLimit_mul_exp :
    diracScatteringRhoLimit (fun u ↦ q u * exp (2 * I * (u * ξ))) z =
      diracScatteringRhoLimit q (z + ξ) :=
  tendsto_nhds_unique (tendsto_diracScatteringRho (memLp_mul_exp hq ξ) hz)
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
  refine tendsto_nhds_unique (tendsto_diracScatteringA (memLp_mul_comp_mul hq hc) hz)
    ((tendsto_comp_mul hc (tendsto_diracScatteringA hq (im_div_pos hc hz))).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (diracScatteringA_mul_comp_mul (integrableOn_uIcc hq hc ht) z).symm

/-- **Dilation of `q^`.** For `c > 0` and `Im z > 0`, `(c q(c ·))^(z) = q^(z / c)`. -/
theorem diracScatteringRhoLimit_mul_comp_mul :
    diracScatteringRhoLimit (fun u ↦ (c : ℂ) * q (c * u)) z =
      diracScatteringRhoLimit q (z / c) := by
  refine tendsto_nhds_unique
    (tendsto_diracScatteringRho (memLp_mul_comp_mul hq hc) hz)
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

end TauCeti
