/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Contour.ConnectorLimit
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.Analysis.Contour.VerticalLineShift
import TauCeti.Analysis.MellinInversion

/-!
# Shifting the line of Mellin inversion (DLMF 2.5.6)

Let `G` be continuous on the closed strip `d ≤ Re z ≤ c` except at finitely many points of the open
strip, complex differentiable on the open strip off those points, integrable on both boundary lines,
and with `G(σ + iT) → 0` as `|T| → ∞` uniformly for `σ ∈ [d, c]`. The excluded points are isolated
singularities of `G` of any kind: removable, poles or essential. Then, for `x ≥ 0`,

`(2πi)⁻¹ ∫_{(c)} x^{-z} G(z) dz = ∑ Res(x^{-z} G(z)) + (2πi)⁻¹ ∫_{(d)} x^{-z} G(z) dz`,

in Mathlib's notation `mellinInv c G x = ∑_p Res(x^{-·} G, p) + mellinInv d G x`. By the
Riemann–Lebesgue estimate `TauCeti.mellinInv_isLittleO_nhdsGT_zero` of
`TauCeti.Analysis.MellinInversion` (DLMF 2.5.7), the remaining integral is `o(x^{-d})` as `x → 0+`.

## Main results

* `TauCeti.mellinInv_eq_sum_residue_add`: the shift of the line of Mellin inversion.
* `TauCeti.mellinInv_eq_mellinInv_of_differentiableOn`: without singularities the line of Mellin
  inversion can be shifted for functions with values in any complex normed space, by the vertical
  line shift `TauCeti.Contour.integral_vertical_eq_of_differentiableOn`.

The statement follows the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/AsymptoticApproximations/Mellin/Transforms.lean`. The line shift is proved here through Tau
Ceti's rectangle residue theorem instead of lean-DLMF's own contour machinery.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Topology Real Interval

namespace TauCeti

/-- **DLMF 2.5.6: shifting the line of Mellin inversion.** Let `G` be continuous on the closed
strip `d ≤ Re z ≤ c` except at a finite set `P` of points of the open strip, complex differentiable
on the open strip `d < Re z < c` off `P`, integrable on both lines, and with `G(σ + iT) → 0` as
`|T| → ∞` uniformly for `σ ∈ [d, c]`. Then for `x ≥ 0`,
`mellinInv c G x = ∑_{p ∈ P} Res(x^{-·} G, p) + mellinInv d G x`. -/
theorem mellinInv_eq_sum_residue_add {G : ℂ → ℂ} {c d x : ℝ} (hdc : d ≤ c) (hx : 0 ≤ x)
    (P : Finset ℂ) (hP : ∀ p ∈ P, d < p.re ∧ p.re < c)
    (hGc : ContinuousOn G ({z : ℂ | d ≤ z.re ∧ z.re ≤ c} \ (P : Set ℂ)))
    (hGd : DifferentiableOn ℂ G ({z : ℂ | d < z.re ∧ z.re < c} \ (P : Set ℂ)))
    (hc : Integrable fun y : ℝ => G (c + y * I)) (hd : Integrable fun y : ℝ => G (d + y * I))
    (hdecay : Tendsto (fun q : ℝ × ℝ => G (q.2 + q.1 * I)) (cocompact ℝ ×ˢ 𝓟 (Icc d c))
      (𝓝 0)) :
    mellinInv c G x =
      ∑ p ∈ P, Contour.residue (fun z => (x : ℂ) ^ (-z) * G z) p + mellinInv d G x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  set F : ℂ → ℂ := fun z => (x : ℂ) ^ (-z) * G z with hFdef
  have hpow (z : ℂ) : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (-z)) z :=
    analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.mpr hx)
  have hnorm (σ y : ℝ) : ‖(x : ℂ) ^ (-((σ : ℂ) + y * I))‖ = x ^ (-σ) := by
    rw [norm_cpow_eq_rpow_re_of_pos hx]; simp
  have hFc : ContinuousOn F ({z : ℂ | d ≤ z.re ∧ z.re ≤ c} \ (P : Set ℂ)) := fun z hz =>
    (hpow z).continuousAt.continuousWithinAt.mul (hGc z hz)
  have hFd : DifferentiableOn ℂ F ({z : ℂ | d < z.re ∧ z.re < c} \ (P : Set ℂ)) := fun z hz =>
    (hpow z).differentiableAt.differentiableWithinAt.mul (hGd z hz)
  have hline {σ : ℝ} (hσ : Integrable fun y : ℝ => G (σ + y * I)) :
      Integrable fun y : ℝ => F (σ + y * I) := by
    simpa [F, smul_eq_mul] using Complex.VerticalIntegrable.integrable_cpow_smul hσ hx
  -- `x^{-σ}` is bounded on `[d, c]`, so `x^{-z} G(z)` decays uniformly on the strip.
  have hX (σ : ℝ) (hσ : σ ∈ Icc d c) : x ^ (-σ) ≤ max (x ^ (-d)) (x ^ (-c)) := by
    rcases le_total 1 x with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hσ.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx h1 (by linarith [hσ.2])).trans
        (le_max_right _ _)
  have hdecayF : Tendsto (fun q : ℝ × ℝ => F (q.2 + q.1 * I)) (cocompact ℝ ×ˢ 𝓟 (Icc d c))
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hdecay.norm.const_mul (max (x ^ (-d))
      (x ^ (-c)))))
    refine mem_prod_principal.mpr (univ_mem' fun T σ hσ => ?_)
    simp only [hFdef, norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_right (hX σ hσ) (norm_nonneg _)
  have hhor := Contour.tendsto_intervalIntegral_horizontal (by rwa [uIcc_of_le hdc])
  have hshift := Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue F hdc P hP hFc hFd
    (hline hc) (hline hd) (hhor.mono_left atTop_le_cocompact)
    (hhor.mono_left atBot_le_cocompact)
  simp only [hFdef] at hshift
  have e : ((1 / (2 * π) : ℝ) : ℂ) * (2 * π) = 1 := by
    push_cast
    field_simp
  simp only [mellinInv, Complex.real_smul, smul_eq_mul]
  linear_combination ((1 / (2 * π) : ℝ) : ℂ) * hshift +
    (∑ p ∈ P, Contour.residue (fun z => (x : ℂ) ^ (-z) * G z) p) * e

/-- **Shifting the line of Mellin inversion for vector-valued functions.** Let `G : ℂ → E` be
continuous on the closed strip `d ≤ Re z ≤ c`, complex differentiable on the open strip, integrable
on both boundary lines, and with `G(σ + iT) → 0` as `|T| → ∞` uniformly for `σ ∈ [d, c]`. Then for
`x ≥ 0` the inverse Mellin transforms along the two lines agree:
`mellinInv c G x = mellinInv d G x`. The values of `G` may lie in any complex normed space. -/
theorem mellinInv_eq_mellinInv_of_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {G : ℂ → E} {c d x : ℝ} (hdc : d ≤ c) (hx : 0 ≤ x)
    (hGc : ContinuousOn G {z : ℂ | d ≤ z.re ∧ z.re ≤ c})
    (hGd : DifferentiableOn ℂ G {z : ℂ | d < z.re ∧ z.re < c})
    (hc : Integrable fun y : ℝ => G (c + y * I)) (hd : Integrable fun y : ℝ => G (d + y * I))
    (hdecay : Tendsto (fun q : ℝ × ℝ => G (q.2 + q.1 * I)) (cocompact ℝ ×ˢ 𝓟 (Icc d c))
      (𝓝 0)) :
    mellinInv c G x = mellinInv d G x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  set F : ℂ → E := fun z => (x : ℂ) ^ (-z) • G z with hFdef
  have hpow (z : ℂ) : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (-z)) z :=
    analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.mpr hx)
  have hnorm (σ y : ℝ) : ‖(x : ℂ) ^ (-((σ : ℂ) + y * I))‖ = x ^ (-σ) := by
    rw [norm_cpow_eq_rpow_re_of_pos hx]; simp
  -- `x^{-σ}` is bounded on `[d, c]`, so `x^{-z} G(z)` decays uniformly on the strip.
  have hX (σ : ℝ) (hσ : σ ∈ Icc d c) : x ^ (-σ) ≤ max (x ^ (-d)) (x ^ (-c)) := by
    rcases le_total 1 x with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hσ.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx h1 (by linarith [hσ.2])).trans
        (le_max_right _ _)
  have hdecayF : Tendsto (fun q : ℝ × ℝ => F (q.2 + q.1 * I)) (cocompact ℝ ×ˢ 𝓟 (Icc d c))
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hdecay.norm.const_mul (max (x ^ (-d))
      (x ^ (-c)))))
    refine mem_prod_principal.mpr (univ_mem' fun T σ hσ => ?_)
    simp only [hFdef, norm_smul, hnorm]
    exact mul_le_mul_of_nonneg_right (hX σ hσ) (norm_nonneg _)
  have hline {σ : ℝ} (hσ : Integrable fun y : ℝ => G (σ + y * I)) :
      Integrable fun y : ℝ => F (σ + y * I) := by
    simpa [hFdef] using Complex.VerticalIntegrable.integrable_cpow_smul hσ hx
  have hEq := Contour.integral_vertical_eq_of_differentiableOn (F := F) hdc
    (fun z hz => (hpow z).continuousAt.continuousWithinAt.smul (hGc z hz))
    (fun z hz => (hpow z).differentiableAt.differentiableWithinAt.smul (hGd z hz))
    (hline hc) (hline hd)
    (Contour.tendsto_intervalIntegral_horizontal (by rwa [uIcc_of_le hdc]))
  simp only [mellinInv, hFdef] at hEq ⊢
  rw [hEq]

/-- The residue of `x^{-z} G(z)` at a point where `G` has at most a simple pole. -/
theorem residue_cpow_neg_mul {G : ℂ → ℂ} {p L : ℂ} {x : ℂ} (hx : x ≠ 0)
    (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ G z)
    (h : Tendsto (fun z ↦ (z - p) * G z) (𝓝[≠] p) (𝓝 L)) :
    Contour.residue (fun z ↦ x ^ (-z) * G z) p = x ^ (-p) * L := by
  have hpow : Differentiable ℂ fun z : ℂ ↦ x ^ (-z) := fun z ↦
    (differentiableAt_id.neg).const_cpow (Or.inl hx)
  have hG := Contour.meromorphicAt_of_tendsto_sub_mul hd h
  rw [funext fun z ↦ mul_comm (x ^ (-z)) (G z), mul_comm,
    Contour.residue_mul_of_neg_one_le hG
      (Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul h) (hpow.analyticAt p),
    Contour.residue_eq_of_tendsto_sub_mul hG h]

end TauCeti
