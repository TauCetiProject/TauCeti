/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Analysis.LaplaceTransform.BoundedVariation
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation.OneSidedLimits

/-!
# Principal-value Mellin inversion at a point of bounded variation

If `f` is Mellin convergent on the line `Re s = σ` and has bounded variation near `x₀ > 0`, the
symmetric truncations of its inverse Mellin integral converge to the mean
`(f(x₀⁻) + f(x₀⁺)) / 2` of the one-sided limits of `f`. The Mellin transform of `f` is the
two-sided Laplace transform of `g(u) = f(e^{-u})`, which has bounded variation near `-log x₀`
because `u ↦ e^{-u}` is monotone; as it reverses order, the left limit of `g` at `-log x₀` is the
right limit of `f` at `x₀` and vice versa. So this is
`TauCeti.tendsto_truncated_laplaceInv_of_boundedVariationOn`. Neither continuity at `x₀` nor
integrability of the transform on the line is assumed.

## Main results

* `TauCeti.tendsto_truncated_mellinInv_of_boundedVariationOn`: principal-value Mellin inversion at
  a point of bounded variation.

## References

The transfer from Laplace inversion follows Robby Sneiderman's bilateral Laplace inversion in the
Prime Number Theorem and more project, `PrimeNumberTheoremAnd/LaplaceInversion.lean`
(<https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>, revision `19a7a38`), as adapted in
`TauCeti.Analysis.MellinTransform.Dini`.
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- Near `-log x₀`, the map `u ↦ e^{-u}` sends left neighbourhoods to right neighbourhoods of
`x₀`. -/
private theorem tendsto_exp_neg_nhdsLT {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun u ↦ Real.exp (-u)) (𝓝[<] (-Real.log x₀)) (𝓝[>] x₀) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := ((Real.continuous_exp.comp continuous_neg).tendsto (-Real.log x₀)).mono_left
      (nhdsWithin_le_nhds (s := Iio (-Real.log x₀)))
    simpa [Function.comp_def, Real.exp_log hx₀] using h
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u < -Real.log x₀)
    rw [mem_Ioi, ← Real.exp_log hx₀]
    exact Real.exp_lt_exp.2 (by linarith)

/-- Near `-log x₀`, the map `u ↦ e^{-u}` sends right neighbourhoods to left neighbourhoods of
`x₀`. -/
private theorem tendsto_exp_neg_nhdsGT {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun u ↦ Real.exp (-u)) (𝓝[>] (-Real.log x₀)) (𝓝[<] x₀) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := ((Real.continuous_exp.comp continuous_neg).tendsto (-Real.log x₀)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (-Real.log x₀)))
    simpa [Function.comp_def, Real.exp_log hx₀] using h
  · filter_upwards [self_mem_nhdsWithin] with u (hu : -Real.log x₀ < u)
    rw [mem_Iio, ← Real.exp_log hx₀]
    exact Real.exp_lt_exp.2 (by linarith)

/-- Bounded variation of `f` near `x₀ > 0` gives bounded variation of `u ↦ f(e^{-u})` near
`-log x₀`. -/
private theorem exists_boundedVariationOn_comp_exp_neg {f : ℝ → ℂ} {x₀ δ : ℝ} (hx₀ : 0 < x₀)
    (hδ : 0 < δ) (hbv : BoundedVariationOn f (Icc (x₀ - δ) (x₀ + δ))) :
    ∃ δ' > 0, BoundedVariationOn (fun u ↦ f (Real.exp (-u)))
      (Icc (-Real.log x₀ - δ') (-Real.log x₀ + δ')) := by
  -- a window around `-log x₀` that `u ↦ e^{-u}` maps into `[x₀ - δ, x₀ + δ]`
  set δ' := Real.log ((x₀ + δ) / x₀)
  have hδ' : 0 < δ' := Real.log_pos (by rw [one_lt_div hx₀]; linarith)
  have hup : x₀ * Real.exp δ' = x₀ + δ := by
    rw [Real.exp_log (by positivity)]
    field_simp
  have hlow : x₀ - δ ≤ x₀ * Real.exp (-δ') := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    nlinarith
  have hmaps : MapsTo (fun u ↦ Real.exp (-u)) (Icc (-Real.log x₀ - δ') (-Real.log x₀ + δ'))
      (Icc (x₀ - δ) (x₀ + δ)) := by
    intro u hu
    have he (v : ℝ) : Real.exp (-(-Real.log x₀ + v)) = x₀ * Real.exp (-v) := by
      rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hx₀]
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ Icc (-δ') δ', -Real.log x₀ + v = u :=
      ⟨u + Real.log x₀, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩
    simp only [he]
    exact ⟨hlow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hv.2]))
      hx₀.le), hup ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hv.1])) hx₀.le⟩
  exact ⟨δ', hδ', ne_top_of_le_ne_top hbv <| eVariationOn.comp_le_of_antitoneOn f _
    (fun _ _ _ _ h ↦ Real.exp_le_exp.2 (neg_le_neg h)) hmaps⟩

/-- **Principal-value Mellin inversion at a point of bounded variation.** If `f` is Mellin
convergent on the line `Re s = σ` and has bounded variation near `x₀ > 0`, the symmetric
truncations of its inverse Mellin integral converge to the mean of the one-sided limits of `f`
at `x₀`. -/
theorem tendsto_truncated_mellinInv_of_boundedVariationOn {f : ℝ → ℂ} {σ : ℝ}
    (hf : MellinConvergent f σ) {x₀ δ : ℝ} (hx₀ : 0 < x₀) (hδ : 0 < δ)
    (hbv : BoundedVariationOn f (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) *
        ∫ y in -T..T, (x₀ : ℂ) ^ (-((σ : ℂ) + y * I)) * mellin f ((σ : ℂ) + y * I))
      atTop (𝓝 ((Function.leftLim f x₀ + Function.rightLim f x₀) / 2)) := by
  obtain ⟨δ', hδ', hbvg⟩ := exists_boundedVariationOn_comp_exp_neg hx₀ hδ hbv
  -- left and right exchange under `u = -log t`
  have hleft : Function.leftLim (fun u ↦ f (Real.exp (-u))) (-Real.log x₀) =
      Function.rightLim f x₀ :=
    leftLim_eq_of_tendsto ((hbv.tendsto_rightLim_of_mem_nhdsGT (mem_of_superset
      (Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ hδ))
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith))))).comp
        (tendsto_exp_neg_nhdsLT hx₀))
  have hright : Function.rightLim (fun u ↦ f (Real.exp (-u))) (-Real.log x₀) =
      Function.leftLim f x₀ :=
    rightLim_eq_of_tendsto ((hbv.tendsto_leftLim_of_mem_nhdsLT (mem_of_superset
      (Ioo_mem_nhdsLT (sub_lt_self x₀ hδ))
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))))).comp
        (tendsto_exp_neg_nhdsGT hx₀))
  -- the Laplace form for `g(u) = f(e^{-u})` at `u₀ = -log x₀`, with `c = σ`
  have hg : Integrable fun u : ℝ ↦ (Real.exp (-σ * u) : ℂ) * f (Real.exp (-u)) := by
    simpa [ofReal_exp, smul_eq_mul] using (mellinConvergent_iff_integrable_exp_smul f σ).mp hf
  have H := tendsto_truncated_laplaceInv_of_boundedVariationOn hg hδ' hbvg
  rw [hleft, hright, add_comm] at H
  refine H.congr fun T ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [mellin_eq_integral_exp_smul, mul_comm, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx₀.ne'),
    ← ofReal_log hx₀.le]
  simp only [smul_eq_mul, neg_mul]
  push_cast
  ring_nf

end TauCeti
