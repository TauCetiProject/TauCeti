/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Integration on strips in the upper half-plane

An essentially bounded function on the half-plane has integrable time slices on finite
intervals for almost every spatial point. Weighting by an integrable function of space
allows the time and space integrals to be exchanged.
-/

public section

open Set Filter

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a time interval `(s, t]` with `s ≥ 0`, the product measure is at most that of the half
plane. -/
private theorem prod_restrict_Ioc_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (volume.restrict (Ioc s t)).prod volume ≤
      (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) :=
  Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)) le_rfl)
    le_rfl

variable {v : ℝ → ℝ → E} {B : ℝ}
  (hv : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Ioi 0)).prod volume))
  (hB : ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume), ‖v z.1 z.2‖ ≤ B)

include hv hB

/-- The product of a bounded function on the half plane and of an integrable function of `x` is
integrable on a strip `(s, t] × ℝ`. -/
theorem integrable_smul_prod_Ioc {ψ : ℝ → ℝ} (hψ : Integrable ψ) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : Integrable (fun p : ℝ × ℝ ↦ ψ p.2 • v p.1 p.2)
      ((volume.restrict (Ioc s t)).prod volume) := by
  have hle := prod_restrict_Ioc_le hs t
  exact (hψ.comp_snd (volume.restrict (Ioc s t))).smul_bdd B (hv.mono_measure hle)
    (ae_mono hle hB)

omit [NormedSpace ℝ E] in
/-- At almost every time, the slice `v t` is locally integrable. -/
theorem ae_locallyIntegrable_of_bdd_halfPlane :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), LocallyIntegrable (v t) := by
  filter_upwards [hv.prodMk_left, Measure.ae_ae_of_ae_prod hB] with t h1 h2
  exact (locallyIntegrable_const B).mono h1 (h2.mono fun x hx ↦ hx.trans (le_abs_self B))

omit [NormedSpace ℝ E] in
/-- For almost every `x`, the function `τ ↦ v τ x` is integrable and essentially bounded
on `(s, t]`. -/
theorem ae_integrable_slice_Ioc {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    ∀ᵐ x, Integrable (fun τ ↦ v τ x) (volume.restrict (Ioc s t)) ∧
      ∀ᵐ τ ∂(volume.restrict (Ioc s t)), ‖v τ x‖ ≤ B := by
  have hle := prod_restrict_Ioc_le hs t
  filter_upwards [(hv.mono_measure hle).prodMk_right,
    Measure.ae_ae_snd_of_ae_prod _ _ (ae_mono hle hB)] with x h1 h2
  exact ⟨.of_bound h1 B h2, h2⟩

/-- Exchange the time and space integrals of the weighted function over `(s, t]`. -/
theorem integral_sub_integral_eq_integral_slice_Ioc {k : ℝ → ℝ} (hk : Integrable k) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ τ in (0)..t, ∫ x, k x • v τ x) - ∫ τ in (0)..s, ∫ x, k x • v τ x =
      ∫ x, k x • ∫ τ in Ioc s t, v τ x := by
  have hint {r : ℝ} (hr : 0 ≤ r) : IntervalIntegrable (fun τ ↦ ∫ x, k x • v τ x) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).2
      (integrable_smul_prod_Ioc hv hB hk le_rfl r).integral_prod_left
  rw [intervalIntegral.integral_interval_sub_left (hint (hs.trans hst)) (hint hs),
    intervalIntegral.integral_of_le hst]
  simp_rw [← integral_smul]
  exact integral_integral_swap (integrable_smul_prod_Ioc hv hB hk hs t)

end MeasureTheory
