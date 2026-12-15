/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Rectangle
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiation of an integral over a periodic cylinder

A divergence in the periodic coordinate contributes no boundary flux.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- If the derivative of the density is a divergence minus a source, its integral
over a cylinder has derivative equal to the two boundary fluxes minus the integral
of the source. The first coordinate is periodic and contributes no boundary term.
The time derivatives can be uniformly dominated only near the time of evaluation. -/
theorem hasDerivAt_setIntegral_cylinder_of_divergence_sub {L L' : ℝ → ℝ × ℝ → ℝ}
    {F G R : ℝ × ℝ → ℝ} {F' G' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    {a b : ℝ × ℝ} (hab : a ≤ b) {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hLmeas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (L u) (volume.restrict (Icc a b)))
    (hL : IntegrableOn (L t) (Icc a b))
    {bound : ℝ × ℝ → ℝ} (hbound : IntegrableOn bound (Icc a b))
    (hnorm : ∀ᵐ p ∂volume.restrict (Icc a b), ∀ u ∈ s, ‖L' u p‖ ≤ bound p)
    (hderiv : ∀ᵐ p ∂volume.restrict (Icc a b), ∀ u ∈ s, HasDerivAt (L · p) (L' u p) u)
    {S : Set (ℝ × ℝ)} (hS : S.Countable)
    (hcF : ContinuousOn F (Icc a b)) (hcG : ContinuousOn G (Icc a b))
    (hdF : ∀ p ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ S, HasFDerivAt F (F' p) p)
    (hdG : ∀ p ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ S, HasFDerivAt G (G' p) p)
    (hF : ∀ y ∈ Icc a.2 b.2, F (b.1, y) = F (a.1, y))
    (hR : IntegrableOn R (Icc a b))
    (hdiv : ∀ᵐ p ∂volume.restrict (Icc a b), L' t p + R p = F' p (1, 0) + G' p (0, 1)) :
    HasDerivAt (fun u ↦ ∫ p in Icc a b, L u p)
      (((∫ x in a.1..b.1, G (x, b.2)) - ∫ x in a.1..b.1, G (x, a.2)) -
        ∫ p in Icc a b, R p) t := by
  obtain ⟨u, hu⟩ := (𝓝[≠] t).exists_seq_tendsto
  obtain ⟨n, hn⟩ := (hu.eventually (hLmeas.filter_mono nhdsWithin_le_nhds)).exists_forall_of_atTop
  have hL'meas : AEStronglyMeasurable (L' t) (volume.restrict (Icc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (i : ℕ) p ↦ slope (L · p) t (u (i + n))) (fun i ↦ ?_) ?_
    · simp only [slope_def_field, div_eq_mul_inv]
      exact ((hn _ (Nat.le_add_left n i)).sub hL.aestronglyMeasurable).mul_const _
    · filter_upwards [hderiv] with p hp
      exact (hp t (mem_of_mem_nhds hs)).tendsto_slope.comp (hu.comp (tendsto_add_atTop_nat n))
  obtain ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hLmeas hL hL'meas hnorm hbound hderiv
  have hD := (hi.add hR).congr hdiv
  have hflux := integral_divergence_periodic_fst hab hS hcF hcG hdF hdG hF hD
  have heq := integral_congr_ae hdiv
  rw [integral_add hi hR, hflux] at heq
  convert hd using 1
  exact sub_eq_of_eq_add heq.symm

end TauCeti
