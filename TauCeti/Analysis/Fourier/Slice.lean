/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.SliceLimit
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Integral.CompactlySupported

/-!
# Fourier transforms of slices

For a compactly supported function `a` on `E × E` with bounded derivatives, the Fourier transform
of the slice `y ↦ a (0, y)` is integrable once `a` has more than `dim E` derivatives
(`TauCeti.integrable_fourier_slice_zero`), and the slice Fourier transforms depend Lipschitz
continuously on the slice parameter, with polynomial decay in the frequency
(`TauCeti.one_add_norm_pow_mul_norm_fourier_slice_sub_le`,
`TauCeti.norm_fourier_slice_scaled_sub_le`).
-/

public section

open MeasureTheory Set
open scoped ContDiff FourierTransform Real RealInnerProductSpace

namespace TauCeti

universe u

variable {E : Type*} {V : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If `a` on `E × E` is `C^N` with `N > dim E`, supported in `closedBall 0 R` and has
derivatives bounded by `S`, then the Fourier transform of its slice `y ↦ a (0, y)` is
integrable. -/
theorem integrable_fourier_slice_zero {a : E × E → V} {R S : ℝ} {N : ℕ}
    (hN : Module.finrank ℝ E < N) (ha : ContDiff ℝ N a)
    (hc : tsupport a ⊆ Metric.closedBall 0 R)
    (hS : ∀ i ≤ N, ∀ p, ‖iteratedFDeriv ℝ i a p‖ ≤ S) :
    Integrable (𝓕 (fun y ↦ a (0, y))) := by
  let f : E → V := fun y ↦ a (0, y)
  have hf : ContDiff ℝ N f := ha.comp (contDiff_const.prodMk contDiff_id)
  have hfc := tsupport_slice_subset hc 0
  have hfi : Integrable f := integrable_slice ha.continuous hc 0
  have hpow := integrable_one_add_norm (μ := (volume : Measure E))
    (by exact_mod_cast hN : (Module.finrank ℝ E : ℝ) < (N : ℝ))
  refine (hpow.const_mul (2 ^ N * (S * volume.real (Metric.closedBall (0 : E) R)))).mono'
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfi).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  have h := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf
    (isCompact_closedBall 0 R).measure_ne_top hfc (C := S) (fun j hj y ↦ ?_) w
  · rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  · exact (ha.contDiffAt.norm_iteratedFDeriv_prod_right_le j (by exact_mod_cast hj)).trans
      (hS j hj _)

/-- The Fourier transforms of the slices `y ↦ a (x, y)` and `y ↦ a (0, y)` of a compactly
supported `C^(N+1)` function differ by `O(‖x‖)`, with weight `(1 + ‖w‖) ^ N`. -/
theorem one_add_norm_pow_mul_norm_fourier_slice_sub_le {a : E × E → V} {R S : ℝ} {N : ℕ}
    (ha : ContDiff ℝ (N + 1 : ℕ) a) (hc : tsupport a ⊆ Metric.closedBall 0 R)
    (hS : ∀ i ≤ N + 1, ∀ p, ‖iteratedFDeriv ℝ i a p‖ ≤ S) (x w : E) :
    (1 + ‖w‖) ^ N * ‖𝓕 (fun y ↦ a (x, y)) w - 𝓕 (fun y ↦ a (0, y)) w‖ ≤
      2 ^ N * (S * ‖x‖ * volume.real (Metric.closedBall (0 : E) R)) := by
  let f : E → V := fun y ↦ a (x, y) - a (0, y)
  have hs (u : E) : ContDiff ℝ N (fun z ↦ a (u, z)) :=
    (ha.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk contDiff_id)
  have hfc : tsupport f ⊆ Metric.closedBall 0 R := by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    by_contra h
    have hz (u : E) : a (u, y) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z ↦ a (u, z))
        (fun hx ↦ h (tsupport_slice_subset hc u hx))
    exact hy (by simp [f, hz])
  have h := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
    (f := f) ((hs x).sub (hs 0)) (isCompact_closedBall 0 R).measure_ne_top hfc
    (fun j hj y ↦ norm_iteratedFDeriv_slice_sub_le ha hS hj x y) w
  have heq : 𝓕 f w = 𝓕 (fun y ↦ a (x, y)) w - 𝓕 (fun y ↦ a (0, y)) w := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub]
    · simp [f, smul_sub]
    · exact ((Real.fourierIntegral_convergent_iff' (innerSL ℝ) _).2
        (integrable_slice ha.continuous hc x))
    · exact ((Real.fourierIntegral_convergent_iff' (innerSL ℝ) _).2
        (integrable_slice ha.continuous hc 0))
  exact heq ▸ h

/-- On the scaled slice `x = s • w`, the difference of the slice Fourier transforms of a compactly
supported `C^(d+3)` function at `w` is `O(|s|)` with decay `(1 + ‖w‖) ^ -(d + 1)`. -/
theorem norm_fourier_slice_scaled_sub_le {a : E × E → V} {R S : ℝ} {d : ℕ}
    (ha : ContDiff ℝ (d + 3 : ℕ) a) (hc : tsupport a ⊆ Metric.closedBall 0 R)
    (hS : ∀ i ≤ d + 3, ∀ p, ‖iteratedFDeriv ℝ i a p‖ ≤ S) (s : ℝ) (w : E) :
    ‖𝓕 (fun y ↦ a (s • w, y)) w - 𝓕 (fun y ↦ a (0, y)) w‖ ≤
      2 ^ (d + 2) * volume.real (Metric.closedBall (0 : E) R) * S * |s| *
        (1 + ‖w‖) ^ (-(d + 1 : ℝ)) := by
  have h := one_add_norm_pow_mul_norm_fourier_slice_sub_le (N := d + 2) ha hc hS (s • w) w
  rw [norm_smul, Real.norm_eq_abs] at h
  have hp : 0 < 1 + ‖w‖ := by positivity
  rw [Real.rpow_neg hp.le, show (d + 1 : ℝ) = ((d + 1 : ℕ) : ℝ) by simp,
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp _)]
  have hS₀ := (norm_nonneg (iteratedFDeriv ℝ 0 a 0)).trans (hS 0 (by omega) 0)
  set A := ‖𝓕 (fun y ↦ a (s • w, y)) w - 𝓕 (fun y ↦ a (0, y)) w‖
  set K := 2 ^ (d + 2) * volume.real (Metric.closedBall (0 : E) R) * S * |s|
  apply (mul_le_mul_iff_of_pos_right hp).mp
  calc
    _ = (1 + ‖w‖) ^ (d + 2) * A := by rw [show d + 2 = d + 1 + 1 by omega, pow_succ]; ring
    _ ≤ 2 ^ (d + 2) * (S * (|s| * ‖w‖) * volume.real (Metric.closedBall (0 : E) R)) := h
    _ = K * ‖w‖ := by simp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end TauCeti
