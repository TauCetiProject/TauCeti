/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Deriv.MeanValue

/-!
# The scalar Riccati equation `u' = κ u²` on the negative half-line

For `κ > 0`, a positive solution of `u' = κ u²` on `(-∞, 0)` has an affine reciprocal:
`1 / u t = α - κ t` with `α ≥ 0` (`TauCeti.exists_eq_inv_of_deriv_eq_mul_sq`). Integrating once
more, a `w` with positive derivative, `w'' = κ w'²` on `(-∞, 0)` and limit `0` at `0⁻` is
`w t = -κ⁻¹ log (1 - t / r)` for some `r > 0` (`TauCeti.exists_eq_neg_mul_log_of_deriv_deriv_eq`).
The case `α = 0` is excluded because it would make `w` tend to `+∞` at `0⁻`.

These are the cumulant-generating functions of gamma laws, which is how the equation arises in
Lukacs' characterization of the gamma law.
-/

public section

open Filter Set Real
open scoped Topology

namespace TauCeti

/-- **The Riccati equation `u' = κ u²` on `(-∞, 0)`.** A positive solution `u` with `κ > 0` has an
affine reciprocal `1 / u t = α - κ t`, and `α ≥ 0`. Differentiability of `u` is not assumed: the
equation makes `deriv u` nonzero on `(-∞, 0)`. -/
theorem exists_eq_inv_of_deriv_eq_mul_sq {u : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hpos : ∀ t < 0, 0 < u t) (hode : ∀ t < 0, deriv u t = k * u t ^ 2) :
    ∃ α, 0 ≤ α ∧ ∀ t < 0, u t = (α - k * t)⁻¹ := by
  -- `1 / u + k t` has derivative `0`, so `1 / u` is affine.
  have hinv : ∀ t < 0, HasDerivAt (fun s ↦ (u s)⁻¹ + k * s) 0 t := by
    intro t ht
    have := (hpos t ht).ne'
    have hd : deriv u t ≠ 0 := by rw [hode t ht]; positivity
    refine (((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.inv this).add
      ((hasDerivAt_id' t).const_mul k)).congr_deriv ?_
    rw [hode t ht]
    field_simp
    ring
  obtain ⟨α, hα⟩ := isOpen_Iio.exists_is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun t ht ↦ (hinv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hinv t ht).deriv)
  have hu : ∀ t < 0, u t = (α - k * t)⁻¹ := fun t ht ↦ by
    rw [← inv_inv (u t)]
    congr 1
    linarith [hα t ht]
  have hαk : ∀ t < 0, 0 < α - k * t := fun t ht ↦ by
    simpa [hu t ht] using hpos t ht
  refine ⟨α, ?_, hu⟩
  by_contra! h
  have h1 := hαk (α / (2 * k)) (div_neg_of_neg_of_pos h (by positivity))
  have h2 : k * (α / (2 * k)) = α / 2 := by
    field_simp
  linarith

/-- **Integration of `w'' = κ w'²` on `(-∞, 0)`.** If `w` has positive derivative, tends to `0` at
`0⁻`, and solves `w'' = κ w'²` with `κ > 0`, then `w t = -κ⁻¹ log (1 - t / r)` for some `r > 0`:
`w` is the cumulant-generating function of a gamma law of shape `κ⁻¹` and rate `r`.
Differentiability of `w` is not assumed: its derivative is positive on `(-∞, 0)`. -/
theorem exists_eq_neg_mul_log_of_deriv_deriv_eq {w : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hpos : ∀ t < 0, 0 < deriv w t) (h0 : Tendsto w (𝓝[<] 0) (𝓝 0))
    (hode : ∀ t < 0, deriv (deriv w) t = k * deriv w t ^ 2) :
    ∃ r > 0, ∀ t < 0, w t = -k⁻¹ * log (1 - t / r) := by
  have hw : DifferentiableOn ℝ w (Iio 0) := fun t ht ↦
    (differentiableAt_of_deriv_ne_zero (hpos t ht).ne').differentiableWithinAt
  obtain ⟨α, hα0, hu⟩ := exists_eq_inv_of_deriv_eq_mul_sq hk hpos hode
  have hαk : ∀ t < 0, 0 < α - k * t := fun t ht ↦ by
    simpa [hu t ht] using hpos t ht
  rcases hα0.eq_or_lt with rfl | hα
  · -- If `α = 0`, then `w t = -k⁻¹ log (-t) + C` tends to `+∞` at `0⁻`.
    exfalso
    obtain ⟨C, hC⟩ := isOpen_Iio.exists_eq_add_of_deriv_eq (g := fun t ↦ -k⁻¹ * log (-t))
      isPreconnected_Iio hw
      (fun t ht ↦ (((hasDerivAt_neg t).log (neg_ne_zero.mpr (ne_of_lt ht))).const_mul
        (-k⁻¹)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ≠ 0 := ne_of_lt ht
        rw [(((hasDerivAt_neg t).log (neg_ne_zero.mpr ht')).const_mul (-k⁻¹)).deriv, hu t ht]
        field_simp
        ring)
    have hlim : Tendsto (fun t ↦ -k⁻¹ * log (-t) + C) (𝓝[<] 0) atTop := by
      simp only [log_neg_eq_log]
      exact tendsto_atTop_add_const_right _ C
        (tendsto_log_nhdsLT_zero.const_mul_atBot_of_neg (neg_lt_zero.2 (inv_pos.2 hk)))
    exact not_tendsto_atTop_of_tendsto_nhds h0
      (hlim.congr' (eventuallyEq_nhdsWithin_of_eqOn hC).symm)
  · refine ⟨α / k, div_pos hα hk, fun t ht ↦ ?_⟩
    have hg : ∀ s < 0, HasDerivAt (fun s ↦ -k⁻¹ * log (1 - s / (α / k)))
        (-k⁻¹ * ((-(1 / (α / k))) / (1 - s / (α / k)))) s := fun s hs ↦ by
      have hpos : 0 < 1 - s / (α / k) := by
        have := div_neg_of_neg_of_pos hs (div_pos hα hk)
        linarith
      convert ((((hasDerivAt_id' s).div_const (α / k)).const_sub 1).log hpos.ne').const_mul
        (-k⁻¹) using 2
    refine eqOn_Iio_of_deriv_eq hw
      (fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) h0 ?_ ht
    · rw [(hg s hs).deriv, hu s hs]
      have := (hαk s hs).ne'
      field_simp
    · have hc : ContinuousAt (fun s ↦ -k⁻¹ * log (1 - s / (α / k))) 0 :=
        (continuousAt_const.sub (continuousAt_id.div_const _)).log (by simp) |>.const_mul _
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

end TauCeti
