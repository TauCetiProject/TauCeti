/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.SmoothedModel
import TauCeti.Dynamics.Flow.Translation

/-!
# Bounded bandwidths do not suffice for monotone unsmoothing

In the Tauberian argument of H. Delange, *Généralisation du théorème de Ikehara* (1954),
§3.4, the bandwidth of the squared-sinc kernel can be taken arbitrarily large.
`exists_not_tendsto_of_bounded_bandwidth` shows why this matters. For any prescribed
`L > 0`, even knowing the same positive smoothed limit for every `0 < λ ≤ L` does not
force a limit of the normalized counting function.

Take `α(t) = (C + δ cos (ω t)) exp (a t) t^k`. A small positive amplitude preserves
monotonicity, while a frequency `ω ≥ 2L` lies outside the region where the Fourier
transform of any of these kernels is nonzero. The full-line average of the cosine
therefore vanishes. Restricting to positive time and inserting `delangeWeight k t * t^k`
changes this average by at most the missing mass in the smoothing of Delange's model,
which tends to zero.
-/

public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace TauCeti.HigherPoleTauberian

variable {a C : ℝ}

/-- **Bounded bandwidths do not suffice for monotone unsmoothing.** For every positive
abscissa, positive limit, natural exponent and positive bandwidth bound `L`, a single
function, nonnegative and nondecreasing on `[0, ∞)`, has the prescribed smoothed limit
for all bandwidths in `(0, L]`, but its normalized values have no limit at infinity.
In particular this happens for any one prescribed positive bandwidth. -/
theorem exists_not_tendsto_of_bounded_bandwidth (k : ℕ) (ha : 0 < a) (hC : 0 < C)
    {L : ℝ} (hL : 0 < L) :
    ∃ α : ℝ → ℝ, MonotoneOn α (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ α t) ∧
      (∀ ell ∈ Ioc (0 : ℝ) L,
        (∀ T : ℝ, IntegrableOn (fun t ↦
          delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T)) (Ioi 0)) ∧
        Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
          delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T)) atTop (𝓝 C)) ∧
      ∀ b : ℝ, ¬Tendsto (fun t ↦ α t / (exp (a * t) * t ^ k)) atTop (𝓝 b) := by
  let ω := 2 * L
  have hω : 0 < ω := by unfold ω; positivity
  let δ := a * C / (a + ω)
  have hδ : 0 < δ := by unfold δ; positivity
  have hbal : δ * (a + ω) = a * C := div_mul_cancel₀ _ (by positivity)
  let f := fun t ↦ C + δ * cos (ω * t)
  have hf (t : ℝ) : 0 ≤ f t := by
    have hδC : δ ≤ C := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    unfold f
    nlinarith [neg_one_le_cos (ω * t)]
  -- The exponential growth compensates for the downward slope of the cosine.
  have hm : Monotone (fun t ↦ f t * exp (a * t)) := by
    refine monotone_of_hasDerivAt_nonneg
      (f' := fun t ↦ (a * f t - δ * ω * sin (ω * t)) * exp (a * t)) ?_ ?_
    · intro t
      exact (((((hasDerivAt_id' t).const_mul ω).cos.const_mul δ).const_add C).mul
        ((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by unfold f; ring)
    · intro t
      refine mul_nonneg (sub_nonneg.mpr ?_) (exp_pos _).le
      unfold f
      nlinarith [mul_le_mul_of_nonneg_left (sin_le_one (ω * t)) (mul_pos hδ hω).le,
        mul_le_mul_of_nonneg_left (neg_one_le_cos (ω * t)) (mul_pos ha hδ).le]
  refine ⟨fun t ↦ f t * exp (a * t) * t ^ k, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    exact mul_le_mul (hm hxy) (pow_le_pow_left₀ hx hxy k) (pow_nonneg hx k)
      (mul_nonneg (hf y) (exp_pos _).le)
  · exact fun t ht ↦ mul_nonneg (mul_nonneg (hf t) (exp_pos _).le) (pow_nonneg ht _)
  · intro ell hell
    exact integrableOn_and_tendsto_integral_oscillating_model k hell.1
      ((mul_le_mul_of_nonneg_left hell.2 two_pos.le).trans (le_abs_self ω)) a C δ
  · intro b hb
    have hlim : Tendsto f atTop (𝓝 b) := hb.congr' <| by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have hp : Function.Periodic f (ω⁻¹ * (2 * π)) :=
      (cos_periodic.const_mul ω).comp (fun x ↦ C + δ * x)
    have he (z : ℝ) := hp.eq_of_tendsto_of_tendsto_add_nsmul hlim (z := z)
      (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_nsmul_const (by positivity)))
    have h := (he 0).trans (he (π / ω)).symm
    simp only [f, mul_zero, cos_zero, mul_div_cancel₀ _ hω.ne', cos_pi] at h
    linarith

end TauCeti.HigherPoleTauberian
