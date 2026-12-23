/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.MeanValue

/-!
# One step of descent along a direction

Let `f` be a real function on a real normed space whose derivative is `L`-Lipschitz, with `L ≥ 0`,
along the segment from `W` to `W - η D`, for a step size `η ≥ 0`. If the direction `D` has norm at
most `ρ` and the slope of `f` at `W` in the direction `D` is at least `c`, the descent lemma
`TauCeti.le_add_fderiv_add_of_lipschitz` gives the upper bound

`f (W - η D) ≤ f W - η c + (L / 2) η² ρ²`

(`TauCeti.apply_sub_smul_le_of_le_fderiv_apply`). It guarantees a decrease of `f` for the step
sizes at which the linear gain `η c` exceeds the quadratic penalty `(L / 2) η² ρ²`. For `c ≥ 0` and
`L ρ² > 0`, the step size `η = c / (L ρ²)` minimises this bound and gives a decrease of at least
`c² / (2 L ρ²)` (`TauCeti.apply_sub_div_smul_le_of_le_fderiv_apply`). When `L ρ² = 0`, that theorem
still holds, but both its step and its claimed decrease are `0`.

This is the form in which steepest descent under a norm is analysed: the norm of the space bounds
the quadratic term, while the slope is controlled by the dual norm of the derivative. The
steepest-descent guarantees for the operator norm, on linear maps and on matrices, are instances.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, arXiv:2409.20325,
  Proposition 5.
-/

public section

namespace TauCeti

/-- **One step of descent along a direction.** Let the derivative of `f` be `L`-Lipschitz, with
`L ≥ 0`, along the segment from `W` to `W - η D`, for a step size `η ≥ 0`. If `‖D‖ ≤ ρ` and the
slope of `f` at `W` in the direction `D` is at least `c`, then
`f (W - η D) ≤ f W - η c + (L / 2) η² ρ²`. -/
theorem apply_sub_smul_le_of_le_fderiv_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → ℝ} {W D : V} {L η c ρ : ℝ} (hη : 0 ≤ η) (hL₀ : 0 ≤ L)
    (hD : ‖D‖ ≤ ρ) (hc : c ≤ fderiv ℝ f W D)
    (hf : ∀ y ∈ segment ℝ W (W - η • D), DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • D), ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • D) ≤ f W - η * c + L / 2 * η ^ 2 * ρ ^ 2 := by
  rw [sub_eq_add_neg] at hf hL ⊢
  refine (le_add_fderiv_add_of_lipschitz hf hL).trans ?_
  have hnorm : ‖-(η • D)‖ ^ 2 ≤ η ^ 2 * ρ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hη, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2) (sq_nonneg η)
  rw [map_neg, map_smul, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left hc hη
  have h₂ := mul_le_mul_of_nonneg_left hnorm (div_nonneg hL₀ zero_le_two)
  linarith

/-- **One step of descent along a direction, with step size `c / (L ρ²)`.** Let the derivative of
`f` be `L`-Lipschitz, with `L ≥ 0`, along the segment from `W` to `W - (c / (L ρ²)) D`. If
`‖D‖ ≤ ρ` and the slope of `f` at `W` in the direction `D` is at least `c ≥ 0`, then this step
decreases `f` by at least `c² / (2 L ρ²)`. When `L ρ² = 0`, both the step and the claimed decrease
are `0`. -/
theorem apply_sub_div_smul_le_of_le_fderiv_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → ℝ} {W D : V} {L c ρ : ℝ} (hL₀ : 0 ≤ L) (hc₀ : 0 ≤ c)
    (hD : ‖D‖ ≤ ρ) (hc : c ≤ fderiv ℝ f W D)
    (hf : ∀ y ∈ segment ℝ W (W - (c / (L * ρ ^ 2)) • D), DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - (c / (L * ρ ^ 2)) • D),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - (c / (L * ρ ^ 2)) • D) ≤ f W - c ^ 2 / (2 * L * ρ ^ 2) := by
  rcases eq_or_ne (L * ρ ^ 2) 0 with h0 | h0
  · have h0' : 2 * L * ρ ^ 2 = 0 := by rw [mul_assoc, h0, mul_zero]
    simp [h0, h0']
  have h := apply_sub_smul_le_of_le_fderiv_apply
    (div_nonneg hc₀ (mul_nonneg hL₀ (sq_nonneg ρ))) hL₀ hD hc hf hL
  have hcalc : f W - c / (L * ρ ^ 2) * c + L / 2 * (c / (L * ρ ^ 2)) ^ 2 * ρ ^ 2 =
      f W - c ^ 2 / (2 * L * ρ ^ 2) := by
    obtain ⟨_, _⟩ := mul_ne_zero_iff.mp h0
    field_simp
    ring
  exact h.trans hcalc.le

end TauCeti
