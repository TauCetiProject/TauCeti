/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator

/-!
# The Cauchy integral kernel on accretive Lipschitz curves

For a complex curve `z : ℝ → ℂ`, `cauchyCurveKernel z x y = (z x - z y)⁻¹`. When `z` is
bilipschitz (`δ * dist x y ≤ ‖z x - z y‖ ≤ M * dist x y` with `δ > 0`, e.g. an accretive
Lipschitz curve or Lipschitz graph `z t = t + I * h t`), this kernel satisfies the standard
Calderón–Zygmund estimates with exponent `1` and constant `4 * M / δ²` (Coifman–McIntosh–Meyer).
For the curves `s ↦ ζ * s - h s`, `cauchyCurveKernel_mul_sub` writes the kernel in terms of the
difference quotients of `h`.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The **Cauchy kernel** along a curve `z : ℝ → ℂ`: `cauchyCurveKernel z x y = (z x - z y)⁻¹`. -/
noncomputable def cauchyCurveKernel (z : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (z x - z y)⁻¹

theorem cauchyCurveKernel_apply (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z x y = (z x - z y)⁻¹ := (rfl)

@[simp]
theorem cauchyCurveKernel_self (z : ℝ → ℂ) (x : ℝ) :
    cauchyCurveKernel z x x = 0 := by simp [cauchyCurveKernel]

/-- The Cauchy kernel is antisymmetric: `K(y, x) = -K(x, y)`. -/
theorem cauchyCurveKernel_swap (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z y x = -cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel, cauchyCurveKernel, ← inv_neg, neg_sub]

/-- Scaling the curve by `c : ℂ` divides the Cauchy kernel by `c`. -/
theorem cauchyCurveKernel_const_mul (c : ℂ) (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun t ↦ c * z t) x y = c⁻¹ * cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel, cauchyCurveKernel, ← mul_sub, mul_inv]

/-- The Cauchy kernel of `s ↦ ζ * s - h s` at `(x, y)` is `(x - y)⁻¹ * (ζ - q)⁻¹`, where
`q = (h x - h y) / (x - y)`. For `x = y` both sides are `0`. -/
theorem cauchyCurveKernel_mul_sub (ζ : ℂ) (h : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun s ↦ ζ * s - h s) x y =
      ((x : ℂ) - y)⁻¹ * (ζ - (h x - h y) / (x - y))⁻¹ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hmul : ((x : ℂ) - y) * (ζ - (h x - h y) / (x - y)) = ζ * x - h x - (ζ * y - h y) := by
    rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.2 (Complex.ofReal_injective.ne hxy))]
    ring
  rw [cauchyCurveKernel_apply, ← mul_inv, hmul]

/-- **Size estimate for the Cauchy kernel:** `‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y`. -/
theorem norm_cauchyCurveKernel_le {z : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hlow : δ * dist x y ≤ ‖z x - z y‖) :
    ‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [cauchyCurveKernel, norm_inv, div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos hδ (dist_pos.2 hxy)) hlow

/-- **One-variable smoothness estimate for the Cauchy kernel** under pointwise bilipschitz
bounds at `(x, y)`, `(x, y')`, and `(y, y')`. -/
theorem norm_cauchyCurveKernel_sub_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ) {x y y' : ℝ}
    (hxy : δ * dist x y ≤ ‖z x - z y‖) (hxy' : δ * dist x y' ≤ ‖z x - z y'‖)
    (hyy' : ‖z y - z y'‖ ≤ M * dist y y') (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ ≤
      2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have hd : 0 < dist x y := lt_of_le_of_lt (by positivity) hy
  have hd' : dist x y / 2 < dist x y' := by linarith [dist_triangle x y' y, dist_comm y' y]
  have h1 : 0 < ‖z x - z y‖ := (mul_pos hδ hd).trans_le hxy
  have h2 : 0 < ‖z x - z y'‖ := (mul_pos hδ (by linarith)).trans_le hxy'
  rw [cauchyCurveKernel, cauchyCurveKernel, ← dist_eq_norm,
    dist_inv_inv₀ (norm_pos_iff.1 h1) (norm_pos_iff.1 h2), dist_sub_left, dist_eq_norm]
  have hden : δ ^ 2 * dist x y ^ 2 / 2 ≤ ‖z x - z y‖ * ‖z x - z y'‖ := by
    calc δ ^ 2 * dist x y ^ 2 / 2 = (δ * dist x y) * (δ * (dist x y / 2)) := by ring
      _ ≤ ‖z x - z y‖ * ‖z x - z y'‖ := mul_le_mul hxy
          ((mul_le_mul_of_nonneg_left hd'.le hδ.le).trans hxy') (by positivity)
          (norm_nonneg _)
  calc ‖z y - z y'‖ / (‖z x - z y‖ * ‖z x - z y'‖)
      ≤ (M * dist y y') / (δ ^ 2 * dist x y ^ 2 / 2) :=
        div_le_div₀ ((norm_nonneg _).trans hyy') hyy' (by positivity) hden
    _ = 2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by ring

/-- **Two-variable smoothness estimate for the Cauchy kernel** under pointwise bilipschitz
bounds at `(x, y)`, `(x, y')`, and `(y, y')`, matching
`TauCeti.IsStandardKernel.norm_sub_add_norm_sub_le`. -/
theorem norm_cauchyCurveKernel_sub_add_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ) {x y y' : ℝ}
    (hxy : δ * dist x y ≤ ‖z x - z y‖) (hxy' : δ * dist x y' ≤ ‖z x - z y'‖)
    (hyy' : ‖z y - z y'‖ ≤ M * dist y y') (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ +
        ‖cauchyCurveKernel z y x - cauchyCurveKernel z y' x‖ ≤
      4 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have h := norm_cauchyCurveKernel_sub_le hδ hxy hxy' hyy' hy
  rw [cauchyCurveKernel_swap z x y, cauchyCurveKernel_swap z x y', neg_sub_neg,
    norm_sub_rev (cauchyCurveKernel z x y')]
  exact (add_le_add h h).trans_eq (by ring)

/-- **Standard kernel membership.** A bounded linear operator `T` on `L²(ℝ, F)` represented off
compact supports by the Cauchy kernel of a bilipschitz curve `z` satisfies `HasStandardKernel`
with exponent `1` and constant `4 * M / δ²`. -/
theorem hasStandardKernel_cauchyCurveKernel {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F]
    {T : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ)}
    {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    (hrep : ∀ (f : Lp F 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, cauchyCurveKernel z x y • f y) :
    HasStandardKernel T (cauchyCurveKernel z)
      ⟨4 * M / δ ^ 2, div_nonneg
        (by linarith [show δ ≤ M by simpa using (hlow 1 0).trans (hup 1 0)]) (sq_nonneg δ)⟩ 1 where
  exponent_pos := zero_lt_one
  norm_le x y _ := by
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one]
    refine (norm_cauchyCurveKernel_le hδ (hlow x y)).trans
      (div_le_div_of_nonneg_right (?_ : δ⁻¹ ≤ 4 * M / δ ^ 2) dist_nonneg)
    rw [inv_eq_one_div, div_le_div_iff₀ hδ (by positivity)]
    nlinarith [show δ ≤ M by simpa using (hlow 1 0).trans (hup 1 0)]
  norm_sub_add_norm_sub_le x y y' hy := by
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one]
    rw [show dist x y ^ ((1 : ℝ) + 1) = dist x y ^ 2 by norm_cast]
    exact norm_cauchyCurveKernel_sub_add_le hδ (hlow x y) (hlow x y') (hup y y') hy
  ae_apply_eq_integral := hrep

end TauCeti
