/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Energy of symmetric normalized kernels

For an almost everywhere symmetric kernel with row integrals almost everywhere one, the pairing
of a function with the defect of its kernel average equals half the integral of the product
of differences.
This identity expresses nonlocal energies without differentiating the functions and
allows pointwise inequalities to pass to symmetric averaging operators.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The energy identity for an almost everywhere symmetric kernel whose row integrals
are almost everywhere one. Only the two products occurring in the expansion need to be
integrable. The reference measure need not be a probability measure. -/
theorem integral_mul_sub_kernel_eq_half_integral
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    {K : A → A → ℝ} (hK : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (hmass : ∀ᵐ x ∂μ, ∫ y, K x y ∂μ = 1) {f g : A → ℝ}
    (hdiag : Integrable (fun z : A × A ↦ K z.1 z.2 * (f z.1 * g z.1)) (μ.prod μ))
    (hcross : Integrable (fun z : A × A ↦ K z.1 z.2 * (f z.1 * g z.2)) (μ.prod μ)) :
    (∫ x, f x * (g x - ∫ y, K x y * g y ∂μ) ∂μ) =
      (∫ z : A × A, K z.1 z.2 * (f z.1 - f z.2) * (g z.1 - g z.2)
        ∂μ.prod μ) / 2 := by
  let d : A × A → ℝ := fun z ↦ K z.1 z.2 * (f z.1 * g z.1)
  let c : A × A → ℝ := fun z ↦ K z.1 z.2 * (f z.1 * g z.2)
  have hleft : (∫ x, f x * (g x - ∫ y, K x y * g y ∂μ) ∂μ) =
      ∫ z, (d - c) z ∂μ.prod μ := by
    rw [integral_prod _ (hdiag.sub hcross)]
    apply integral_congr_ae
    filter_upwards [hdiag.prod_right_ae, hcross.prod_right_ae, hmass] with x hd hc hm
    dsimp only [Pi.sub_apply, d, c] at hd hc ⊢
    rw [integral_sub hd hc]
    rw [integral_mul_const, hm]
    simp_rw [mul_left_comm (K x _) (f x), integral_const_mul]
    ring
  have hexpand : (∫ z : A × A,
      K z.1 z.2 * (f z.1 - f z.2) * (g z.1 - g z.2) ∂μ.prod μ) =
      ∫ z, (d z + d z.swap - c z) - c z.swap ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards [hK] with z hz
    simp only [d, c, Prod.fst_swap, Prod.snd_swap, ← hz]
    ring
  have hd : Integrable d (μ.prod μ) := hdiag
  have hc : Integrable c (μ.prod μ) := hcross
  rw [hleft, hexpand]
  simp only [Pi.sub_apply]
  rw [integral_sub hd hc,
    integral_sub (f := fun z ↦ d z + d z.swap - c z) (g := fun z ↦ c z.swap)
      ((hd.add hd.swap).sub hc) hc.swap,
    integral_sub (f := fun z ↦ d z + d z.swap) (g := c) (hd.add hd.swap) hc,
    integral_add (f := d) (g := fun z ↦ d z.swap) hd hd.swap,
    integral_prod_swap, integral_prod_swap]
  ring

end TauCeti
