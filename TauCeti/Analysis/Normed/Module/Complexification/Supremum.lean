/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Complexification

/-!
# Taylor seminorms on supremum-norm spaces

For a real seminorm given by a supremum of absolute values of real functionals,
`TauCeti.Complexification.norm_le_iff_of_norm_le_iff` expresses the Taylor seminorm
as the supremum of the corresponding complex moduli. This identifies Taylor norms
on supremum-norm spaces, such as real continuous functions with point evaluations.

The characterization uses algebraic real functionals and requires no completeness.
-/

public section

noncomputable section

namespace TauCeti.Complexification

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real functional applied to the real part of a rotation `w • z` is the real part of the
rotated complex number `w * (φ (re z) + i φ (im z))`. -/
private theorem apply_smul_re (φ : Module.Dual ℝ X) (w : ℂ) (z : Complexification X) :
    φ (w • z).re = (w * ⟨φ z.re, φ z.im⟩).re := by
  simp [smul_re, Complex.mul_re]

/-- **The Taylor seminorm of a supremum seminorm.** If the seminorm of `X` is the supremum of
`|φ t x|` over a family of real functionals, then the Taylor seminorm of `z = x + i y` is the
supremum of the moduli `|φ t x + i φ t y|`. Both suprema are stated as least nonnegative upper
bounds. -/
theorem norm_le_iff_of_norm_le_iff {ι : Type*} (φ : ι → Module.Dual ℝ X)
    (hφ : ∀ x : X, ∀ r, 0 ≤ r → (‖x‖ ≤ r ↔ ∀ t, |φ t x| ≤ r)) (z : Complexification X) {r : ℝ}
    (hr : 0 ≤ r) : ‖z‖ ≤ r ↔ ∀ t, ‖(⟨φ t z.re, φ t z.im⟩ : ℂ)‖ ≤ r := by
  refine ⟨fun hz t ↦ ?_, fun h ↦ norm_le_iff.2 fun w ↦ (hφ _ r hr).2 fun t ↦ ?_⟩
  · -- Rotate `c = φ t z.re + i φ t z.im` onto the positive real axis.
    set c : ℂ := ⟨φ t z.re, φ t z.im⟩
    rcases eq_or_ne c 0 with hc | hc
    · rw [hc, norm_zero]
      exact hr
    let w : Circle := ⟨(starRingEnd ℂ) c / ‖c‖, by
      simp [Submonoid.unitSphere, hc]⟩
    have hwc : ((w : ℂ) * c).re = ‖c‖ := by
      have h : (w : ℂ) * c = ‖c‖ := by
        simp only [w, div_mul_eq_mul_div, Complex.conj_mul', pow_two]
        field_simp [norm_ne_zero_iff.2 hc]
      rw [h, Complex.ofReal_re]
    calc ‖c‖ = φ t ((w : ℂ) • z).re := by rw [apply_smul_re, hwc]
      _ ≤ |φ t ((w : ℂ) • z).re| := le_abs_self _
      _ ≤ ‖((w : ℂ) • z).re‖ := (hφ _ _ (norm_nonneg _)).1 le_rfl t
      _ ≤ r := (norm_circle_smul_re_le w z).trans hz
  · rw [apply_smul_re]
    calc |((w : ℂ) * ⟨φ t z.re, φ t z.im⟩).re| ≤ ‖(w : ℂ) * ⟨φ t z.re, φ t z.im⟩‖ :=
          Complex.abs_re_le_norm _
      _ = ‖(⟨φ t z.re, φ t z.im⟩ : ℂ)‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
      _ ≤ r := h t

end TauCeti.Complexification
