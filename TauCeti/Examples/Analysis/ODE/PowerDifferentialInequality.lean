/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Gronwall.Power

/-!
# Checks for the differential inequality `y' ≤ C yⁿ⁺¹`

These checks exercise `TauCeti.pow_le_div_one_sub_of_deriv_le_mul_pow` and the blow-up rates
`TauCeti.inv_le_pow_of_deriv_le_mul_pow_of_not_bddAbove` and
`TauCeti.rpow_one_sub_le_of_deriv_le_mul_rpow_of_not_bddAbove` in the forms in which energy
methods for the Navier–Stokes and Euler equations integrate them, and show that for `C > 0` the
constants of the quadratic case `n = 1` are optimal. Throughout, `y'` is a right derivative of `y`.

* **An a priori bound for an `Hˢ` energy.** Let `y ≥ 0` be continuous on `[0, t]` with `y' ≤ C y²`
  on `(0, t)`. If `C t y 0 < 1`, then `y t ≤ y 0 / (1 - C t y 0)`
  (`TauCeti.PowerDifferentialInequalityExample.le_div_one_sub_of_deriv_le_mul_sq`). With
  `y = ‖u‖_{Hˢ}`, `C > 0` and `y 0 > 0`, this gives `y t ≤ 2 y 0` for every
  `t ≤ 1 / (2 C y 0)` such that these hypotheses hold on `[0, t]`.
* **Leray's blow-up rate.** Let the enstrophy `y = ‖∇u‖₂²` be continuous on `[t, T)` with
  `y' ≤ C ν⁻³ y³` on `(t, T)`, and unbounded on `[t, T)`. Then `ν³ / (2 C (T - t)) ≤ y t ²`
  (`div_le_sq_of_deriv_le_div_mul_pow_three_of_not_bddAbove`), so that for `C > 0` and `ν > 0`
  one has `‖∇u(t)‖₂ ≥ c ν^{3/4} (T - t)^{-1/4}`. If `y` is continuous on `[0, T)` with
  `y' ≤ C ν⁻³ y³` on `(0, T)`, and unbounded on `[0, T)`, then `ν³ / (2 C y 0 ²) ≤ T`
  (`div_le_of_deriv_le_div_mul_pow_three_of_not_bddAbove`).
* **Sharpness for `n = 1` and `C > 0`.** For `C ≠ 0` the function `z t = (C (T - t))⁻¹` solves
  `z' = C z²` on `(-∞, T)`
  (`TauCeti.PowerDifferentialInequalityExample.hasDerivAt_riccatiBlowUp`) and satisfies
  `z b = z a / (1 - C (b - a) z a)` for `a ≤ b < T`
  (`TauCeti.PowerDifferentialInequalityExample.riccatiBlowUp_eq_div_one_sub`). For `C > 0` it is
  positive on `(-∞, T)` and unbounded on every `[t, T)` with `t < T`
  (`TauCeti.PowerDifferentialInequalityExample.not_bddAbove_riccatiBlowUp`), so it attains both
  quadratic bounds `z b ≤ z a / (1 - C (b - a) z a)` and `(C (T - t))⁻¹ ≤ z t` with equality, the
  second by its formula (`TauCeti.PowerDifferentialInequalityExample.riccatiBlowUp_def`).
-/

public section

open Set

namespace TauCeti.PowerDifferentialInequalityExample

variable {y y' : ℝ → ℝ} {C : ℝ}

/-- The a priori bound for an energy with `y' ≤ C y²`: if a nonnegative `y`, continuous on
`[0, t]`, has a right derivative `y' ≤ C y²` on `(0, t)` and `C t y 0 < 1`, then
`y t ≤ y 0 / (1 - C t y 0)`. -/
theorem le_div_one_sub_of_deriv_le_mul_sq {t : ℝ} (ht : 0 ≤ t)
    (hy : ContinuousOn y (Icc 0 t)) (hnonneg : ∀ s ∈ Icc 0 t, 0 ≤ y s)
    (hy' : ∀ s ∈ Ioo 0 t, HasDerivWithinAt y (y' s) (Ici s) s)
    (hle : ∀ s ∈ Ioo 0 t, y' s ≤ C * y s ^ 2) (hlt : C * t * y 0 < 1) :
    y t ≤ y 0 / (1 - C * t * y 0) := by
  simpa using pow_le_div_one_sub_of_deriv_le_mul_pow (n := 1) ht hy hnonneg hy' hle
    (by simpa using hlt)

/-- **Leray's blow-up rate for the enstrophy.** If a nonnegative `y`, continuous on `[t, T)`, has
a right derivative `y' ≤ C ν⁻³ y³` on `(t, T)` and is unbounded on `[t, T)`, then
`ν³ / (2 C (T - t)) ≤ y t ²`. -/
theorem div_le_sq_of_deriv_le_div_mul_pow_three_of_not_bddAbove {ν t T : ℝ}
    (hy : ContinuousOn y (Ico t T)) (hnonneg : ∀ s ∈ Ico t T, 0 ≤ y s)
    (hy' : ∀ s ∈ Ioo t T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hle : ∀ s ∈ Ioo t T, y' s ≤ C / ν ^ 3 * y s ^ 3) (hunb : ¬BddAbove (y '' Ico t T)) :
    ν ^ 3 / (2 * C * (T - t)) ≤ y t ^ 2 := by
  have hden : 2 * (C / ν ^ 3) * (T - t) = 2 * C * (T - t) / ν ^ 3 := by ring
  simpa [hden, inv_div] using
    inv_le_pow_of_deriv_le_mul_pow_of_not_bddAbove (n := 2) hy hnonneg hy' hle hunb

/-- **Leray's lower bound on the blow-up time.** If a nonnegative `y`, continuous on `[0, T)`, has
a right derivative `y' ≤ C ν⁻³ y³` on `(0, T)` and is unbounded on `[0, T)`, then
`ν³ / (2 C y 0 ²) ≤ T`. -/
theorem div_le_of_deriv_le_div_mul_pow_three_of_not_bddAbove {ν T : ℝ}
    (hy : ContinuousOn y (Ico 0 T)) (hnonneg : ∀ s ∈ Ico 0 T, 0 ≤ y s)
    (hy' : ∀ s ∈ Ioo 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hle : ∀ s ∈ Ioo 0 T, y' s ≤ C / ν ^ 3 * y s ^ 3) (hunb : ¬BddAbove (y '' Ico 0 T)) :
    ν ^ 3 / (2 * C * y 0 ^ 2) ≤ T := by
  have hT : 0 < T := nonempty_Ico.1 (nonempty_of_not_bddAbove hunb).of_image
  have hle' : ∀ s ∈ Ioo 0 T, y' s ≤ C / ν ^ 3 * y s ^ (3 : ℝ) := by simpa using hle
  have hy0 := pos_of_deriv_le_mul_rpow_of_not_bddAbove (by norm_num) hy hnonneg hy' hle' hunb
    (left_mem_Ico.2 hT)
  have h := rpow_one_sub_le_of_deriv_le_mul_rpow_of_not_bddAbove (by norm_num) hy hnonneg hy'
    hle' hunb
  have hexp : (1 : ℝ) - 3 = -2 := by norm_num
  have hcoef : ((3 : ℝ) - 1) * (C / ν ^ 3) * (T - 0) = T * (2 * (C / ν ^ 3)) := by ring
  rw [hexp, Real.rpow_neg hy0.le, Real.rpow_ofNat, hcoef] at h
  -- The left side of `h` is positive, so the coefficient `2 C ν⁻³` is too.
  have hK : 0 < 2 * (C / ν ^ 3) :=
    pos_of_mul_pos_right ((inv_pos.2 (pow_pos hy0 2)).trans_le h) hT.le
  calc ν ^ 3 / (2 * C * y 0 ^ 2) = (y 0 ^ 2)⁻¹ / (2 * (C / ν ^ 3)) := by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        ring
    _ ≤ T := (div_le_iff₀ hK).2 h

/-- The explicit solution `(C (T - t))⁻¹` of the Riccati equation `z' = C z²`, which blows up at
time `T` when `C > 0`. -/
noncomputable def riccatiBlowUp (C T t : ℝ) : ℝ :=
  (C * (T - t))⁻¹

/-- The explicit formula for `riccatiBlowUp`. -/
theorem riccatiBlowUp_def (C T t : ℝ) : riccatiBlowUp C T t = (C * (T - t))⁻¹ :=
  (rfl)

/-- For `C ≠ 0` the function `riccatiBlowUp C T` solves `z' = C z²` before the time `T`. -/
theorem hasDerivAt_riccatiBlowUp {T t : ℝ} (hC : C ≠ 0) (ht : t < T) :
    HasDerivAt (riccatiBlowUp C T) (C * riccatiBlowUp C T t ^ 2) t := by
  have hne : C * (T - t) ≠ 0 := mul_ne_zero hC (sub_ne_zero.2 ht.ne')
  have h := (((hasDerivAt_id' t).const_sub T).const_mul C).inv hne
  unfold riccatiBlowUp
  convert h using 1
  field_simp

/-- For `C ≠ 0` and `a ≤ b < T`, the values of `riccatiBlowUp C T` at `a` and `b` satisfy
`z b = z a / (1 - C (b - a) z a)`. For `C > 0` this is equality in the bound before blow-up. -/
theorem riccatiBlowUp_eq_div_one_sub {T a b : ℝ} (hC : C ≠ 0) (hb : b < T) (hab : a ≤ b) :
    riccatiBlowUp C T b = riccatiBlowUp C T a / (1 - C * (b - a) * riccatiBlowUp C T a) := by
  have h1 : T - b ≠ 0 := sub_ne_zero.2 hb.ne'
  have h2 : T - a ≠ 0 := sub_ne_zero.2 (hab.trans_lt hb).ne'
  have h3 : 1 - C * (b - a) * (C * (T - a))⁻¹ = (T - b) / (T - a) := by
    field_simp
    ring
  rw [riccatiBlowUp_def, riccatiBlowUp_def, h3]
  field_simp

/-- For `C > 0` the function `riccatiBlowUp C T` is unbounded on every `[t, T)` with `t < T`. -/
theorem not_bddAbove_riccatiBlowUp {T t : ℝ} (hC : 0 < C) (ht : t < T) :
    ¬BddAbove (riccatiBlowUp C T '' Ico t T) := by
  have hcomp : riccatiBlowUp C T = (·⁻¹) ∘ (C * ·) ∘ (T - ·) := funext (riccatiBlowUp_def C T)
  have himage : riccatiBlowUp C T '' Ioo t T = Ioi (C * (T - t))⁻¹ := by
    rw [hcomp, image_comp, image_comp, image_const_sub_Ioo, image_mul_left_Ioo hC,
      image_inv_eq_inv, sub_self, mul_zero, inv_Ioo_0_left (mul_pos hC (sub_pos.2 ht))]
  exact fun h ↦ not_bddAbove_Ioi _ (himage ▸ h.mono (image_mono Ioo_subset_Ico_self))

end TauCeti.PowerDifferentialInequalityExample
