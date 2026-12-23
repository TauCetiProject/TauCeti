/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula

/-!
# The Hilbert symbol `(-1, 3 - x²)` on Iskovskikh's surface

Iskovskikh's surface is the smooth proper model of the affine surface
`y² + z² = (3 - x²)(x² - 2)` over `ℚ`. Its points have local points everywhere but no rational
point. This file computes the local values of the Hilbert symbol `(-1, 3 - x²)` at the points of
the affine equation: the value is `1` over `ℝ` and over `ℚ_p` for odd `p`, and `-1` over `ℚ_2`.
Hilbert's product formula then shows that the equation has no solution in `ℚ`.

## Main results

* `TauCeti.hilbertSymbol_eq_of_hilbertSymbol_mul_eq_one`: if `(a, b c) = 1`, then
  `(a, b) = (a, c)`, over every field.
* `TauCeti.hilbertSymbol_neg_one_three_sub_sq_real`: `(-1, 3 - x²) = 1` over `ℝ`.
* `TauCeti.hilbertSymbol_neg_one_three_sub_sq_of_ne_two`: `(-1, 3 - x²) = 1` over `ℚ_p` for an
  odd prime `p`.
* `TauCeti.hilbertSymbol_neg_one_three_sub_sq_padicTwo`: `(-1, 3 - x²) = -1` over `ℚ_2`.
* `TauCeti.sq_add_sq_ne_three_sub_sq_mul_sq_sub_two`: `y² + z² = (3 - x²)(x² - 2)` has no
  solution in `ℚ`.
-/

public section

namespace TauCeti

section Field

variable {K : Type*} [Field K]

/-- If the Hilbert symbol `(a, b c)` is `1`, then the Hilbert symbols `(a, b)` and `(a, c)` are
equal. -/
theorem hilbertSymbol_eq_of_hilbertSymbol_mul_eq_one {a b c : Kˣ}
    (h : hilbertSymbol a (b * c) = 1) : hilbertSymbol a b = hilbertSymbol a c := by
  have key : ∀ {b c : Kˣ}, hilbertSymbol a (b * c) = 1 → hilbertSymbol a b = 1 →
      hilbertSymbol a c = 1 := by
    intro b c hbc hb
    rw [hilbertSymbol_eq_one_iff_exists_unit_norm_eq] at hbc hb ⊢
    obtain ⟨u, hu⟩ := hbc
    obtain ⟨v, hv⟩ := hb
    refine ⟨v⁻¹ * u, ?_⟩
    have hvb : ((v⁻¹ : (QuadraticAlgebra K (a : K) 0)ˣ) : QuadraticAlgebra K (a : K) 0).norm *
        b = 1 := by
      rw [← hv, ← map_mul, Units.inv_mul, map_one]
    rw [Units.val_mul, map_mul, hu, Units.val_mul]
    linear_combination (c : K) * hvb
  rcases Int.units_eq_one_or (hilbertSymbol a b) with hb | hb
  · rw [hb, key h hb]
  rcases Int.units_eq_one_or (hilbertSymbol a c) with hc | hc
  · rw [mul_comm] at h
    exact absurd (key h hc) (by simp [hb])
  · rw [hb, hc]

/-- If the product `a b` of two units is a sum of two squares `y² + z²`, then the Hilbert symbols
`(-1, a)` and `(-1, b)` are equal. -/
theorem hilbertSymbol_neg_one_eq_of_sq_add_sq_eq_mul {a b : Kˣ} {y z : K}
    (h : y ^ 2 + z ^ 2 = a * b) : hilbertSymbol (-1) a = hilbertSymbol (-1) b :=
  hilbertSymbol_eq_of_hilbertSymbol_mul_eq_one <| (hilbertSymbol_eq_one_iff _ _).2
    ⟨y, z, by rw [Units.val_mul, ← h, Units.val_neg, Units.val_one]; ring⟩

end Field

/-- **The real value.** If `x, y, z ∈ ℝ` satisfy `y² + z² = (3 - x²)(x² - 2)` and `c` is a unit
with value `3 - x²`, then the Hilbert symbol `(-1, c)` over `ℝ` is `1`. -/
theorem hilbertSymbol_neg_one_three_sub_sq_real {x y z : ℝ} {c : ℝˣ} (hc : (c : ℝ) = 3 - x ^ 2)
    (h : y ^ 2 + z ^ 2 = (3 - x ^ 2) * (x ^ 2 - 2)) : hilbertSymbol (-1) c = 1 := by
  rw [hilbertSymbol_real_eq_one_iff]
  right
  rcases lt_or_gt_of_ne c.ne_zero with hn | hpos
  · rw [hc] at hn
    nlinarith [sq_nonneg y, sq_nonneg z, mul_pos (neg_pos.2 hn) (by linarith : 0 < x ^ 2 - 2)]
  · exact hpos

variable {p : ℕ} [Fact p.Prime]

/-- For an odd prime `p`, the Hilbert symbol over `ℚ_p` of `-1` and a unit `d` whose value is a
unit `v` of `ℤ_p` is `1`. -/
theorem Padic.hilbertSymbol_neg_one_eq_one_of_isUnit (hp : p ≠ 2) {v : ℤ_[p]} (hv : IsUnit v)
    {d : ℚ_[p]ˣ} (hd : (d : ℚ_[p]) = v) : hilbertSymbol (-1) d = 1 := by
  rw [Padic.hilbertSymbol_formula_of_ne_two hp (α := 0) (β := 0) (u := -1) (v := hv.unit)
    (by simp) (by simp [hd])]
  simp

/-- If `‖x‖ > 1` in `ℚ_p` and `c` is a unit with value `3 - x²`, then there is `t ∈ ℤ_p`
divisible by `p` such that `3 t² - 1` is a unit of `ℤ_p`, and a unit `d` with value `3 t² - 1`
such that the Hilbert symbols `(-1, c)` and `(-1, d)` are equal. -/
theorem exists_dvd_and_hilbertSymbol_neg_one_eq_of_one_lt_norm {x : ℚ_[p]} {c : ℚ_[p]ˣ}
    (hx : 1 < ‖x‖) (hc : (c : ℚ_[p]) = 3 - x ^ 2) :
    ∃ t : ℤ_[p], (p : ℤ_[p]) ∣ t ∧ IsUnit (3 * t ^ 2 - 1) ∧
      ∃ d : ℚ_[p]ˣ, (d : ℚ_[p]) = 3 * t ^ 2 - 1 ∧ hilbertSymbol (-1) c = hilbertSymbol (-1) d := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hxi : ‖x⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hx
  obtain ⟨t, htx⟩ : ∃ t : ℤ_[p], (t : ℚ_[p]) = x⁻¹ := ⟨⟨x⁻¹, hxi.le⟩, by simp⟩
  have ht : (p : ℤ_[p]) ∣ t :=
    (PadicInt.norm_lt_one_iff_dvd t).1 (by rwa [PadicInt.norm_def, htx])
  have hu : IsUnit (3 * t ^ 2 - 1) := by
    rw [(by ring : 3 * t ^ 2 - 1 = -(1 + -(3 * t ^ 2)))]
    exact (PadicInt.isUnit_one_add_of_dvd (dvd_neg.2 ((dvd_pow ht two_ne_zero).mul_left 3))).neg
  have hv : ((3 * t ^ 2 - 1 : ℤ_[p]) : ℚ_[p]) = 3 * (t : ℚ_[p]) ^ 2 - 1 := by norm_cast
  let d : ℚ_[p]ˣ := Units.mk0 _ (PadicInt.coe_ne_zero.2 hu.ne_zero)
  have hx2 : (3 * x⁻¹ ^ 2 - 1) * x ^ 2 = 3 - x ^ 2 := by
    rw [sub_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0]
    ring
  have hcd : c = d * Units.mk0 x hx0 ^ 2 := by
    ext
    simp only [d, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [hv, htx, hx2, hc]
  exact ⟨t, ht, hu, d, by rw [Units.val_mk0, hv], by rw [hcd, hilbertSymbol_mul_sq_right]⟩

/-- **The value at an odd prime.** Let `p` be an odd prime. If `x, y, z ∈ ℚ_p` satisfy
`y² + z² = (3 - x²)(x² - 2)` and `c` is a unit with value `3 - x²`, then the Hilbert symbol
`(-1, c)` over `ℚ_p` is `1`. -/
theorem hilbertSymbol_neg_one_three_sub_sq_of_ne_two (hp : p ≠ 2) {x y z : ℚ_[p]} {c : ℚ_[p]ˣ}
    (hc : (c : ℚ_[p]) = 3 - x ^ 2) (h : y ^ 2 + z ^ 2 = (3 - x ^ 2) * (x ^ 2 - 2)) :
    hilbertSymbol (-1) c = 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · obtain ⟨r, rfl⟩ : ∃ r : ℤ_[p], (r : ℚ_[p]) = x := ⟨⟨x, hx⟩, by simp⟩
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := 3 - r ^ 2) (b := r ^ 2 - 2) (by ring)
      with hu | hu
    · exact Padic.hilbertSymbol_neg_one_eq_one_of_isUnit hp hu (by rw [hc]; norm_cast)
    · rw [hilbertSymbol_neg_one_eq_of_sq_add_sq_eq_mul
        (b := Units.mk0 _ (PadicInt.coe_ne_zero.2 hu.ne_zero))
        (by rw [Units.val_mk0, hc, h]; norm_cast)]
      exact Padic.hilbertSymbol_neg_one_eq_one_of_isUnit hp hu (Units.val_mk0 _)
  · obtain ⟨t, -, hu, d, hd, hcd⟩ := exists_dvd_and_hilbertSymbol_neg_one_eq_of_one_lt_norm hx hc
    rw [hcd]
    exact Padic.hilbertSymbol_neg_one_eq_one_of_isUnit hp hu (by rw [hd]; norm_cast)

/-- In `ℤ_2`, every element `-1 + 4 w` is a unit. -/
theorem PadicInt.isUnit_neg_one_add_four_mul (w : ℤ_[2]) : IsUnit (-1 + 4 * w) := by
  rw [(by push_cast; ring : (-1 + 4 * w : ℤ_[2]) = -(1 + (2 : ℕ) * (2 * -w)))]
  exact (PadicInt.isUnit_one_add_of_dvd (dvd_mul_right _ _)).neg

/-- Over `ℚ_2`, the Hilbert symbol of `-1` and a unit `d` with value `-1 + 4 w` for some
`w ∈ ℤ_2` is `-1`. -/
theorem hilbertSymbol_neg_one_padicTwo_of_eq_neg_one_add_four_mul {w : ℤ_[2]} {d : ℚ_[2]ˣ}
    (hd : (d : ℚ_[2]) = ((-1 + 4 * w : ℤ_[2]) : ℚ_[2])) : hilbertSymbol (-1) d = -1 := by
  have hu := PadicInt.isUnit_neg_one_add_four_mul w
  have he : serreEps (-1) = 1 := by
    rw [serreEps_eq_one_iff, Units.val_neg, Units.val_one, map_neg, map_one]
    decide
  have hev : serreEps hu.unit = 1 := by
    rw [serreEps_eq_one_iff, IsUnit.unit_spec]
    simp only [map_add, map_neg, map_one, map_mul, map_ofNat]
    generalize PadicInt.toZModPow 3 w = r
    revert r
    decide
  rw [hilbertSymbol_padicTwo (α := 0) (β := 0) (u := -1) (v := hu.unit) (by simp)
    (by simp [hd]), he, hev]
  simp

/-- **The value at `2`.** If `x, y, z ∈ ℚ_2` satisfy `y² + z² = (3 - x²)(x² - 2)` and `c` is a
unit with value `3 - x²`, then the Hilbert symbol `(-1, c)` over `ℚ_2` is `-1`. -/
theorem hilbertSymbol_neg_one_three_sub_sq_padicTwo {x y z : ℚ_[2]} {c : ℚ_[2]ˣ}
    (hc : (c : ℚ_[2]) = 3 - x ^ 2) (h : y ^ 2 + z ^ 2 = (3 - x ^ 2) * (x ^ 2 - 2)) :
    hilbertSymbol (-1) c = -1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · obtain ⟨r, rfl⟩ : ∃ r : ℤ_[2], (r : ℚ_[2]) = x := ⟨⟨x, hx⟩, by simp⟩
    obtain ⟨n, hn, hr⟩ := PadicInt.exists_mem_range r
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hr
    obtain ⟨s, hs⟩ := hr
    interval_cases n
    · refine hilbertSymbol_neg_one_padicTwo_of_eq_neg_one_add_four_mul (w := 1 - s ^ 2) ?_
      have hr : r = 2 * s := by simpa using hs
      rw [(by rw [hr]; ring : (-1 + 4 * (1 - s ^ 2) : ℤ_[2]) = 3 - r ^ 2), hc]
      norm_cast
    · have hr : r = 1 + 2 * s := by simpa [sub_eq_iff_eq_add'] using hs
      have hb : ((-1 + 4 * (s + s ^ 2) : ℤ_[2]) : ℚ_[2]) = (r : ℚ_[2]) ^ 2 - 2 := by
        rw [(by rw [hr]; ring : (-1 + 4 * (s + s ^ 2) : ℤ_[2]) = r ^ 2 - 2)]
        norm_cast
      rw [hilbertSymbol_neg_one_eq_of_sq_add_sq_eq_mul (b := Units.mk0 _
        (PadicInt.coe_ne_zero.2 (PadicInt.isUnit_neg_one_add_four_mul _).ne_zero))
        (by rw [Units.val_mk0, hc, h, hb])]
      exact hilbertSymbol_neg_one_padicTwo_of_eq_neg_one_add_four_mul (Units.val_mk0 _)
  · obtain ⟨t, ⟨s, rfl⟩, -, d, hd, hcd⟩ :=
      exists_dvd_and_hilbertSymbol_neg_one_eq_of_one_lt_norm hx hc
    rw [hcd]
    refine hilbertSymbol_neg_one_padicTwo_of_eq_neg_one_add_four_mul (w := 3 * s ^ 2) ?_
    rw [(by push_cast; ring : (-1 + 4 * (3 * s ^ 2) : ℤ_[2]) = 3 * ((2 : ℕ) * s) ^ 2 - 1), hd]
    norm_cast

/-- **No rational point.** The equation `y² + z² = (3 - x²)(x² - 2)` has no solution
`x, y, z ∈ ℚ`. -/
theorem sq_add_sq_ne_three_sub_sq_mul_sq_sub_two (x y z : ℚ) :
    y ^ 2 + z ^ 2 ≠ (3 - x ^ 2) * (x ^ 2 - 2) := by
  intro h
  have hx : (3 : ℚ) - x ^ 2 ≠ 0 := fun h0 ↦ by
    have h3 : IsSquare (3 : ℚ) := ⟨x, by linear_combination h0⟩
    norm_num at h3
  have hf := finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one (-1) (Units.mk0 _ hx)
  rw [finprod_eq_single _ ⟨2, Nat.prime_two⟩ fun ℓ hℓ ↦ ?_] at hf
  · rw [(Units.ext (by simp) : Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (-1) = -1),
      hilbertSymbol_neg_one_three_sub_sq_padicTwo (x := x) (y := y) (z := z) (by simp)
        (by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[2]) h),
      (Units.ext (by simp) : Units.map (algebraMap ℚ ℝ).toMonoidHom (-1) = -1),
      hilbertSymbol_neg_one_three_sub_sq_real (x := x) (y := y) (z := z) (by simp)
        (by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h)] at hf
    simp at hf
  · have hℓ2 : (ℓ : ℕ) ≠ 2 := fun h2 ↦ hℓ (Subtype.ext h2)
    rw [(Units.ext (by simp) : Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (-1) = -1)]
    exact hilbertSymbol_neg_one_three_sub_sq_of_ne_two hℓ2 (x := x) (y := y) (z := z) (by simp)
      (by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[ℓ]) h)

end TauCeti
