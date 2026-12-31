/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Data.Fintype.Lattice

/-!
# Norm bounds for quotients in a normed division ring

In a division ring `x / p * p` is `x` when `p ≠ 0` and `0` when `p = 0`, since `x / 0 = 0`. Hence
neither multiplying back nor clearing `x` with it enlarges the norm, whatever `p` is:

* `TauCeti.norm_div_mul_norm_le`: `‖x / p‖ * ‖p‖ ≤ ‖x‖`;
* `TauCeti.norm_sub_div_mul_self_le`: `‖x - x / p * p‖ ≤ ‖x‖`.

A nonzero factor moves across a norm bound: `‖x * r‖ * a ≤ ‖y‖ ↔ ‖x‖ * a ≤ ‖y / r‖` for `r ≠ 0`
(`TauCeti.norm_mul_mul_le_iff_mul_le_norm_div`). If both `q u` and `q / u` lie in the open unit
ball, then so does `q` (`TauCeti.norm_lt_one_of_norm_mul_lt_one_of_norm_div_lt_one`).

When `T₁` and `T₂` are added to the numerator and denominator of `A₁ / A₂`, the change of the
quotient is bounded in terms of `‖T₁ - T₂‖` and `‖A₁ - A₂‖`
(`TauCeti.norm_add_div_add_sub_div_le`).

A nonzero vector over a normed division ring, indexed by a finite type, has a nonzero coordinate
which divides all the others with quotients in the closed unit ball
(`TauCeti.exists_ne_zero_and_forall_norm_div_le_one`).

## Attribution

`TauCeti.norm_mul_mul_le_iff_mul_le_norm_div` is adapted from `New.norm_map_mul_le_iff_le_div` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the elements are images under a ring homomorphism
`ι`; here they are elements of the normed division ring itself, and the source's statement is the
case `x = ι V`, `r = ι ρ`.
-/

public section

namespace TauCeti

variable {K : Type*} [NormedDivisionRing K]

/-- Multiplying a quotient back by its divisor does not enlarge the norm: `‖x / p‖ * ‖p‖ ≤ ‖x‖`,
with equality for `p ≠ 0` and left side `0` for `p = 0`. -/
theorem norm_div_mul_norm_le (x p : K) : ‖x / p‖ * ‖p‖ ≤ ‖x‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [← norm_mul, div_mul_cancel₀ _ hp]

/-- Clearing `x` with the quotient by any `p` does not enlarge it: `‖x - x / p * p‖ ≤ ‖x‖`, the
left side being `0` for `p ≠ 0` and `‖x‖` for `p = 0`. -/
theorem norm_sub_div_mul_self_le (x p : K) : ‖x - x / p * p‖ ≤ ‖x‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp [div_mul_cancel₀ _ hp]

/-- A nonzero factor `r` moves across a norm bound: `‖x * r‖ * a ≤ ‖y‖` exactly when
`‖x‖ * a ≤ ‖y / r‖`. -/
theorem norm_mul_mul_le_iff_mul_le_norm_div {x y r : K} {a : ℝ} (hr : r ≠ 0) :
    ‖x * r‖ * a ≤ ‖y‖ ↔ ‖x‖ * a ≤ ‖y / r‖ := by
  rw [norm_mul, norm_div, le_div_iff₀ (norm_pos_iff.2 hr), mul_right_comm]

/-- If `u ≠ 0` and both `q u` and `q / u` have norm less than one, then so does `q`: the annulus
`‖q‖ < ‖u‖ < ‖q‖⁻¹` is empty unless `‖q‖ < 1`. -/
theorem norm_lt_one_of_norm_mul_lt_one_of_norm_div_lt_one {q u : K} (hu : u ≠ 0)
    (h : ‖q * u‖ < 1) (h' : ‖q / u‖ < 1) : ‖q‖ < 1 := by
  have e : ‖q‖ ^ 2 = ‖q * u‖ * ‖q / u‖ := by
    rw [norm_mul, norm_div]
    field_simp [norm_ne_zero_iff.mpr hu]
  exact (sq_lt_one_iff₀ (norm_nonneg q)).mp
    (e ▸ (mul_le_of_le_one_right (norm_nonneg _) h'.le).trans_lt h)

/-- The change of a quotient `A₁ / A₂` when `T₁` and `T₂` are added to numerator and denominator is
controlled by the differences `T₁ - T₂` and `A₁ - A₂`. -/
theorem norm_add_div_add_sub_div_le {A₁ A₂ T₁ T₂ : K} (hA : A₂ ≠ 0) (hS : A₂ + T₂ ≠ 0) :
    ‖(A₁ + T₁) / (A₂ + T₂) - A₁ / A₂‖ ≤
      ‖T₁ - T₂‖ / ‖A₂ + T₂‖ + ‖T₂‖ * ‖A₁ - A₂‖ / (‖A₂‖ * ‖A₂ + T₂‖) := by
  have h : (A₁ + T₁) / (A₂ + T₂) - A₁ / A₂ =
      (T₁ - T₂) / (A₂ + T₂) - (A₁ - A₂) / A₂ * T₂ / (A₂ + T₂) := by
    rw [← sub_div, sub_div A₁, div_self hA, sub_one_mul, sub_sub_sub_cancel_right,
      eq_div_iff hS, sub_mul, div_mul_cancel₀ _ hS, mul_add, div_mul_cancel₀ _ hA,
      add_sub_add_left_eq_sub]
  rw [h]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_div, norm_div, norm_mul, norm_div, div_mul_eq_mul_div, div_div, mul_comm ‖T₂‖]

/-- Every nonzero vector `v` with finitely many coordinates has a nonzero coordinate `v k` such that
all quotients `v i / v k` have norm at most `1`, namely one of largest norm. -/
theorem exists_ne_zero_and_forall_norm_div_le_one {ι : Type*} [Finite ι] {v : ι → K} (hv : v ≠ 0) :
    ∃ k, v k ≠ 0 ∧ ∀ i, ‖v i / v k‖ ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun i ↦ ‖v i‖
  have hpos : 0 < ‖v k‖ := (norm_pos_iff.mpr hi₀).trans_le (hk i₀)
  exact ⟨k, norm_pos_iff.mp hpos, fun i ↦ by rw [norm_div]; exact div_le_one_of_le₀ (hk i) hpos.le⟩

end TauCeti
