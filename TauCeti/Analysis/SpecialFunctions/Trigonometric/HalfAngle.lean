/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The half-angle quantities `1 - cos θ`, `1 + cos θ` and their quotient

The quantity `1 - cos θ = 2 sin² (θ/2)` is positive for `θ ∈ (0, 2π)`, and
`1 + cos θ = 2 cos² (θ/2)` is positive for `θ ∈ (-π, π)`. Their quotient
`(1 - cos θ)/(1 + cos θ) = tan² (θ/2)` maps `(0, π)` bijectively onto `(0, ∞)`. This is the
substitution that turns integrals over a half-line into integrals over `(0, π)`.

## Main declarations

* `TauCeti.cos_half_sq`, `TauCeti.sin_half_sq`: the half-angle identities
  `cos² (θ/2) = (1 + cos θ)/2` and `sin² (θ/2) = (1 - cos θ)/2`.
* `Complex.cos_half_sq`, `Complex.sin_half_sq`, `Complex.cosh_half_sq`, `Complex.sinh_half_sq`:
  the same identities for a complex angle, and `cosh² (z/2) = (cosh z + 1)/2` and
  `sinh² (z/2) = (cosh z - 1)/2`.
* `TauCeti.sqrt_two_sub_two_mul_cos`: for `θ ∈ [0, 2π]`, the unit circle chord has length
  `√(2 - 2 cos θ) = 2 sin (θ/2)`.
* `TauCeti.one_sub_cos_pos`, `TauCeti.one_add_cos_pos`: positivity of `1 ∓ cos θ`.
* `TauCeti.injOn_one_sub_cos_div_one_add_cos`: `θ ↦ (1 - cos θ)/(1 + cos θ)` is injective on
  `[0, π)`.
* `TauCeti.image_one_sub_cos_div_one_add_cos_Ioo`: it maps `(0, π)` onto `(0, ∞)`.
* `TauCeti.sqrt_one_sub_sin_div_sqrt_one_add_sin`: where `cos θ ≥ 0`,
  `√(1 - sin θ) / √(1 + sin θ) = cos θ / (1 + sin θ)`.
-/

public section

open Real Set

namespace TauCeti

/-- The half-angle identity `cos² (θ/2) = (1 + cos θ) / 2`. -/
theorem cos_half_sq (θ : ℝ) : cos (θ / 2) ^ 2 = (1 + cos θ) / 2 := by
  rw [cos_sq, show 2 * (θ / 2) = θ by ring]
  ring

/-- The half-angle identity `sin² (θ/2) = (1 - cos θ) / 2`. -/
theorem sin_half_sq (θ : ℝ) : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by
  rw [sin_sq, cos_half_sq]
  ring

/-- The chord of the unit circle over the angle `θ ∈ [0, 2π]` has length
`√(2 - 2 cos θ) = 2 sin (θ/2)`. -/
theorem sqrt_two_sub_two_mul_cos {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 2 * π) :
    √(2 - 2 * cos θ) = 2 * sin (θ / 2) := by
  rw [sin_half_eq_sqrt h₀ h₁, show 2 - 2 * cos θ = 2 ^ 2 * ((1 - cos θ) / 2) by ring,
    sqrt_mul (by positivity), sqrt_sq zero_le_two]

/-- For `θ ∈ (0, 2π)`, `1 - cos θ` is positive. -/
theorem one_sub_cos_pos {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 2 * π) : 0 < 1 - cos θ :=
  sub_pos.2 <| (cos_le_one θ).lt_of_ne fun h ↦
    h₀.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h₁).1 h)

/-- For `θ ∈ (-π, π)`, `1 + cos θ` is positive. -/
theorem one_add_cos_pos {θ : ℝ} (h₀ : -π < θ) (h₁ : θ < π) : 0 < 1 + cos θ := by
  simpa [cos_add_pi] using one_sub_cos_pos (θ := θ + π) (by linarith) (by linarith)

/-- The map `θ ↦ (1 - cos θ)/(1 + cos θ)` is injective on `[0, π)`. -/
theorem injOn_one_sub_cos_div_one_add_cos :
    InjOn (fun θ ↦ (1 - cos θ) / (1 + cos θ)) (Ico 0 π) := by
  intro s hs t ht hst
  have hs' := one_add_cos_pos (by linarith [hs.1, pi_pos]) hs.2
  have ht' := one_add_cos_pos (by linarith [ht.1, pi_pos]) ht.2
  rw [div_eq_div_iff hs'.ne' ht'.ne'] at hst
  exact injOn_cos (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) (by linarith)

/-- The map `θ ↦ (1 - cos θ)/(1 + cos θ)` sends `(0, π)` onto `(0, ∞)`. -/
theorem image_one_sub_cos_div_one_add_cos_Ioo :
    (fun θ ↦ (1 - cos θ) / (1 + cos θ)) '' Ioo 0 π = Ioi 0 := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact div_pos (one_sub_cos_pos hθ.1 (by linarith [hθ.2, pi_pos]))
      (one_add_cos_pos (by linarith [hθ.1, pi_pos]) hθ.2)
  · -- The preimage is `θ = arccos ((1 - u)/(1 + u))`.
    have hu : 0 < u := hu
    have hy₁ : (1 - u) / (1 + u) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hy₂ : -1 < (1 - u) / (1 + u) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    refine ⟨arccos ((1 - u) / (1 + u)), ⟨arccos_pos.2 hy₁, arccos_lt_pi.2 hy₂⟩, ?_⟩
    have : 1 + u ≠ 0 := by linarith
    simp only
    rw [cos_arccos hy₂.le hy₁.le]
    field_simp
    ring

/-- Where `cos θ ≥ 0`, `√(1 - sin θ) / √(1 + sin θ) = cos θ / (1 + sin θ)`. At `sin θ = -1`
both sides are `0`. -/
theorem sqrt_one_sub_sin_div_sqrt_one_add_sin {θ : ℝ} (hc0 : 0 ≤ cos θ) :
    √(1 - sin θ) / √(1 + sin θ) = cos θ / (1 + sin θ) := by
  rcases (neg_one_le_sin θ).eq_or_lt with hs | hs
  · rw [← hs]
    norm_num
  -- `cos θ = √(1 - sin θ) * √(1 + sin θ)`, as `(1 - sin θ) (1 + sin θ) = cos² θ`
  have hc : cos θ = √(1 - sin θ) * √(1 + sin θ) := by
    rw [← sqrt_mul (by linarith [sin_le_one θ]), show (1 - sin θ) * (1 + sin θ) = cos θ ^ 2 by
      nlinarith [sin_sq_add_cos_sq θ], sqrt_sq hc0]
  have hpos : 0 < 1 + sin θ := by linarith
  rw [hc, div_eq_div_iff (sqrt_pos.2 hpos).ne' hpos.ne', mul_assoc, mul_self_sqrt hpos.le]

end TauCeti

namespace Complex

/-- The half-angle identity `cos² (θ/2) = (1 + cos θ) / 2` for complex `θ`. -/
theorem cos_half_sq (θ : ℂ) : cos (θ / 2) ^ 2 = (1 + cos θ) / 2 := by
  have h := cos_two_mul (θ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linear_combination -h / 2

/-- The half-angle identity `sin² (θ/2) = (1 - cos θ) / 2` for complex `θ`. -/
theorem sin_half_sq (θ : ℂ) : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by
  linear_combination sin_sq_add_cos_sq (θ / 2) - cos_half_sq θ

/-- The half-argument identity `cosh² (z/2) = (cosh z + 1) / 2` for complex `z`. -/
theorem cosh_half_sq (z : ℂ) : cosh (z / 2) ^ 2 = (cosh z + 1) / 2 := by
  have h := cosh_two_mul (z / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linear_combination (cosh_sq_sub_sinh_sq (z / 2) - h) / 2

/-- The half-argument identity `sinh² (z/2) = (cosh z - 1) / 2` for complex `z`. -/
theorem sinh_half_sq (z : ℂ) : sinh (z / 2) ^ 2 = (cosh z - 1) / 2 := by
  linear_combination cosh_half_sq z - cosh_sq_sub_sinh_sq (z / 2)

end Complex
