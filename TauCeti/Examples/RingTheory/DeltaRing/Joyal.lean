/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Joyal

/-!
# Checks for the Joyal operations

Values at `p = 2` of the Joyal operations `δₙ` (`TauCeti.DeltaRing.joyalDelta`) on integers. They
hold in every `δ`-ring for the prime `2`, so in particular in `ℤ` and in `ℤ_(2)`, and are computed
in `ℤ`, where the Frobenius lift is the identity, from the identities
`x = ∑_{i ≤ n} 2ⁱ (δᵢ x) ^ 2 ^ (n - i)`:

* `δ₂ 3 = -24`, whereas `δ (δ 3) = -6`: the identity is `3 = 3⁴ + 2 (-3)² + 4 δ₂ 3`;
* `δ₂ 2 = -4`, whereas `δ (δ 2) = -1`: the identity is `2 = 2⁴ + 2 (-1)² + 4 δ₂ 2`;
* `δ₃ 2 = -40`: the identity is `2 = 2⁸ + 2 (-1)⁴ + 4 (-4)² + 8 δ₃ 2`.

So the higher Joyal operations are not the iterates of `δ`.
-/

public section

namespace TauCeti.Examples.DeltaRingJoyal

open DeltaRing

/-- `δ₂ 3 = -24` in `ℤ`, for `p = 2`. -/
theorem joyalDelta_two_int_three : joyalDelta 2 2 (3 : ℤ) = -24 := by
  have h := iterate_frobenius_eq_sum (p := 2) 2 (3 : ℤ)
  simp [Finset.sum_range_succ, delta_int] at h
  omega

/-- `δ₂ 2 = -4` in `ℤ`, for `p = 2`. -/
theorem joyalDelta_two_int_two : joyalDelta 2 2 (2 : ℤ) = -4 := by
  have h := iterate_frobenius_eq_sum (p := 2) 2 (2 : ℤ)
  simp [Finset.sum_range_succ, delta_int] at h
  omega

/-- `δ₃ 2 = -40` in `ℤ`, for `p = 2`. -/
theorem joyalDelta_three_int_two : joyalDelta 2 3 (2 : ℤ) = -40 := by
  have h := iterate_frobenius_eq_sum (p := 2) 3 (2 : ℤ)
  simp [Finset.sum_range_succ, delta_int, joyalDelta_two_int_two] at h
  omega

variable {A : Type*} [CommRing A] [DeltaRing 2 A]

/-- `δ₂ 3 = -24` in every `δ`-ring for `p = 2`. -/
example : joyalDelta 2 2 (3 : A) = -24 := by
  simpa [joyalDelta_two_int_three] using
    ((isDeltaMap_intCastRingHom (p := 2) (A := A)).map_joyalDelta 2 3).symm

/-- `δ (δ 3) = -6` in every `δ`-ring for `p = 2`. -/
example : (delta 2)^[2] (3 : A) = -6 := by
  have h₁ := delta_intCast (p := 2) (A := A) 3
  have h₂ := delta_intCast (p := 2) (A := A) (-3)
  norm_num at h₁ h₂
  simp [h₁, h₂]

/-- `δ 2 = -1`, `δ (δ 2) = -1` and `δ₂ 2 = -4` in every `δ`-ring for `p = 2`. -/
example : delta 2 (2 : A) = -1 ∧ (delta 2)^[2] (2 : A) = -1 ∧ joyalDelta 2 2 (2 : A) = -4 := by
  have h₁ := delta_intCast (p := 2) (A := A) 2
  have h₂ := delta_intCast (p := 2) (A := A) (-1)
  norm_num at h₁ h₂
  refine ⟨h₁, by simp [h₁, h₂], ?_⟩
  simpa [joyalDelta_two_int_two] using
    ((isDeltaMap_intCastRingHom (p := 2) (A := A)).map_joyalDelta 2 2).symm

/-- `δ₃ 2 = -40` in every `δ`-ring for `p = 2`. -/
example : joyalDelta 2 3 (2 : A) = -40 := by
  simpa [joyalDelta_three_int_two] using
    ((isDeltaMap_intCastRingHom (p := 2) (A := A)).map_joyalDelta 3 2).symm

/-- In `ℤ`, for `p = 2`, the operation `δ₂` is not the iterate `δ ∘ δ`. -/
example : (joyalDelta 2 2 : ℤ → ℤ) ≠ (delta 2)^[2] := fun h ↦ by
  have h₃ := congrFun h 3
  rw [joyalDelta_two_int_three] at h₃
  norm_num [delta_int] at h₃

end TauCeti.Examples.DeltaRingJoyal
