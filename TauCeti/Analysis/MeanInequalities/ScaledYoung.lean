/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scaled Young inequality

If `a ^ 2 ≤ D * P` and `b ^ 2 ≤ N * Q` with `D, P ≥ 0` and `η > 0`, then
`B * a * b ≤ η * P + (B ^ 2 * (D + 1) * N / (2 * η)) * Q`. This is the division-free AM–GM
inequality `two_mul_le_add_of_sq_le_mul` applied to the two nonnegative summands `η * P` and
`B ^ 2 * (D + 1) * N * Q / η`.
-/

public section

namespace TauCeti

/-- A scaled Young inequality with Cauchy–Schwarz inputs: if `D ≥ 0`, `P ≥ 0`, `η > 0`,
`a² ≤ D P`, and `b² ≤ N Q`, then
`B a b ≤ η P + (B² (D + 1) N / (2η)) Q`. -/
theorem scaled_mul_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b D N P Q η B : K} (hD : 0 ≤ D) (hη : 0 < η) (hP : 0 ≤ P)
    (ha : a ^ 2 ≤ D * P) (hb : b ^ 2 ≤ N * Q) :
    B * a * b ≤ η * P + (B ^ 2 * (D + 1) * N / (2 * η)) * Q := by
  have hNQ : 0 ≤ N * Q := (sq_nonneg b).trans hb
  have hsq : (B * a * b) ^ 2 ≤ (η * P) * (B ^ 2 * (D + 1) * N * Q / η) := by
    calc (B * a * b) ^ 2 = B ^ 2 * (a ^ 2 * b ^ 2) := by ring
      _ ≤ B ^ 2 * ((D * P) * (N * Q)) := by
          gcongr
      _ ≤ B ^ 2 * (((D + 1) * P) * (N * Q)) := by
          gcongr
          linarith
      _ = (η * P) * (B ^ 2 * (D + 1) * N * Q / η) := by
          field_simp [hη.ne']
  have hA0 : 0 ≤ η * P := mul_nonneg hη.le hP
  have hB0 : 0 ≤ B ^ 2 * (D + 1) * N * Q / η := by
    have hD1 : 0 ≤ D + 1 := by linarith
    have hnum : 0 ≤ B ^ 2 * (D + 1) * N * Q := by
      simpa only [mul_assoc] using mul_nonneg (mul_nonneg (sq_nonneg B) hD1) hNQ
    exact div_nonneg hnum hη.le
  have h2 := two_mul_le_add_of_sq_le_mul hA0 hB0 hsq
  have hBterm : B ^ 2 * (D + 1) * N * Q / η =
      2 * ((B ^ 2 * (D + 1) * N / (2 * η)) * Q) := by
    field_simp [hη.ne']
  rw [hBterm] at h2
  linarith

end TauCeti
