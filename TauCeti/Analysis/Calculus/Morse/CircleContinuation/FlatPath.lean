/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Flat paths and their double-speed concatenation

Let `ρ : ℝ → ℝ` be `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`. The path `t ↦ r₀ + c ρ t` is flat
at its ends: it equals `r₀` for `t ≤ 1/3` and `r₀ + c` for `t ≥ 2/3`. The concatenation of
`r₀ + c ρ` and `r₀ + c + c ρ`, run at double speed on `[0, 1/2]` and `[1/2, 1]`, equals `r₀`
for `t ≤ 1/6` and `r₀ + 2 c` for `t ≥ 5/6`, and is `C^n` when `ρ` is, since near `t = 1/2` both
pieces equal `r₀ + c`.

## Main results

* `TauCeti.add_mul_eq_self_of_le`, `TauCeti.add_mul_eq_add_of_ge`: the ends of `r₀ + c ρ`.
* `TauCeti.ite_add_mul_comp_two_mul_eq_self_of_le`,
  `TauCeti.ite_add_mul_comp_two_mul_eq_add_of_ge`: the ends of the concatenation.
* `ContDiff.ite_add_mul_comp_two_mul`: the concatenation is as smooth as `ρ`.
-/

public section

variable {ρ : ℝ → ℝ}

namespace TauCeti

/-- The path `r₀ + c ρ` is `r₀` for `t ≤ 1/3`. -/
theorem add_mul_eq_self_of_le (h0 : ∀ t ≤ 1 / 3, ρ t = 0) (r₀ c : ℝ) :
    ∀ t ≤ 1 / 3, r₀ + c * ρ t = r₀ := fun t ht ↦ by
  rw [h0 t ht, mul_zero, add_zero]

/-- The path `r₀ + c ρ` is `r₀ + c` for `t ≥ 2/3`. -/
theorem add_mul_eq_add_of_ge (h1 : ∀ t, 2 / 3 ≤ t → ρ t = 1) (r₀ c : ℝ) :
    ∀ t ≥ 2 / 3, r₀ + c * ρ t = r₀ + c := fun t ht ↦ by
  rw [h1 t ht, mul_one]

/-- The concatenation of the paths `r₀ + c ρ` and `r₀ + c + c ρ`, run at double speed on
`[0, 1/2]` and `[1/2, 1]`, is `r₀` for `t ≤ 1/6`. -/
theorem ite_add_mul_comp_two_mul_eq_self_of_le (h0 : ∀ t ≤ 1 / 3, ρ t = 0) (r₀ c : ℝ) :
    ∀ t ≤ 1 / 6,
      (if t ≤ 1 / 2 then r₀ + c * ρ (2 * t) else r₀ + c + c * ρ (2 * t - 1)) = r₀ :=
  fun t ht ↦ by
    rw [ite_eq_left (by linarith : t ≤ 1 / 2), add_mul_eq_self_of_le h0 r₀ c _ (by linarith)]

/-- The concatenation of the paths `r₀ + c ρ` and `r₀ + c + c ρ`, run at double speed on
`[0, 1/2]` and `[1/2, 1]`, is `r₀ + 2 c` for `t ≥ 5/6`. -/
theorem ite_add_mul_comp_two_mul_eq_add_of_ge (h1 : ∀ t, 2 / 3 ≤ t → ρ t = 1) (r₀ c : ℝ) :
    ∀ t ≥ 5 / 6,
      (if t ≤ 1 / 2 then r₀ + c * ρ (2 * t) else r₀ + c + c * ρ (2 * t - 1)) = r₀ + 2 * c :=
  fun t ht ↦ by
    rw [ite_eq_right (by linarith [ht.le] : ¬t ≤ 1 / 2),
      add_mul_eq_add_of_ge h1 (r₀ + c) c _ (by linarith [ht.le])]
    ring

end TauCeti

/-- **Concatenating two flat paths is `C^n`.** Let `ρ` be `C^n`, `0` for `t ≤ 1/3` and `1` for
`t ≥ 2/3`. The concatenation of the paths `r₀ + c ρ` and `r₀ + c + c ρ`, run at double speed on
`[0, 1/2]` and `[1/2, 1]`, is `C^n`: near `t = 1/2` both pieces equal `r₀ + c`. For `n = 0`
this says the concatenation of continuous such paths is continuous. -/
theorem ContDiff.ite_add_mul_comp_two_mul {n : WithTop ℕ∞} (hρ : ContDiff ℝ n ρ)
    (h0 : ∀ t ≤ 1 / 3, ρ t = 0) (h1 : ∀ t, 2 / 3 ≤ t → ρ t = 1) (r₀ c : ℝ) :
    ContDiff ℝ n fun t : ℝ ↦
      if t ≤ 1 / 2 then r₀ + c * ρ (2 * t) else r₀ + c + c * ρ (2 * t - 1) := by
  -- The concatenation is `r₀ + c (ρ (2 t) + ρ (2 t - 1))`: one of the two terms is constant on
  -- each half.
  have h : (fun t : ℝ ↦ if t ≤ 1 / 2 then r₀ + c * ρ (2 * t) else r₀ + c + c * ρ (2 * t - 1)) =
      fun t ↦ r₀ + c * (ρ (2 * t) + ρ (2 * t - 1)) := by
    funext t
    split_ifs with ht
    · rw [h0 (2 * t - 1) (by linarith), add_zero]
    · rw [h1 (2 * t) (by linarith)]
      ring
  rw [h]
  fun_prop
