/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# The solutions of `z ^ n = (−1) ^ c`

For `n ≠ 0` and `c ∈ {0, 1}` the `n` complex solutions of `z ^ n = (−1) ^ c` are the twisted
roots `e^{πic/n} ζ^j`, `j ∈ [0, n)`, for the primitive root `ζ = e^{2πi/n}`: the twist factor
`e^{πic/n}` is one solution, and multiplying it by the `n`-th roots of unity gives all of them.
For `c = 0` these are the `n`-th roots of unity, and for `c = 1` the `n`-th roots of `−1`.

## Main definitions

* `TauCeti.twistedRoot n c j`: the `j`-th solution `e^{πi(c + 2j)/n}` of `z^n = (−1)^c`.

## Main statements

* `TauCeti.twistedRoot_eq_exp`: `twistedRoot n c j = e^{iθ}` for the real angle `θ = π(2j + c)/n`.
* `TauCeti.exp_pi_mul_I_mul_div_pow`: `e^{πic/n}` solves `z^n = (−1)^c`.
* `TauCeti.twistedRoot_pow`, `TauCeti.twistedRoot_injective`, `TauCeti.range_twistedRoot`: the
  `twistedRoot n c j` are the `n` distinct solutions of `z^n = (−1)^c`.
* `TauCeti.sum_twistedRoot_pow_mul_inv_pow`: the twisted characters are orthogonal,
  `∑_j z(j)^u z(j)^{−v} = n [u = v]` for `u, v ∈ [0, n)`.
-/

public section

open Complex Real

namespace TauCeti

/-- The twist factor `e^{πic/n}` solves `z^n = (−1)^c`. -/
theorem exp_pi_mul_I_mul_div_pow (c : ℕ) {n : ℕ} (hn : n ≠ 0) :
    exp (π * I * c / n) ^ n = (-1) ^ c := by
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), mul_comm,
    Complex.exp_natCast_mul, exp_pi_mul_I]

/-- The `j`-th solution `e^{πic/n} ζ^j`, `ζ = e^{2πi/n}`, of `z^n = (−1)^c`. -/
noncomputable def twistedRoot (n : ℕ) (c : Fin 2) (j : Fin n) : ℂ :=
  exp (π * I * (c : ℕ) / n) * exp (2 * π * I / n) ^ (j : ℕ)

theorem twistedRoot_def (n : ℕ) (c : Fin 2) (j : Fin n) :
    twistedRoot n c j = exp (π * I * (c : ℕ) / n) * exp (2 * π * I / n) ^ (j : ℕ) :=
  (rfl)

/-- The `j`-th twisted root is `e^{iθ}` for the angle `θ = π(2j + c)/n`. -/
theorem twistedRoot_eq_exp (n : ℕ) (c : Fin 2) (j : Fin n) :
    twistedRoot n c j = exp ((π * (2 * (j : ℕ) + (c : ℕ)) / n : ℝ) * I) := by
  rw [twistedRoot_def, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **`twistedRoot n c j` solves `z^n = (−1)^c`.** -/
@[simp]
theorem twistedRoot_pow {n : ℕ} (c : Fin 2) (j : Fin n) :
    twistedRoot n c j ^ n = (-1) ^ (c : ℕ) := by
  have hn := j.pos.ne'
  rw [twistedRoot_def, mul_pow, exp_pi_mul_I_mul_div_pow _ hn, pow_right_comm,
    (isPrimitiveRoot_exp n hn).pow_eq_one, one_pow, mul_one]

/-- The twisted roots are nonzero. -/
@[simp]
theorem twistedRoot_ne_zero (n : ℕ) (c : Fin 2) (j : Fin n) : twistedRoot n c j ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (exp_ne_zero _))

/-- The twisted root of `z^1 = (−1)^c` is `(−1)^c`. -/
theorem twistedRoot_one_left (c : Fin 2) (j : Fin 1) : twistedRoot 1 c j = (-1) ^ (c : ℕ) := by
  rw [← pow_one (twistedRoot 1 c j), twistedRoot_pow]

/-- Without twist, `twistedRoot n 0 j = ζ^j` is the `j`-th power of the primitive root
`ζ = e^{2πi/n}`. -/
theorem twistedRoot_zero_middle (n : ℕ) (j : Fin n) :
    twistedRoot n 0 j = exp (2 * π * I / n) ^ (j : ℕ) := by
  simp [twistedRoot_def]

/-- **The `n` twisted roots are distinct.** -/
theorem twistedRoot_injective {n : ℕ} (c : Fin 2) :
    Function.Injective (twistedRoot n c) := by
  intro i j h
  rw [twistedRoot_def, twistedRoot_def] at h
  exact Fin.ext ((isPrimitiveRoot_exp n i.pos.ne').pow_inj i.isLt j.isLt
    (mul_left_cancel₀ (exp_ne_zero _) h))

/-- **The twisted roots are all the solutions of `z^n = (−1)^c`.** -/
theorem range_twistedRoot {n : ℕ} [NeZero n] (c : Fin 2) :
    Set.range (twistedRoot n c) = {z | z ^ n = (-1) ^ (c : ℕ)} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 (twistedRoot_pow c)) fun z hz => ?_
  have hr := exp_pi_mul_I_mul_div_pow (c : ℕ) (NeZero.ne n)
  obtain ⟨i, hi, h⟩ := (isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one
    (ξ := z / exp (π * I * (c : ℕ) / n))
    (by rw [div_pow, Set.mem_ofPred.1 hz, hr, div_self (pow_ne_zero _ (by norm_num))])
  exact ⟨⟨i, hi⟩, by rw [twistedRoot_def, h, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]⟩

/-- **The twisted characters are orthogonal.** For `u, v ∈ [0, n)`, the sum over the `n` twisted
roots `z^n = (−1)^c` of `z^u z^{−v}` is `n` if `u = v` and `0` otherwise. -/
theorem sum_twistedRoot_pow_mul_inv_pow {n : ℕ} (c : Fin 2) (u v : Fin n) :
    ∑ j : Fin n, twistedRoot n c j ^ (u : ℕ) * (twistedRoot n c j ^ (v : ℕ))⁻¹ =
      if u = v then (n : ℂ) else 0 := by
  have hn : n ≠ 0 := u.pos.ne'
  have hζ := isPrimitiveRoot_exp n hn
  -- The twist factors out, leaving the character sum of `ζ ^ (u - v)`.
  have hterm (j : Fin n) : twistedRoot n c j ^ (u : ℕ) * (twistedRoot n c j ^ (v : ℕ))⁻¹ =
      exp (π * I * (c : ℕ) / n) ^ (u : ℕ) * (exp (π * I * (c : ℕ) / n) ^ (v : ℕ))⁻¹ *
        (exp (2 * π * I / n) ^ ((u : ℤ) - v)) ^ (j : ℕ) := by
    rw [zpow_sub₀ (hζ.ne_zero hn), zpow_natCast, zpow_natCast, twistedRoot_def]
    simp only [mul_pow, div_pow, mul_inv, ← pow_mul]
    ring
  have hdvd : (n : ℤ) ∣ (u : ℤ) - v ↔ u = v :=
    ⟨fun h ↦ Fin.ext ((Nat.modEq_iff_dvd.2 h).symm.eq_of_lt_of_lt u.isLt v.isLt),
      fun h ↦ by simp [h]⟩
  simp_rw [hterm, ← Finset.mul_sum, hζ.sum_zpow_pow_eq, hdvd]
  split_ifs with huv
  · simp [huv]
  · exact mul_zero _

end TauCeti
