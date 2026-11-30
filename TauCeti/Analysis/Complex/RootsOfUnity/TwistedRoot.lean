/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The solutions of `z ^ n = (−1) ^ c`

For `n ≠ 0` and `c ∈ {0, 1}` the `n` complex solutions of `z ^ n = (−1) ^ c` are the twisted
roots `e^{πic/n} ζ^j`, `j ∈ [0, n)`, for the primitive root `ζ = e^{2πi/n}`: the twist factor
`e^{πic/n}` is one solution, and multiplying it by the `n`-th roots of unity gives all of them.
For `c = 0` these are the `n`-th roots of unity, and for `c = 1` the `n`-th roots of `−1`.

## Main definitions

* `TauCeti.twistedRoot n c j`: the `j`-th solution `e^{πi(c + 2j)/n}` of `z^n = (−1)^c`.

## Main statements

* `TauCeti.exp_pi_mul_I_mul_div_pow`: `e^{πic/n}` solves `z^n = (−1)^c`.
* `TauCeti.twistedRoot_pow`, `TauCeti.twistedRoot_injective`, `TauCeti.range_twistedRoot`: the
  `twistedRoot n c j` are the `n` distinct solutions of `z^n = (−1)^c`.
* `TauCeti.pow_val_add_one_mul_twist`, `TauCeti.pow_val_sub_one_mul_twist`: twisted periodicity,
  `z^{i ± 1}` on `Fin n` with the sign `(−1)^c` at the seam is `z^{±1} z^i` when `z^n = (−1)^c`.
-/

public section

open Complex Real

namespace TauCeti

/-- The twist factor `e^{πic/n}` solves `z^n = (−1)^c`. -/
theorem exp_pi_mul_I_mul_div_pow (c : ℕ) {n : ℕ} (hn : n ≠ 0) :
    exp (π * I * c / n) ^ n = (-1) ^ c := by
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), mul_comm,
    Complex.exp_natCast_mul, exp_pi_mul_I]

/-- A solution of `z^n = (−1)^c` with `n ≠ 0` is nonzero. -/
theorem ne_zero_of_pow_eq_neg_one_pow {R : Type*} [Ring R] [Nontrivial R] {n c : ℕ} {z : R}
    (hn : n ≠ 0) (hz : z ^ n = (-1) ^ c) : z ≠ 0 :=
  ne_zero_pow hn (hz ▸ neg_one_pow_ne_zero c)

/-- Raising `z` to the index `i + 1` of `Fin n`, multiplied by the twist sign, multiplies
`z^i` by `z` when `z^n = (−1)^c`. -/
theorem pow_val_add_one_mul_twist {R : Type*} [Ring R] {n c : ℕ} [NeZero n] {z : R}
    (hz : z ^ n = (-1) ^ c) (i : Fin n) :
    (if (i : ℕ) + 1 = n then (-1) ^ c else 1) * z ^ ((i + 1 : Fin n) : ℕ) = z * z ^ (i : ℕ) := by
  have hv := Fin.val_add i 1
  rw [Fin.val_one', Nat.add_mod_mod] at hv
  split_ifs with h
  · rw [hv, h, Nat.mod_self, pow_zero, mul_one, ← pow_succ', ← hz]
    exact congrArg (z ^ ·) h.symm
  · rw [hv, Nat.mod_eq_of_lt (lt_of_le_of_ne i.isLt h), one_mul, pow_succ']

/-- Lowering the index `i` of `Fin n` by one, multiplied by the twist sign at `i = 0`, multiplies
`z^i` by `z⁻¹` when `z^n = (−1)^c`. -/
theorem pow_val_sub_one_mul_twist {K : Type*} [Field K] {n c : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = (-1) ^ c) (i : Fin n) :
    (if (i : ℕ) = 0 then (-1) ^ c else 1) * z ^ ((i - 1 : Fin n) : ℕ) = z⁻¹ * z ^ (i : ℕ) := by
  have hz0 := ne_zero_of_pow_eq_neg_one_pow (NeZero.ne n) hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [Fin.coe_sub_one]
  by_cases h : i = 0
  · -- `i - 1` wraps around to the last index `m`, and `z^m (−1)^c = z⁻¹` since `z^{m+1} = (−1)^c`
    subst h
    have hsq : ((-1 : K) ^ c) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [Fin.val_zero, ite_true, pow_zero, mul_one]
    exact eq_inv_of_mul_eq_one_left (by linear_combination (-1 : K) ^ c * hz + hsq)
  · -- otherwise `z^i = z z^{i-1}`
    have hi : (i : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 h
    rw [ite_eq_right hi, ite_eq_right h, one_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hz0, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi)]

/-- The `j`-th solution `e^{πic/n} ζ^j`, `ζ = e^{2πi/n}`, of `z^n = (−1)^c`. -/
noncomputable def twistedRoot (n : ℕ) (c : Fin 2) (j : Fin n) : ℂ :=
  exp (π * I * (c : ℕ) / n) * exp (2 * π * I / n) ^ (j : ℕ)

theorem twistedRoot_def (n : ℕ) (c : Fin 2) (j : Fin n) :
    twistedRoot n c j = exp (π * I * (c : ℕ) / n) * exp (2 * π * I / n) ^ (j : ℕ) :=
  (rfl)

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
@[simp]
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

end TauCeti
