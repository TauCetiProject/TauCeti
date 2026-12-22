/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
# Arithmetic functions supported at one index

For `m ≠ 0`, `ArithmeticFunction.single m c` is the arithmetic function with value `c` at `m` and
`0` elsewhere. As arithmetic functions vanish at `0`, `single 0 c` is `0`. For `m ≠ 0`, Dirichlet
convolution with `single m c` moves the values of an arithmetic function `F` to the multiples of
`m` and multiplies them by `c`: `(single m c * F)(m k) = c F(k)`, and `single m c * F` vanishes
off the multiples of `m`.

## Main definitions

* `ArithmeticFunction.single`: for `m ≠ 0`, the arithmetic function with value `c` at `m` and `0`
  elsewhere; `single 0 c = 0`.

## Main results

* `ArithmeticFunction.single_apply_self`, `ArithmeticFunction.single_apply_of_ne`,
  `ArithmeticFunction.single_zero_left`: the values of `single m c`, and `single 0 c = 0`.
* `ArithmeticFunction.single_zero_right`, `ArithmeticFunction.single_one_one`: `single m 0 = 0`,
  and `single 1 1` is the unit `1` of Dirichlet convolution.
* `ArithmeticFunction.single_mul_apply`: `(single m c * F)(n)` is `c F(n / m)` if `m ∣ n` and `0`
  otherwise.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 2, for the ring of arithmetic
  functions.
-/

public section

namespace ArithmeticFunction

variable {R : Type*}

section Zero

variable [Zero R]

/-- For `m ≠ 0`, the arithmetic function with value `c` at `m` and `0` elsewhere. As arithmetic
functions vanish at `0`, `single 0 c` is `0`. -/
def single (m : ℕ) (c : R) : ArithmeticFunction R where
  toFun n := if n = 0 then 0 else (Pi.single m c : ℕ → R) n
  map_zero' := rfl

/-- The value of `single m c` at `n` is that of `Pi.single m c`, except at `n = 0`, where it
is `0`. -/
theorem single_apply (m : ℕ) (c : R) (n : ℕ) :
    single m c n = if n = 0 then 0 else (Pi.single m c : ℕ → R) n := by
  rw [single, coe_mk]

/-- The value of `single m c` at `m ≠ 0` is `c`. -/
@[simp]
theorem single_apply_self {m : ℕ} (hm : m ≠ 0) (c : R) : single m c m = c := by
  simp [single_apply, hm]

/-- The value of `single m c` off `m` is `0`. -/
@[simp]
theorem single_apply_of_ne {m n : ℕ} (h : n ≠ m) (c : R) : single m c n = 0 := by
  simp [single_apply, Pi.single_eq_of_ne h]

/-- `single 0 c` is `0`: its only possible nonzero value would be at `0`. -/
@[simp]
theorem single_zero_left (c : R) : single 0 c = 0 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [single_apply_of_ne hn, zero_apply]

/-- `single m 0` is `0`. -/
@[simp]
theorem single_zero_right (m : ℕ) : single m (0 : R) = 0 := by
  ext n
  simp [single_apply]

/-- `single 1 1` is the unit `1` of Dirichlet convolution. -/
@[simp]
theorem single_one_one [One R] : single 1 (1 : R) = 1 := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · rw [single_apply_self one_ne_zero, one_one]
  · rw [single_apply_of_ne hn, one_apply_ne hn]

/-- `single m c` is nonzero for `m ≠ 0` and `c ≠ 0`. -/
theorem single_ne_zero {m : ℕ} (hm : m ≠ 0) {c : R} (hc : c ≠ 0) : single m c ≠ 0 :=
  fun h ↦ hc (by rw [← single_apply_self hm c, h, zero_apply])

/-- `single m c` is supported on `{m}`. -/
theorem support_single_subset (m : ℕ) (c : R) : Function.support (single m c) ⊆ {m} :=
  fun _ hn ↦ by_contra fun h ↦ hn (single_apply_of_ne h c)

end Zero

/-- The value of `single m c * F` at `n` is `c F(n / m)` if `m ∣ n` and `0` otherwise: for
`m ≠ 0`, convolution with `single m c` moves the values of `F` to the multiples of `m`, multiplied
by `c`. -/
theorem single_mul_apply [Semiring R] (m : ℕ) (c : R) (F : ArithmeticFunction R) (n : ℕ) :
    (single m c * F) n = if m ∣ n then c * F (n / m) else 0 := by
  rw [ArithmeticFunction.mul_apply]
  split_ifs with h
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hn h
    rw [Finset.sum_eq_single (m, n / m), single_apply_self hm]
    · rintro ⟨a, b⟩ hab hne
      rw [Nat.mem_divisorsAntidiagonal] at hab
      refine mul_eq_zero_of_left (single_apply_of_ne (fun ha ↦ hne ?_) c) _
      dsimp only at ha hab
      subst ha
      rw [← hab.1, Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero hm)]
    · exact fun hmn ↦ absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' h, hn⟩) hmn
  · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ mul_eq_zero_of_left (single_apply_of_ne ?_ c) _
    rintro rfl
    exact h ⟨b, (Nat.mem_divisorsAntidiagonal.mp hab).1.symm⟩

end ArithmeticFunction
