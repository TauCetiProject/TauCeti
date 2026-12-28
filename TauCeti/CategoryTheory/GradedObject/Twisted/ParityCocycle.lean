/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity

/-!
# The scalars of a braiding on two objects of odd degree

For an element `s` of a monoid, `TauCeti.GradedObject.oddScalar s n m` is `s` if the natural numbers
`n` and `m` are both odd, and `1` otherwise. In a monoid with a distributive negation, if
`s ^ 2 = -1`, then these scalars and the 3-cocycle `(-1) ^ (n * m * k)` satisfy the first hexagon
equation of an abelian 3-cocycle (`TauCeti.GradedObject.oddScalar_hexagon`), in the form of
`TauCeti.GradedObject.AbelianCocycle.hexagon_forward`. The degrees are natural numbers, so that the
equation applies to a category whose objects have a degree in `ℕ`, such as the Temperley–Lieb
category. The scalar `s` is an element of the monoid and not of its group of units; if `s ^ 2 = -1`,
then it is invertible, with inverse `-s`.

## Main declarations

* `TauCeti.GradedObject.oddScalar`: the scalar, with its values `oddScalar_of_even_left`,
  `oddScalar_of_even_right` and `oddScalar_of_odd`.
* `TauCeti.GradedObject.oddScalar_hexagon`: the hexagon equation.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4, for abelian
  3-cocycles.
-/

public section

namespace TauCeti.GradedObject

variable {R : Type*}

section One

variable [One R]

/-- The scalar `s` for `n` and `m` odd, and `1` otherwise. -/
def oddScalar (s : R) (n m : ℕ) : R := if Even n ∨ Even m then 1 else s

/-- The defining equation of `oddScalar`. -/
theorem oddScalar_def (s : R) (n m : ℕ) :
    oddScalar s n m = if Even n ∨ Even m then 1 else s := (rfl)

/-- The scalar is symmetric in the two degrees. -/
theorem oddScalar_comm (s : R) (n m : ℕ) : oddScalar s n m = oddScalar s m n := by
  simp only [oddScalar_def, or_comm]

/-- The scalar depends only on the parities of the two degrees. -/
theorem oddScalar_congr (s : R) {n n' m m' : ℕ} (hn : Even n ↔ Even n') (hm : Even m ↔ Even m') :
    oddScalar s n m = oddScalar s n' m' := by
  simp only [oddScalar_def, hn, hm]

@[simp]
theorem oddScalar_of_even_left (s : R) {n : ℕ} (hn : Even n) (m : ℕ) : oddScalar s n m = 1 := by
  rw [oddScalar_def, ite_eq_left (.inl hn)]

@[simp]
theorem oddScalar_of_even_right (s : R) (n : ℕ) {m : ℕ} (hm : Even m) : oddScalar s n m = 1 := by
  rw [oddScalar_def, ite_eq_left (.inr hm)]

@[simp]
theorem oddScalar_of_odd (s : R) {n m : ℕ} (hn : Odd n) (hm : Odd m) : oddScalar s n m = s := by
  rw [oddScalar_def, ite_eq_right (by simp [hn, hm])]

@[simp]
theorem oddScalar_one (n m : ℕ) : oddScalar (1 : R) n m = 1 := by
  rw [oddScalar_def, ite_self]

end One

/-- The scalar is multiplicative in `s`. -/
theorem oddScalar_mul [MulOneClass R] (s t : R) (n m : ℕ) :
    oddScalar (s * t) n m = oddScalar s n m * oddScalar t n m := by
  simp only [oddScalar_def]
  split_ifs <;> simp

/-- **The hexagon equation**: for `s ^ 2 = -1`, the scalars `oddScalar s` and the 3-cocycle
`(-1) ^ (n * m * k)` satisfy the first hexagon equation of an abelian 3-cocycle. -/
theorem oddScalar_hexagon [Monoid R] [HasDistribNeg R] {s : R} (hs : s ^ 2 = -1) (n m k : ℕ) :
    (-1) ^ (n * m * k) * oddScalar s n (m + k) * (-1) ^ (m * k * n) =
      oddScalar s n m * (-1) ^ (m * n * k) * oddScalar s n k := by
  have hs' : s * s = -1 := by rw [← sq, hs]
  simp only [neg_one_pow_eq_ite, oddScalar_def, Nat.even_mul, Nat.even_add]
  by_cases hn : Even n <;> by_cases hm : Even m <;> by_cases hk : Even k <;> simp [hn, hm, hk, hs']

end TauCeti.GradedObject
