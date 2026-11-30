/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Powers of transvections and commuting powers in `M₂`

The `m`-th power of the elementary transvection `transvection i j c` is `transvection i j (m * c)`.
In `M₂(R)`, the transvections `transvection 0 1 a = [[1, a], [0, 1]]` and
`transvection 1 0 b = [[1, 0], [b, 1]]` commute exactly when `a * b = 0`. Over a ring of
characteristic `p` without zero divisors, such as `𝔽_p`, this shows that the `m`-th powers of
`[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` commute exactly when `p ∣ m`, so the power commutator
identity `[x^m, y^m] = 1` fails in `GL₂(𝔽_p)` for every `m` prime to `p`.

## Main results

* `Matrix.transvection_pow`: `transvection i j c ^ m = transvection i j (m * c)`.
* `Matrix.commute_transvection_fin_two_iff`: `transvection 0 1 a` and `transvection 1 0 b`
  commute exactly when `a * b = 0`.
* `Matrix.commute_transvection_pow_fin_two_iff_dvd`: over a ring of characteristic `p` without
  zero divisors, the `m`-th powers of `transvection 0 1 1` and `transvection 1 0 1` commute
  exactly when `p ∣ m`.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), where the identity `[x^m, y^m] = 1` for finite linear groups is used.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The `m`-th power of a transvection is the transvection with `m` times the coefficient. -/
@[simp]
theorem transvection_pow {i j : n} (h : i ≠ j) (c : R) (m : ℕ) :
    transvection i j c ^ m = transvection i j ((m : R) * c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, transvection_mul_transvection_same i j h, Nat.cast_succ, add_one_mul]

/-- In `M₂(R)`, the transvections `[[1, a], [0, 1]]` and `[[1, 0], [b, 1]]` commute exactly when
`a * b = 0`. -/
theorem commute_transvection_fin_two_iff (a b : R) :
    Commute (transvection (0 : Fin 2) 1 a) (transvection 1 0 b) ↔ a * b = 0 := by
  rw [commute_iff_eq]
  constructor
  · intro h
    simpa [transvection, add_mul, mul_add] using congrFun (congrFun h 0) 0
  · intro h
    simp [transvection, add_mul, mul_add, mul_comm b a, h]
    abel

/-- **The power commutator identity fails in `GL₂(𝔽_p)` for exponents prime to `p`**: over a
ring of characteristic `p` without zero divisors, the `m`-th powers of `[[1, 1], [0, 1]]` and
`[[1, 0], [1, 1]]` commute exactly when `p ∣ m`. -/
theorem commute_transvection_pow_fin_two_iff_dvd [NoZeroDivisors R] (p : ℕ) [CharP R p]
    (m : ℕ) :
    Commute (transvection (0 : Fin 2) 1 (1 : R) ^ m) (transvection 1 0 1 ^ m) ↔ p ∣ m := by
  rw [transvection_pow zero_ne_one, transvection_pow one_ne_zero, mul_one,
    commute_transvection_fin_two_iff, mul_self_eq_zero, CharP.cast_eq_zero_iff R p]

end Matrix
