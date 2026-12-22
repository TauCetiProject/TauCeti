/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Powers of transvections and commuting opposite transvections

The `m`-th power of the elementary transvection `transvection i j c` is `transvection i j (m * c)`.
For `i ≠ j`, the opposite transvections `transvection i j a` and `transvection j i b` commute
exactly when `a * b = 0`; in `M₂(R)` these are `[[1, a], [0, 1]]` and `[[1, 0], [b, 1]]`. Over a
reduced ring of characteristic `p`, such as `𝔽_p`, this shows that the `m`-th powers of
`[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` commute exactly when `p ∣ m`, so the power commutator
identity `[x^m, y^m] = 1` fails in `GL₂(𝔽_p)` for every `m` prime to `p`.

## Main results

* `Matrix.transvection_pow`: `transvection i j c ^ m = transvection i j (m * c)`.
* `Matrix.commute_transvection_transvection_iff`: for `i ≠ j`, `transvection i j a` and
  `transvection j i b` commute exactly when `a * b = 0`.
* `Matrix.commute_transvection_pow_transvection_pow_iff_dvd`: over a reduced ring of
  characteristic `p`, the `m`-th powers of `transvection i j 1` and `transvection j i 1` commute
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

/-- The opposite transvections `transvection i j a` and `transvection j i b` commute exactly when
`a * b = 0`. In `M₂(R)` these are `[[1, a], [0, 1]]` and `[[1, 0], [b, 1]]`. -/
theorem commute_transvection_transvection_iff {i j : n} (h : i ≠ j) (a b : R) :
    Commute (transvection i j a) (transvection j i b) ↔ a * b = 0 := by
  rw [commute_iff_eq]
  constructor
  · intro hab
    simpa [transvection, Matrix.add_mul, Matrix.mul_add, h, h.symm] using
      congrFun (congrFun hab i) i
  · intro hab
    simp [transvection, Matrix.add_mul, Matrix.mul_add, hab, mul_comm b a, add_comm, add_left_comm]

/-- **The power commutator identity fails in `GL₂(𝔽_p)` for exponents prime to `p`**: over a
reduced ring of characteristic `p`, the `m`-th powers of the opposite transvections
`transvection i j 1` and `transvection j i 1` commute exactly when `p ∣ m`. In `M₂(R)` these are
`[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]`. -/
theorem commute_transvection_pow_transvection_pow_iff_dvd [IsReduced R] (p : ℕ) [CharP R p]
    {i j : n} (h : i ≠ j) (m : ℕ) :
    Commute (transvection i j (1 : R) ^ m) (transvection j i 1 ^ m) ↔ p ∣ m := by
  rw [transvection_pow h, transvection_pow h.symm, mul_one,
    commute_transvection_transvection_iff h, ← sq, sq_eq_zero_iff, CharP.cast_eq_zero_iff R p]

end Matrix
