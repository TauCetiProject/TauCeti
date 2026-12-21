/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.MatrixMultiplication

/-!
# The finite rank estimate in Bini's theorem

Over any commutative semiring, a degree-`h` approximation with `r` terms for multiplying an
`a × b` matrix by a `b × c` matrix bounds the tensor rank of square multiplication of side
`(a * b * c) ^ s` by `(3 * h * s + 2).choose 2 * r ^ (3 * s)` for every natural number `s`.

Combining the three cyclic rotations by Kronecker products gives a square approximation
of degree `3 * h` with `r ^ 3` terms. Taking powers before interpolation keeps the extra
factor quadratic in `s` for fixed positive `h` and equal to one for `h = 0`. Over a field,
this estimate bounds the cost of square products in the proof of Bini's exponent bound.

## Main results

* `TauCeti.CoordTensor.HasBorderDecomposition.mmRect_mul_mul_pow` gives the square
  approximation of degree `3 * h * s` with `r ^ (3 * s)` terms.
* `TauCeti.CoordTensor.HasBorderDecomposition.tensorRank_mmRect_pow_le` bounds the exact
  tensor rank over any commutative semiring, including at zero sizes and exponent zero.

## References

* D. Bini, *Relations between exact and approximate bilinear algorithms. Applications*,
  Calcolo 17 (1980), 87–97.
* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), p. 24 and Theorem 6.6, p. 28.
-/

public section

namespace TauCeti.CoordTensor.HasBorderDecomposition

variable {F : Type*} [CommSemiring F] {a b c h r : ℕ}

/-- A degree-`h` approximation of rectangular multiplication with `r` terms gives one for
square multiplication of side `(a * b * c) ^ s` of degree `3 * h * s` with `r ^ (3 * s)` terms. -/
theorem mmRect_mul_mul_pow (ht : (mmRect F a b c).HasBorderDecomposition h r) (s : ℕ) :
    (mmRect F ((a * b * c) ^ s) ((a * b * c) ^ s) ((a * b * c) ^ s)).HasBorderDecomposition
      (3 * h * s) (r ^ (3 * s)) := by
  have hrot := ht.mmRect_rotate
  have hsquare := (ht.mmRect_mul hrot).mmRect_mul hrot.mmRect_rotate
  rw [pow_mul]
  convert hsquare.mmRect_pow s using 2 <;> ring

/-- The finite estimate in Bini's theorem. From a degree-`h` approximation with `r` terms
for `⟨a, b, c⟩`, the tensor rank of square multiplication of side `(a * b * c) ^ s` is at most
`(3 * h * s + 2).choose 2 * r ^ (3 * s)`. -/
theorem tensorRank_mmRect_pow_le (ht : (mmRect F a b c).HasBorderDecomposition h r) (s : ℕ) :
    (mmRect F ((a * b * c) ^ s) ((a * b * c) ^ s) ((a * b * c) ^ s)).tensorRank ≤
      (3 * h * s + 2).choose 2 * r ^ (3 * s) :=
  (ht.mmRect_mul_mul_pow s).tensorRank_le_choose_mul (Fintype.card_fin 3)

end TauCeti.CoordTensor.HasBorderDecomposition
