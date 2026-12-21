/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# The characteristic polynomial of a finite matroid

For a finite matroid `M`, `Matroid.characteristicPolynomial_eq_sum` expresses
`M.characteristicPolynomial` as Whitney's alternating sum over subsets of the ground set.
The empty matroid has polynomial `1` (`Matroid.characteristicPolynomial_emptyOn`).

## References

* H. Whitney, *A logical expansion in mathematics* (1932), for the graph expansion.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, §7.7.1,
  for the matroid characteristic polynomial.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite]

/-- The characteristic polynomial of a finite matroid in Whitney's subset form.
A subset `A` contributes `(-1)^|A| X^(r(E) - r(A))`, where `r` is the rank function. -/
noncomputable def characteristicPolynomial : ℤ[X] :=
  ∑ A ∈ M.ground_finite.toFinset.powerset,
    (-1) ^ #A * X ^ (M.eRank.toNat - (M.eRk A).toNat)

/-- Whitney's expansion of the characteristic polynomial over all ground subsets. -/
theorem characteristicPolynomial_eq_sum :
    M.characteristicPolynomial = ∑ A ∈ M.ground_finite.toFinset.powerset,
      (-1) ^ #A * X ^ (M.eRank.toNat - (M.eRk A).toNat) :=
  (rfl)

/-- The empty matroid has characteristic polynomial `1`. -/
@[simp]
theorem characteristicPolynomial_emptyOn : (emptyOn α).characteristicPolynomial = 1 := by
  simp [characteristicPolynomial_eq_sum]

end Matroid
