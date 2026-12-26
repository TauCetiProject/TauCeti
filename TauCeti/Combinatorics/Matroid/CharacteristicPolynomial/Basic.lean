/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# The characteristic polynomial of a finite matroid

For a finite matroid `M`, `Matroid.characteristicPolynomial_eq_sum` expresses
`M.characteristicPolynomial` as Whitney's alternating sum over subsets of the ground set.
Its degree is at most the rank of `M` (`Matroid.natDegree_characteristicPolynomial_le`), and the
empty matroid has polynomial `1` (`Matroid.characteristicPolynomial_emptyOn`).

If the ground set is nonempty, then `1` is a root (`Matroid.isRoot_characteristicPolynomial_one`),
so the polynomial is divisible by `X - 1`. The quotient is the reduced characteristic polynomial
`Matroid.reducedCharacteristicPolynomial`, with
`(X - 1) * M.reducedCharacteristicPolynomial = M.characteristicPolynomial`
(`Matroid.X_sub_one_mul_reducedCharacteristicPolynomial`). The empty matroid has reduced
characteristic polynomial `0` (`Matroid.reducedCharacteristicPolynomial_emptyOn`).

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

/-- The degree of the characteristic polynomial is at most the rank. -/
theorem natDegree_characteristicPolynomial_le :
    M.characteristicPolynomial.natDegree ≤ M.eRank.toNat := by
  rw [characteristicPolynomial_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun A _ ↦ ?_
  rw [← C_1, ← C_neg, ← C_pow]
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

/-- The empty matroid has characteristic polynomial `1`. -/
@[simp]
theorem characteristicPolynomial_emptyOn : (emptyOn α).characteristicPolynomial = 1 := by
  simp [characteristicPolynomial_eq_sum]

/-- If the ground set is nonempty, then `1` is a root of the characteristic polynomial: the signs
`(-1)^|A|` of the subsets `A` of a nonempty finite set sum to zero. -/
theorem isRoot_characteristicPolynomial_one (hE : M.E.Nonempty) :
    M.characteristicPolynomial.IsRoot 1 := by
  simp [IsRoot, characteristicPolynomial_eq_sum, eval_finsetSum,
    sum_powerset_neg_one_pow_card_of_nonempty (M.ground_finite.toFinset_nonempty.2 hE)]

/-- The reduced characteristic polynomial `χ_M / (X - 1)` of a finite matroid. It is the exact
quotient when the ground set is nonempty (`Matroid.X_sub_one_mul_reducedCharacteristicPolynomial`);
the empty matroid has reduced characteristic polynomial `0`
(`Matroid.reducedCharacteristicPolynomial_emptyOn`). -/
noncomputable def reducedCharacteristicPolynomial : ℤ[X] :=
  M.characteristicPolynomial /ₘ (X - 1)

theorem reducedCharacteristicPolynomial_def :
    M.reducedCharacteristicPolynomial = M.characteristicPolynomial /ₘ (X - 1) :=
  (rfl)

/-- The empty matroid has reduced characteristic polynomial `0`, since `1 /ₘ (X - 1) = 0`. -/
@[simp] theorem reducedCharacteristicPolynomial_emptyOn :
    (emptyOn α).reducedCharacteristicPolynomial = 0 := by
  rw [reducedCharacteristicPolynomial_def, characteristicPolynomial_emptyOn,
    ← C_1, divByMonic_eq_zero_iff (monic_X_sub_C 1), degree_X_sub_C, degree_C one_ne_zero]
  exact zero_lt_one

/-- For a nonempty ground set, the characteristic polynomial is `X - 1` times the reduced
characteristic polynomial. -/
theorem X_sub_one_mul_reducedCharacteristicPolynomial (hE : M.E.Nonempty) :
    (X - 1) * M.reducedCharacteristicPolynomial = M.characteristicPolynomial := by
  simpa [reducedCharacteristicPolynomial_def] using
    mul_divByMonic_eq_iff_isRoot.2 (M.isRoot_characteristicPolynomial_one hE)

end Matroid
