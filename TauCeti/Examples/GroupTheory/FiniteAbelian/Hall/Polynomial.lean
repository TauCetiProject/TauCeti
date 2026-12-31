/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.Hall.Polynomial
import TauCeti.Examples.GroupTheory.FiniteAbelian.Hall.Column
import TauCeti.Examples.GroupTheory.FiniteAbelian.Hall.SmallTypes

/-!
# Hall polynomials of small types

The Hall polynomials

* `g^{(1,1)}_{(1)(1)} = X + 1`,
* `g^{(2,1)}_{(2)(1)} = X` and `g^{(2,1)}_{(1)(1,1)} = 1`,
* `g^{(3,1)}_{(2)(1,1)} = 1`, `g^{(2,1,1)}_{(1,1)(2)} = X²`, `g^{(2,2)}_{(2)(1,1)} = 0` and
  `g^{(2,2)}_{(2)(2)} = X² + X`.

The first is a case of `TauCeti.hallPolynomial_columnClass_add`. The others follow from the Hall
coefficients at every prime, computed in
`TauCeti.Examples.GroupTheory.FiniteAbelian.Hall.SmallTypes` and
`TauCeti.Examples.GroupTheory.FiniteAbelian.Hall.Column`, because a Hall polynomial is determined by
its values at the primes (`TauCeti.hallPolynomial_eq_iff`). The values of the last one at `2` and
`3` count the subgroups `H ≃+ ZMod 4` of `ZMod 4 × ZMod 4` with quotient `ZMod 4`, and the
corresponding subgroups of `ZMod 9 × ZMod 9`: there are `6` and `12`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II, §4.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.5 and
  Proposition 2.7.
-/

public section

namespace TauCeti.Examples.HallPolynomial

open FinAbPGroupClass HallSmallTypes Polynomial

/-! ### Elementary abelian type or cotype -/

/-- `g^{(1,1)}_{(1)(1)} = X + 1`: the lines of `𝔽_p²`. -/
theorem hallPolynomial_oneOne_one_one :
    hallPolynomial (columnClass 2) (columnClass 1) (columnClass 1) = X + 1 := by
  rw [hallPolynomial_columnClass_add 1 1]
  simp [gaussianBinomial_succ_succ, add_comm]

/-- `g^{(2,1)}_{(2)(1)} = X`: a subgroup of order `p` of `ZMod (p ^ 2) × ZMod p` with cyclic
quotient is one of the `p` lines of the socle other than `p · ZMod (p ^ 2) × 0`. -/
theorem hallPolynomial_twoOne_two_one :
    hallPolynomial ⟨3, Nat.Partition.singletonSecondRow 1⟩ ⟨2, .indiscrete 2⟩ (columnClass 1) =
      X := by
  rw [hallPolynomial_comm]
  exact hallPolynomial_eq_iff.2 fun p hp ↦ by simp [hallCoeff_twoOne_one_two hp]

/-- `g^{(2,1)}_{(1)(1,1)} = 1`: the socle is the only subgroup of type `(1, 1)` of
`ZMod (p ^ 2) × ZMod p`. -/
theorem hallPolynomial_twoOne_one_oneOne :
    hallPolynomial ⟨3, Nat.Partition.singletonSecondRow 1⟩ (columnClass 1) (columnClass 2) = 1 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by simp [hallCoeff_twoOne_one_oneOne hp]

/-- `g^{(3,1)}_{(2)(1,1)} = 1`: the socle is the only subgroup of type `(1, 1)` of
`ZMod (p ^ 3) × ZMod p`. -/
theorem hallPolynomial_threeOne_two_oneOne :
    hallPolynomial ⟨4, Nat.Partition.singletonSecondRow 2⟩ ⟨2, .indiscrete 2⟩ (columnClass 2) =
      1 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by simp [hallCoeff_threeOne_two_oneOne hp]

/-- `g^{(2,1,1)}_{(1,1)(2)} = X²`: the cyclic subgroups of order `p ^ 2` of
`ZMod (p ^ 2) × (ZMod p)²`. -/
theorem hallPolynomial_twoOneOne_oneOne_two :
    hallPolynomial ⟨4, ⟨{2, 1, 1}, by simp, rfl⟩⟩ (columnClass 2) ⟨2, .indiscrete 2⟩ = X ^ 2 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    rw [hallCoeff_twoOneOne_oneOne_two hp]
    simp

/-- `g^{(2,2)}_{(2)(1,1)} = 0`: the two cells of `(2, 2) / (2)` are in the same row, so it is not a
vertical strip. -/
example : hallPolynomial ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩ (columnClass 2) = 0 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    rw [HallColumn.hallCoeff_twoTwo_two_oneOne hp]
    simp

/-! ### Cyclic type and cotype -/

/-- `g^{(2,2)}_{(2)(2)} = X² + X`: the cyclic subgroups of order `p ^ 2` of `(ZMod (p ^ 2))²`. -/
theorem hallPolynomial_twoTwo_two_two :
    hallPolynomial ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩ ⟨2, .indiscrete 2⟩ =
      X ^ 2 + X :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    rw [hallCoeff_twoTwo_two_two hp]
    simp

/-- The value of `g^{(2,2)}_{(2)(2)}` at a prime `p` is the number of cyclic subgroups of order
`p ^ 2` of `ZMod (p ^ 2) × ZMod (p ^ 2)` with cyclic quotient. -/
theorem eval_hallPolynomial_twoTwo_two_two {p : ℕ} (hp : p.Prime) :
    (hallPolynomial ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩ ⟨2, .indiscrete 2⟩).eval
        (p : ℤ) =
      hallNumber (ZMod (p ^ 2) × ZMod (p ^ 2)) (ZMod (p ^ 2)) (ZMod (p ^ 2)) := by
  obtain ⟨e⟩ := nonempty_toGroup_addEquiv_of_sort_eq p (l := [2, 2])
    (A := ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩) (by simp [Multiset.sort_cons])
  obtain ⟨f⟩ := nonempty_toGroup_addEquiv_of_sort_eq p (l := [2]) (A := ⟨2, .indiscrete 2⟩)
    (by simp)
  let e' := e.trans (RingEquiv.piFinTwo fun i : Fin 2 ↦ ZMod (p ^ [2, 2][i])).toAddEquiv
  let f' := f.trans (RingEquiv.piUnique fun i : Fin 1 ↦ ZMod (p ^ [2][i])).toAddEquiv
  rw [eval_hallPolynomial hp, hallCoeff_def, hallNumber_congr e' f' f']
  rfl

/-- `ZMod 4 × ZMod 4` has `6` subgroups `H ≃+ ZMod 4` with quotient `ZMod 4`. -/
example : hallNumber (ZMod 4 × ZMod 4) (ZMod 4) (ZMod 4) = 6 := by
  have := eval_hallPolynomial_twoTwo_two_two Nat.prime_two
  rw [hallPolynomial_twoTwo_two_two] at this
  norm_num at this
  exact_mod_cast this.symm

/-- `ZMod 9 × ZMod 9` has `12` subgroups `H ≃+ ZMod 9` with quotient `ZMod 9`. -/
example : hallNumber (ZMod 9 × ZMod 9) (ZMod 9) (ZMod 9) = 12 := by
  have := eval_hallPolynomial_twoTwo_two_two Nat.prime_three
  rw [hallPolynomial_twoTwo_two_two] at this
  norm_num at this
  exact_mod_cast this.symm

end TauCeti.Examples.HallPolynomial
