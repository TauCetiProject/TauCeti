/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.GroupTheory.FiniteAbelian.Hall.SmallTypes
public import TauCeti.GroupTheory.FiniteAbelian.Hall.Polynomial

/-!
# Hall polynomials of small types

The Hall polynomial `g^λ_{μν}` is the integer polynomial whose value at every prime `p` is the
Hall number `G^λ_{μν}(p)` (`TauCeti.hallPolynomial`). For the following types of size `2`, `3`
and `4` it is read off the Hall numbers computed in
`TauCeti.Examples.GroupTheory.FiniteAbelian.Hall.SmallTypes`:

* `g^{(1,1)}_{(1)(1)} = t + 1`, the number of lines of `𝔽_p²`;
* `g^{(2,1)}_{(2)(1)} = t` and `g^{(2,1)}_{(1)(1,1)} = 1`;
* `g^{(2,2)}_{(2)(2)} = t² + t`, so `(ZMod 4)²` has `6` and `(ZMod 9)²` has `12` cyclic subgroups of
  order `p²` with cyclic quotient;
* `g^{(2,1,1)}_{(1,1)(2)} = t²` and `g^{(3,1)}_{(2)(1,1)} = 1`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II, §4.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.5 and
  Proposition 2.7.
-/

public section

namespace TauCeti.Examples.HallPolynomial

open Polynomial FinAbPGroupClass HallSmallTypes

/-- `g^{(1,1)}_{(1)(1)} = t + 1`: the lines of `𝔽_p²`. -/
theorem hallPolynomial_oneOne_one_one :
    hallPolynomial (columnClass 2) (columnClass 1) (columnClass 1) = X + 1 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by simp [hallCoeff_oneOne_one_one hp]

/-- `g^{(2,1)}_{(2)(1)} = t`: a subgroup of order `p` of `ZMod (p ^ 2) × ZMod p` with cyclic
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

/-- `g^{(2,2)}_{(2)(2)} = t² + t`: the cyclic subgroups of order `p ^ 2` of `(ZMod (p ^ 2))²`. -/
theorem hallPolynomial_twoTwo_two_two :
    hallPolynomial ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩ ⟨2, .indiscrete 2⟩ =
      X ^ 2 + X :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by rw [hallCoeff_twoTwo_two_two hp]; simp

/-- `g^{(2,1,1)}_{(1,1)(2)} = t²`: the cyclic subgroups of order `p ^ 2` of
`ZMod (p ^ 2) × (ZMod p)²`. -/
theorem hallPolynomial_twoOneOne_oneOne_two :
    hallPolynomial ⟨4, ⟨{2, 1, 1}, by simp, rfl⟩⟩ (columnClass 2) ⟨2, .indiscrete 2⟩ = X ^ 2 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by rw [hallCoeff_twoOneOne_oneOne_two hp]; simp

/-- `g^{(3,1)}_{(2)(1,1)} = 1`: the socle is the only subgroup of type `(1, 1)` of
`ZMod (p ^ 3) × ZMod p`. -/
theorem hallPolynomial_threeOne_two_oneOne :
    hallPolynomial ⟨4, Nat.Partition.singletonSecondRow 2⟩ ⟨2, .indiscrete 2⟩ (columnClass 2) =
      1 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by simp [hallCoeff_threeOne_two_oneOne hp]

/-- At `p = 2`, `g^{(2,2)}_{(2)(2)}` counts the `6` cyclic subgroups of order `4` of `(ZMod 4)²`
with cyclic quotient. -/
example : (hallPolynomial ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩
    ⟨2, .indiscrete 2⟩).eval 2 = 6 := by
  rw [hallPolynomial_twoTwo_two_two]
  norm_num

/-- At `p = 3`, `g^{(2,2)}_{(2)(2)}` counts the `12` cyclic subgroups of order `9` of `(ZMod 9)²`
with cyclic quotient. -/
example : (hallPolynomial ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩
    ⟨2, .indiscrete 2⟩).eval 3 = 12 := by
  rw [hallPolynomial_twoTwo_two_two]
  norm_num

end TauCeti.Examples.HallPolynomial
