/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.Young.StandardTableau.Descent
public import TauCeti.Examples.RingTheory.MvPolynomial.Quasisymmetric.Stable.LowDegree
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Schur
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.SkewSchur

/-!
# Gessel's expansion of the Schur functions of small shapes

Checks of Gessel's expansion of a Schur function and of a skew Schur function,
`ι(s_(λ/μ)) = ∑_T F_(comp T)`, the sum over the standard tableaux `T` of shape `λ/μ` of the
fundamental quasisymmetric functions of their descent compositions. The descent sets of the tableaux
are listed in `TauCeti.Examples.Combinatorics.Young.StandardTableau.Descent`.

* `ι(s_(1,1)) = F_(1,1)`: the column has one standard tableau, with the descent `0`.
* `ι(s_(2,1)) = F_(2,1) + F_(1,2)`, which in two variables is `x₀² x₁ + x₀ x₁²`.
* `ι(s_(2,2)) = F_(2,2) + F_(1,2,1)`.
* `ι(s_((2,1)/(1))) = F_(1,1) + F_(2) = ι(h₁²)`, so `s_((2,1)/(1)) = h₁²`.

The expansions of the Schur functions and of `h₁²` hold over a commutative semiring, and those of
the skew Schur function are taken over a commutative ring.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, §7.19, Theorem 7.19.7.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.2.
-/

public section

open DirectSum Finset MvPolynomial

namespace TauCeti.Examples

open SymmetricFunction

/-- The composition `(2, 2)` of `4`. -/
abbrev compositionTwoTwo : Composition 4 := ⟨[2, 2], by simp, by simp⟩

/-- The composition `(1, 2, 1)` of `4`. -/
abbrev compositionOneTwoOne : Composition 4 := ⟨[1, 2, 1], by simp, by simp⟩

/-- The composition of `4` with the descent `1` is `(2, 2)`. -/
theorem ofDescentSet_four_one : Composition.ofDescentSet 4 {1} = compositionTwoTwo :=
  Composition.ofDescentSet_eq_iff.mpr (by decide)

/-- The composition of `4` with the descents `0` and `2` is `(1, 2, 1)`. -/
theorem ofDescentSet_four_zero_two :
    Composition.ofDescentSet 4 {0, 2} = compositionOneTwoOne :=
  Composition.ofDescentSet_eq_iff.mpr (by decide)

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The column `(1, 1)`**: `ι(s_(1,1)) = F_(1,1)`. -/
example : toQuasisymmetricFunction R (of _ 2 (stableSchur R (Nat.Partition.ones 2))) =
    of _ 2 (stableFundamentalQuasisymmetric R (Composition.ones 2)) := by
  rw [Nat.Partition.toQuasisymmetricFunction_of_stableSchur, sum_descents_oneOne fun D =>
      (of _ 2 (stableFundamentalQuasisymmetric R (Composition.ofDescentSet 2 D)) :
        QuasisymmetricFunction R),
    ofDescentSet_two_zero]

/-- **The shape `(2, 1)`**: `ι(s_(2,1)) = F_(2,1) + F_(1,2)`. -/
theorem toQuasisymmetricFunction_of_stableSchur_twoOne :
    toQuasisymmetricFunction R
        (of _ 3 (stableSchur R (Nat.Partition.singletonSecondRow 1))) =
      of _ 3 (stableFundamentalQuasisymmetric R compositionTwoOne) +
        of _ 3 (stableFundamentalQuasisymmetric R compositionOneTwo) := by
  rw [Nat.Partition.toQuasisymmetricFunction_of_stableSchur, sum_descents_twoOne fun D =>
      (of _ 3 (stableFundamentalQuasisymmetric R (Composition.ofDescentSet 3 D)) :
        QuasisymmetricFunction R),
    ofDescentSet_three_one, ofDescentSet_three_zero]

/-- **The shape `(2, 2)`**: `ι(s_(2,2)) = F_(2,2) + F_(1,2,1)`. -/
example : toQuasisymmetricFunction R (of _ 4 (stableSchur R partitionTwoTwo)) =
    of _ 4 (stableFundamentalQuasisymmetric R compositionTwoTwo) +
      of _ 4 (stableFundamentalQuasisymmetric R compositionOneTwoOne) := by
  rw [Nat.Partition.toQuasisymmetricFunction_of_stableSchur, sum_descents_twoTwo fun D =>
      (of _ 4 (stableFundamentalQuasisymmetric R (Composition.ofDescentSet 4 D)) :
        QuasisymmetricFunction R),
    ofDescentSet_four_one, ofDescentSet_four_zero_two]

variable {R} in
/-- In two variables, `F_α` for a composition `α` of `3` is a monomial if only one word of three
letters is weakly increasing, with a strict increase at each descent of `α`. -/
private theorem fundamentalQuasisymmetric_eq_prod_X {D : Finset ℕ} {w : Fin 3 → Fin 2}
    (h : ∀ f : Fin 3 → Fin 2, (Monotone f ∧
      ∀ i j : Fin 3, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j) ↔ f = w) :
    fundamentalQuasisymmetric (Fin 2) R (Composition.ofDescentSet 3 D) = ∏ i, X (w i) := by
  classical
  simp only [fundamentalQuasisymmetric_ofDescentSet, h, filter_eq', mem_univ, ite_true,
    sum_singleton]

/-- In two variables, `F_(2,1) = x₀² x₁`. -/
private theorem fundamentalQuasisymmetric_twoOne :
    fundamentalQuasisymmetric (Fin 2) R compositionTwoOne = X 0 ^ 2 * X 1 := by
  rw [← ofDescentSet_three_one,
    fundamentalQuasisymmetric_eq_prod_X (w := ![0, 0, 1]) (by simp only [Monotone]; decide)]
  simp [Fin.prod_univ_three, sq]

/-- In two variables, `F_(1,2) = x₀ x₁²`. -/
private theorem fundamentalQuasisymmetric_oneTwo :
    fundamentalQuasisymmetric (Fin 2) R compositionOneTwo = X 0 * X 1 ^ 2 := by
  rw [← ofDescentSet_three_zero,
    fundamentalQuasisymmetric_eq_prod_X (w := ![0, 1, 1]) (by simp only [Monotone]; decide)]
  simp [Fin.prod_univ_three, sq, mul_assoc]

/-- In two variables, `s_(2,1)` is `x₀² x₁ + x₀ x₁²`. -/
example :
    QuasisymmetricFunction.specialization R 2 (toQuasisymmetricFunction R
      (of _ 3 (stableSchur R (Nat.Partition.singletonSecondRow 1)))) =
      X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 := by
  rw [toQuasisymmetricFunction_of_stableSchur_twoOne, map_add,
    QuasisymmetricFunction.specialization_of, QuasisymmetricFunction.specialization_of,
    stableQuasisymmetricProj_stableFundamentalQuasisymmetric,
    stableQuasisymmetricProj_stableFundamentalQuasisymmetric, fundamentalQuasisymmetric_twoOne,
    fundamentalQuasisymmetric_oneTwo]

/-- `ι(h₁²) = F_(1)² = F_(1,1) + F_(2)`. -/
theorem toQuasisymmetricFunction_hsymm_one_sq :
    toQuasisymmetricFunction R (of _ 1 (stableHsymm R 1) ^ 2) =
      of _ 2 (stableFundamentalQuasisymmetric R (Composition.ones 2)) +
        of _ 2 (stableFundamentalQuasisymmetric R (Composition.single 2 two_pos)) := by
  have h : Composition.single 1 one_pos = Composition.ones 1 := by decide
  rw [sq, map_mul, toQuasisymmetricFunction_of,
    stableSymmetricToQuasisymmetric_stableHsymm one_pos, h,
    of_stableFundamentalQuasisymmetric_ones_one_mul_self, add_comm]

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- **The skew shape `(2, 1) / (1)`**: `ι(s_((2,1)/(1))) = F_(1,1) + F_(2)`. -/
theorem toQuasisymmetricFunction_skewSchur_twoOne_one :
    toQuasisymmetricFunction R (skewSchur R diagramOne diagramTwoOne) =
      of _ 2 (stableFundamentalQuasisymmetric R (Composition.ones 2)) +
        of _ 2 (stableFundamentalQuasisymmetric R (Composition.single 2 two_pos)) := by
  have hcard : diagramTwoOne.card - diagramOne.card = 2 := by decide
  simp only [toQuasisymmetricFunction_skewSchur,
    SkewStandardYoungTableau.descentComposition_eq_ofDescentSet]
  rw [sum_descents_twoOne_skew_one fun D =>
      (of _ (diagramTwoOne.card - diagramOne.card) (stableFundamentalQuasisymmetric R
        (Composition.ofDescentSet (diagramTwoOne.card - diagramOne.card) D)) :
        QuasisymmetricFunction R), hcard,
    ofDescentSet_two_zero, Composition.ofDescentSet_empty two_pos]

/-- `s_((2,1)/(1)) = h₁²`, since both have the same image under the injective map `ι`. -/
example : skewSchur R diagramOne diagramTwoOne = of _ 1 (stableHsymm R 1) ^ 2 :=
  toQuasisymmetricFunction_injective <| by
    rw [toQuasisymmetricFunction_skewSchur_twoOne_one, toQuasisymmetricFunction_hsymm_one_sq]

end CommRing

end TauCeti.Examples
