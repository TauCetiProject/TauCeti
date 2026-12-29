/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.Hall.Polynomial
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Examples.GroupTheory.FiniteAbelian.Hall.SmallTypes

/-!
# Hall polynomials of small types

The Hall polynomials

* `g^{(1^{s+r})}_{(1^s)(1^r)} = [s + r, r]_X`, in particular `g^{(1,1)}_{(1)(1)} = X + 1`,
* `g^{(2,1)}_{(2)(1)} = X` and `g^{(2,1)}_{(1)(1,1)} = 1`,
* `g^{(3,1)}_{(2)(1,1)} = 1`, `g^{(2,1,1)}_{(1,1)(2)} = X²` and `g^{(2,2)}_{(2)(2)} = X² + X`.

All but the last have an elementary abelian type or cotype, so they are values of the product
formula `TauCeti.hallPolynomial_columnClass_eq_prod`. The values of the last one at `2` and `3`
count the subgroups `H ≃+ ZMod 4` of `ZMod 4 × ZMod 4` with quotient `ZMod 4`, and the
corresponding subgroups of `ZMod 9 × ZMod 9`: there are `6` and `12`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II.
-/

public section

namespace TauCeti.Examples.HallPolynomial

open FinAbPGroupClass YoungDiagram Finset Polynomial

/-! ### Elementary abelian type or cotype -/

/-- `g^{(1^{s+r})}_{(1^s)(1^r)} = [s + r, r]_X`: the Gaussian polynomial that counts the
`r`-dimensional subspaces of a space of dimension `s + r`. -/
theorem hallPolynomial_columnClass_add (s r : ℕ) :
    hallPolynomial (columnClass (s + r)) (columnClass s) (columnClass r) =
      gaussianBinomial X (s + r) r := by
  rw [hallPolynomial_columnClass_eq_prod (N := 1)
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) (by simp)
    (by simpa using rowLen_ofPartition_ones_le_one (s + r) 0)]
  · simp [← Multiset.coe_replicate, List.filter_replicate]
  · cases j <;> simp [rowLen_transpose, ← Multiset.coe_replicate]

/-- `g^{(1,1)}_{(1)(1)} = X + 1`. -/
example : hallPolynomial (columnClass 2) (columnClass 1) (columnClass 1) = X + 1 := by
  rw [hallPolynomial_columnClass_add 1 1]
  simp [gaussianBinomial_succ_succ, add_comm]

/-- `g^{(2,1)}_{(2)(1)} = X`. -/
example : hallPolynomial ⟨3, Nat.Partition.singletonSecondRow 1⟩ ⟨2, .indiscrete 2⟩
    (columnClass 1) = X := by
  rw [hallPolynomial_columnClass_eq_prod (N := 2)
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) rfl
    (by rw [rowLen_zero_ofPartition]; simp)]
  · simp [prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons]
  · rcases j with _ | _ | j <;> simp [rowLen_transpose, Multiset.filter_singleton]

/-- `g^{(2,1)}_{(1)(1,1)} = 1`. -/
example : hallPolynomial ⟨3, Nat.Partition.singletonSecondRow 1⟩ (columnClass 1)
    (columnClass 2) = 1 := by
  rw [hallPolynomial_columnClass_eq_prod (N := 2)
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) (by simp)
    (by rw [rowLen_zero_ofPartition]; simp)]
  · simp [prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons]
  · rcases j with _ | _ | j <;> simp [rowLen_transpose, Multiset.filter_singleton]

/-- `g^{(3,1)}_{(2)(1,1)} = 1`. -/
example : hallPolynomial ⟨4, Nat.Partition.singletonSecondRow 2⟩ ⟨2, .indiscrete 2⟩
    (columnClass 2) = 1 := by
  rw [hallPolynomial_columnClass_eq_prod (N := 3)
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) rfl
    (by rw [rowLen_zero_ofPartition]; simp)]
  · simp [prod_range_succ, sum_Ico_succ_top, Multiset.filter_singleton, Multiset.filter_cons]
  · rcases j with _ | _ | _ | j <;> simp [rowLen_transpose, Multiset.filter_singleton]

/-- `g^{(2,1,1)}_{(1,1)(2)} = X²`, by symmetry from the formula for the type `(1, 1)`. -/
example : hallPolynomial ⟨4, ⟨{2, 1, 1}, by simp, rfl⟩⟩ (columnClass 2) ⟨2, .indiscrete 2⟩ =
    X ^ 2 := by
  rw [hallPolynomial_comm, hallPolynomial_columnClass_eq_prod (N := 2)
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) rfl
    (by rw [rowLen_zero_ofPartition]; simp)]
  · simp [prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons]
  · rcases j with _ | _ | j <;> simp [rowLen_transpose, Multiset.filter_singleton]

/-- `g^{(2,2)}_{(2)(1,1)} = 0`: the two cells of `(2, 2) / (2)` are in the same row, so it is not a
vertical strip. -/
example : hallPolynomial ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩ (columnClass 2) = 0 := by
  refine of_not_not fun h ↦ ?_
  have := (hallPolynomial_columnClass_ne_zero_iff.1 h).1.rowLen_le_succ 1
  simp [rowLen_ofPartition, Multiset.sort_cons] at this

/-! ### Cyclic type and cotype -/

/-- `g^{(2,2)}_{(2)(2)} = X² + X`. -/
theorem hallPolynomial_twoTwo_two_two :
    hallPolynomial ⟨4, ⟨{2, 2}, by simp, rfl⟩⟩ ⟨2, .indiscrete 2⟩ ⟨2, .indiscrete 2⟩ =
      X ^ 2 + X :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    rw [HallSmallTypes.hallCoeff_twoTwo_two_two hp]
    simp

/-- The representative of a class, for a given list of its parts in decreasing order. -/
private theorem nonempty_toGroup_addEquiv_of_sort_eq (p : ℕ) {A : FinAbPGroupClass} {l : List ℕ}
    (h : A.2.parts.sort (· ≥ ·) = l) :
    Nonempty (A.toGroup p ≃+ ((i : Fin l.length) → ZMod (p ^ l[i]))) := by
  subst h
  exact ⟨.refl _⟩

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
