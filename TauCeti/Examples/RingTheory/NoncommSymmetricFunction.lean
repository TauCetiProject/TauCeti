/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.MvPolynomial.Quasisymmetric.Stable.LowDegree
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InverseDescent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi

/-!
# The noncommutative symmetric functions in degrees at most three

Checks of the ring `NSym` of noncommutative symmetric functions over a commutative ring `R`, of its
ribbon functions `R_α`, and of the projection `π : NSym → Λ_R` onto the symmetric functions.

* `H₁ H₂ ≠ H₂ H₁` once `R` is nontrivial, and `π` maps both products to `h₁ h₂`;
* `R_(1,1) = E₂ = H₁ H₁ - H₂`, and `π(R_(1,1)) = e₂`;
* `R_(1,1,1) = E₃ = H₁ H₁ H₁ - H₁ H₂ - H₂ H₁ + H₃`, where the terms `H₁ H₂` and `H₂ H₁` of the
  compositions `(1,2)` and `(2,1)` are different;
* the ribbon Schur function `r_(2,1)` is the Schur function `s_(2,1)`;
* the permutations of three letters with descent composition `(2,1)` are `0 2 1` and `1 2 0` in
  one-line notation. The first is its own inverse, and the inverse of the second is `2 0 1`, with
  descent composition `(1,2)`. So `0 2 1` is the only permutation `w` such that `w` and `w⁻¹` both
  have descent composition `(2,1)`, and `⟨r_(2,1), r_(2,1)⟩ = 1 = ⟨s_(2,1), s_(2,1)⟩`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4.
-/

public section

open DirectSum TauCeti.NoncommSymmetricFunction TauCeti.SymmetricFunction
open TauCeti.Nat.Partition (singletonSecondRow)

namespace TauCeti.Examples

variable (R : Type*) [CommRing R]

/-! ### `NSym` is not commutative -/

/-- `H₁ H₂ ≠ H₂ H₁`. -/
example [Nontrivial R] : hsymm R 1 * hsymm R 2 ≠ hsymm R 2 * hsymm R 1 :=
  not_commute_hsymm_one_hsymm_two R

/-- `π(H₁ H₂) = h₁ h₂`. -/
example : toSymmetricFunction R (hsymm R 1 * hsymm R 2) =
    of _ 1 (stableHsymm R 1) * of _ 2 (stableHsymm R 2) := by
  simp

/-- `π(H₂ H₁) = h₁ h₂`, the same symmetric function as `π(H₁ H₂)`. -/
example : toSymmetricFunction R (hsymm R 2 * hsymm R 1) =
    of _ 1 (stableHsymm R 1) * of _ 2 (stableHsymm R 2) := by
  simp [mul_comm]

/-! ### The ribbon functions of columns -/

/-- `R_(1,1) = H₁ H₁ - H₂`. -/
example : ribbon R (Composition.ones 2) = hsymm R 1 * hsymm R 1 - hsymm R 2 := by
  rw [ribbon_ones, esymm_two]

/-- `π(R_(1,1)) = e₂`. -/
example : toSymmetricFunction R (ribbon R (Composition.ones 2)) = of _ 2 (stableEsymm R 2) := by
  simp

/-- `R_(1,1,1) = H₁ H₁ H₁ - H₁ H₂ - H₂ H₁ + H₃`. -/
example : ribbon R (Composition.ones 3) =
    hsymm R 1 * hsymm R 1 * hsymm R 1 - hsymm R 1 * hsymm R 2 - hsymm R 2 * hsymm R 1 +
      hsymm R 3 := by
  rw [ribbon_ones, esymm_eq_neg_sum R three_ne_zero]
  simp [Finset.sum_range_succ, esymm_two, pow_succ, sub_mul]
  abel

/-! ### The ribbon Schur function of `(2, 1)` -/

/-- `r_(2,1) = s_(2,1)`: both are `h₂ h₁ - h₃`. -/
theorem ribbonSchur_compositionTwoOne :
    ribbonSchur R compositionTwoOne = of _ 3 (stableSchur R (singletonSecondRow 1)) := by
  have h : ribbon R compositionTwoOne = hsymm R 2 * hsymm R 1 - hsymm R 3 := by
    simpa using
      ribbon_eq_ribbon_mul_hsymm_sub R (Composition.single 2 two_pos) two_ne_zero one_pos rfl
  rw [← toSymmetricFunction_ribbon, h, of_stableSchur_singletonSecondRow_eq_hsymm]
  simp

/-- The descent composition of a word, by the boundaries of the composition: `w` descends between
the adjacent positions `i` and `k` exactly when `k` is a boundary. Unlike the blocks of the
positions, the boundaries can be computed by `decide`. -/
private theorem ofDescentSet_descentSet_eq_iff_mem_boundaries {n : ℕ} {c : Composition n}
    {w : Fin n → Fin n} : Composition.ofDescentSet n (descentSet w) = c ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → (w k < w i ↔ k.castSucc ∈ c.boundaries) :=
  Composition.ofDescentSet_descentSet_eq_iff.trans <| forall₃_congr fun _ _ hik => by
    rw [c.index_lt_index_iff_castSucc_mem_boundaries hik]

/-- A permutation of three letters has descent composition `(2,1)` exactly when it is `0 2 1` or
`1 2 0` in one-line notation. -/
theorem ofDescentSet_descentSet_eq_compositionTwoOne_iff (w : Equiv.Perm (Fin 3)) :
    Composition.ofDescentSet 3 (descentSet w) = compositionTwoOne ↔
      ⇑w = ![0, 2, 1] ∨ ⇑w = ![1, 2, 0] := by
  rw [ofDescentSet_descentSet_eq_iff_mem_boundaries]
  revert w
  decide

/-- The inverse of `0 2 1` is `0 2 1`. -/
example (w : Equiv.Perm (Fin 3)) (hw : ⇑w = ![0, 2, 1]) : ⇑w⁻¹ = ![0, 2, 1] := by
  revert w
  decide

/-- The inverse of `1 2 0` is `2 0 1`. -/
example (w : Equiv.Perm (Fin 3)) (hw : ⇑w = ![1, 2, 0]) : ⇑w⁻¹ = ![2, 0, 1] := by
  revert w
  decide

/-- The word `2 0 1` has descent composition `(1,2)`. -/
example : Composition.ofDescentSet 3 (descentSet (![2, 0, 1] : Fin 3 → Fin 3)) =
    compositionOneTwo := by
  rw [ofDescentSet_descentSet_eq_iff_mem_boundaries]
  decide

/-- `⟨r_(2,1), r_(2,1)⟩ = 1`, as the number of permutations `w` of three letters such that `w` and
`w⁻¹` both have descent composition `(2,1)`. -/
example : SymmetricFunction.hallInner R (ribbonSchur R compositionTwoOne)
    (ribbonSchur R compositionTwoOne) = 1 := by
  rw [hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq]
  simp only [ofDescentSet_descentSet_eq_compositionTwoOne_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype {Equiv.swap 1 2} (by decide),
    Finset.card_singleton, Nat.cast_one]

/-- `⟨r_(2,1), r_(2,1)⟩ = ⟨s_(2,1), s_(2,1)⟩ = 1`, from the orthonormality of the Schur
functions. -/
example : SymmetricFunction.hallInner R (ribbonSchur R compositionTwoOne)
    (ribbonSchur R compositionTwoOne) = 1 := by
  simp [ribbonSchur_compositionTwoOne]

end TauCeti.Examples
