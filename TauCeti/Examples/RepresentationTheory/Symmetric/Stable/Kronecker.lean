/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Small
public import TauCeti.RepresentationTheory.Symmetric.Stable.Kronecker.Mul

/-!
# Internal products and Kronecker coefficients in degrees two and three

Checks of the internal product `∗` of symmetric functions, of the internal coproduct `δ` and of the
Kronecker coefficients in low degree:

* `s_((2,1)) ∗ s_((2,1)) = s_((3)) + s_((2,1)) + s_((1,1,1))`: the square of the character of the
  two-dimensional representation of `S₃`, with values `2`, `0`, `-1`, has values `4`, `0`, `1` and
  is the sum of the three irreducible characters. The coefficient of `s_((2,1))` is the number of
  corners of `(2, 1)` minus one;
* `s_((1,1)) ∗ s_((1,1)) = s_((2))`: the sign character squares to the trivial character;
* `δ(h₁²) = h₁² ⊗ h₁²`, while `Δ(h₁²) = h₁² ⊗ 1 + 2 h₁ ⊗ h₁ + 1 ⊗ h₁²`. The two coproducts differ
  over every nontrivial ring;
* over a ring of characteristic `2`, `p₂ = p₁²` and `p₂ ∗ p₂ = 0 = p₁² ∗ p₁²`, although `p₂ ≠ 0`
  when the ring is nontrivial.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7.
-/

public section

open DirectSum TensorProduct YoungDiagram TauCeti.SymmetricFunction
open TauCeti.Nat.Partition (singletonSecondRow conjugate_singletonSecondRow_one
  singletonSecondRow_parts)

namespace TauCeti.Examples

/-! ### The square of `s_((2,1))` -/

/-- The diagram of `(2, 1)` has two corners, the ends of its two rows. -/
private theorem card_corners_two_one : (ofPartition (singletonSecondRow 1)).corners.card = 2 := by
  have h : (ofPartition (singletonSecondRow 1)).corners = {(0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [mem_corners, isCorner_def, mem_iff_lt_rowLen, rowLen_ofPartition,
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    rcases i with _ | _ | i <;> simp
    omega
  rw [h, Finset.card_pair (by decide)]

/-- **The Kronecker coefficient `g((2,1), (2,1), (2,1))` is `1`.** -/
theorem kroneckerCoeff_two_one :
    (singletonSecondRow 1).kroneckerCoeff (singletonSecondRow 1) (singletonSecondRow 1) = 1 := by
  rw [Nat.Partition.kroneckerCoeff_singletonSecondRow_self, card_corners_two_one]
  norm_num

variable (R : Type*) [CommRing R]

/-- **The internal square of `s_((2,1))`**:
`s_((2,1)) ∗ s_((2,1)) = s_((3)) + s_((2,1)) + s_((1,1,1))`. -/
theorem internalMul_of_stableSchur_two_one :
    internalMul R (of _ 3 (stableSchur R (singletonSecondRow 1)))
        (of _ 3 (stableSchur R (singletonSecondRow 1))) =
      of _ 3 (stableSchur R (Nat.Partition.indiscrete 3)) +
        of _ 3 (stableSchur R (singletonSecondRow 1)) +
          of _ 3 (stableSchur R (Nat.Partition.ones 3)) := by
  rw [internalMul_of_stableSchur_of_stableSchur, Nat.Partition.univ_three, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton, kroneckerCoeff_two_one,
    Nat.Partition.kroneckerCoeff_indiscrete, Nat.Partition.kroneckerCoeff_ones,
    conjugate_singletonSecondRow_one]
  · simp [add_assoc]
  · simpa [Nat.Partition.ext_iff, Nat.Partition.ones_parts] using fun h =>
      absurd (congrArg Multiset.card h) (by simp)
  · simp [Nat.Partition.ext_iff, Nat.Partition.ones_parts, Multiset.replicate_succ]

/-- **The internal square of `s_((1,1))`** is `s_((2))`, the unit of the internal product in degree
`2`. -/
example :
    internalMul R (of _ 2 (stableSchur R (Nat.Partition.ones 2)))
        (of _ 2 (stableSchur R (Nat.Partition.ones 2))) =
      of _ 2 (stableSchur R (Nat.Partition.indiscrete 2)) := by
  simp

/-! ### The two coproducts of `h₁²` -/

/-- **The internal coproduct of `h₁²`**: `δ(h₁²) = h₁² ⊗ h₁²`. -/
private theorem internalComul_hsymm_one_sq :
    internalComul R (of _ 1 (stableHsymm R 1) ^ 2) =
      (of _ 1 (stableHsymm R 1) ^ 2) ⊗ₜ (of _ 1 (stableHsymm R 1) ^ 2) := by
  rw [map_pow, ← stablePsum_one, internalComul_of_stablePsum, Algebra.TensorProduct.tmul_pow]

/-- **The comultiplication of `h₁²`**: `Δ(h₁²) = h₁² ⊗ 1 + 2 h₁ ⊗ h₁ + 1 ⊗ h₁²`. -/
private theorem comul_hsymm_one_sq :
    Coalgebra.comul (R := R) (of _ 1 (stableHsymm R 1) ^ 2 : SymmetricFunction R) =
      (of _ 1 (stableHsymm R 1) ^ 2) ⊗ₜ 1 +
        2 • (of _ 1 (stableHsymm R 1) ⊗ₜ of _ 1 (stableHsymm R 1)) +
          1 ⊗ₜ (of _ 1 (stableHsymm R 1) ^ 2) := by
  rw [Bialgebra.comul_pow, ← stablePsum_one,
    (isPrimitiveElem_of_stablePsum R one_ne_zero).comul_eq_tmul_add_tmul, sq, sq]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, two_smul]
  abel

/-- **The two coproducts differ** over a nontrivial ring: `δ(h₁²) ≠ Δ(h₁²)`. Contracting the first
factor against the counit `ε` of `Δ` gives `ε(h₁²) h₁² = 0` on `δ(h₁²)` and `h₁²` on `Δ(h₁²)`. -/
example [Nontrivial R] :
    internalComul R (of _ 1 (stableHsymm R 1) ^ 2) ≠
      Coalgebra.comul (R := R) (of _ 1 (stableHsymm R 1) ^ 2 : SymmetricFunction R) := by
  intro h
  have hε : Coalgebra.counit (R := R) (of _ 1 (stableHsymm R 1) ^ 2 : SymmetricFunction R) = 0 := by
    rw [← stablePsum_one, Bialgebra.counit_pow,
      (isPrimitiveElem_of_stablePsum R one_ne_zero).counit_eq_zero, zero_pow two_ne_zero]
  have h' := congrArg (TensorProduct.lid R (SymmetricFunction R))
    (congrArg ((Coalgebra.counit (R := R)).rTensor (SymmetricFunction R)) h)
  rw [Coalgebra.rTensor_counit_comul, internalComul_hsymm_one_sq, LinearMap.rTensor_tmul, hε,
    TensorProduct.lid_tmul, TensorProduct.lid_tmul, zero_smul, one_smul] at h'
  simpa using congrArg (internalCounit R) h'

/-! ### Power sums in characteristic two -/

/-- In characteristic `2` the power sum `p₂` is the square of `p₁`. -/
example [CharP R 2] :
    (of _ 2 (stablePsum R two_ne_zero) : SymmetricFunction R) =
      of _ 1 (stablePsum R one_ne_zero) ^ 2 :=
  ext_specialization fun d => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simp [MvPolynomial.psum, sum_pow_char]

/-- **In characteristic `2`, `p_μ ∗ p_μ = 0` for both partitions `μ` of `2`**, since `z_μ = 2`. -/
example [CharP R 2] (μ : Nat.Partition 2) :
    internalMul R (of _ 2 (stablePsumPart R μ)) (of _ 2 (stablePsumPart R μ)) = 0 := by
  have hz : zPart μ = 2 := by
    have hμ := Finset.mem_univ μ
    rw [Nat.Partition.univ_two, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl
    · exact zPart_indiscrete two_ne_zero
    · simp [zPart_def, Nat.Partition.ones_parts]
  rw [internalMul_of_stablePsumPart_of_stablePsumPart, ite_eq_left rfl, hz, Nat.cast_ofNat,
    CharTwo.two_eq_zero, zero_smul]

end TauCeti.Examples
