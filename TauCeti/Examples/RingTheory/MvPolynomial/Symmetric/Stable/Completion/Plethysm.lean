/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Littlewood
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Substitution
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# The plethystic exponential in low degrees

Checks of the plethystic exponential `Ω[g] = Σₙ hₙ[g]`
(`TauCeti.CompletedSymmetricFunction.plethysticExp`) in the completion `Λ̂_A` of the symmetric
functions over a commutative ring `A` with a pre-λ structure, and of Littlewood's identities. Here
`X = p₁`. Suppose first that `1` is a line element of `A`, for instance `A = ℤ` with its binomial
structure.

* The term of degree `2` of `Ω[X + X] = Ω[X]²` is `2 h₂ + h₁²`.
* `Ω[p₂]` has the term `ψ₂(hₙ)` in degree `2n` and no terms of odd degree.
* Littlewood's identities in degree `2`: the terms of `Ω[h₁ + e₂]`, `Ω[h₂]` and `Ω[e₂]` are
  `h₂ + e₂ = s_(2) + s_(1,1)`, `h₂ = s_(2)` and `e₂ = s_(1,1)`. The only partition of `2` with all
  rows of even length is `(2)`, and the only one with all columns of even length is `(1, 1)`.
* Littlewood's identity for `Ω[h₂]` in degree `4`: `h₂[h₂] = s_(4) + s_(2,2)`, from the two
  partitions of `4` with all rows of even length.

For every `t` in `A` the term of degree `1` of `Ω[X(1 - t)]` is `(1 - t) h₁`. If `t` is a line
element and `A` is a special λ-ring, the terms of positive degree of `Ω[X(1 - t)]` vanish when `t`
is sent to `1`.

Littlewood's identity for `Ω[h₁ + e₂]` rests on the fact that every Young diagram `μ` contains
exactly one diagram `ν` with all columns of even length for which `μ / ν` is a horizontal strip
(`YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`). In degree `3`:

* for `μ = (3)` this is `ν = ∅`, the only diagram contained in `(3)` with all columns of even
  length;
* for `μ = (2, 1)` it is `ν = (1, 1)`, and `(2, 1) / ∅` is not a horizontal strip.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples 4 and 5, and Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011), Section 2.
-/

public section

open _root_.DirectSum PowerSeries YoungDiagram

namespace TauCeti.Examples

open PreLambdaStructure CompletedSymmetricFunction

/-- The partition `(2, 2)` of `4`. -/
abbrev partitionTwoTwo : Nat.Partition 4 := ⟨{2, 2}, by simp, by simp⟩

/-! ### Partitions with even rows or columns, and horizontal strips -/

/-- All columns of the diagram `(1, 1)` have even length. -/
private theorem even_colLen_ones_two (j : ℕ) :
    Even ((ofPartition (Nat.Partition.ones 2)).colLen j) :=
  forall_even_colLen_iff.mpr (fun i => by
    rw [rowLen_ofPartition_ones, rowLen_ofPartition_ones]
    split_ifs <;> omega) j

open scoped Classical in
/-- The only partition of `2` with all rows of even length is `(2)`. -/
example : (Finset.univ.filter fun μ : Nat.Partition 2 => ∀ i, Even ((ofPartition μ).rowLen i)) =
    {.indiscrete 2} := by
  simp only [forall_rowLen_ofPartition_iff _ (p := Even) Even.zero, _root_.Nat.Partition.univ_two]
  simp [Finset.filter_insert, Finset.filter_singleton]

open scoped Classical in
/-- The only partition of `2` with all columns of even length is `(1, 1)`. -/
example : (Finset.univ.filter fun μ : Nat.Partition 2 => ∀ j, Even ((ofPartition μ).colLen j)) =
    {Nat.Partition.ones 2} := by
  -- The first column of `(2)` has length `1`.
  have h : ¬ ∀ j, Even ((ofPartition (.indiscrete 2)).colLen j) := fun h => by
    have h0 := h 0
    rw [colLen_zero_ofPartition, _root_.Nat.Partition.indiscrete_parts two_ne_zero,
      Multiset.card_singleton] at h0
    exact Nat.not_even_one h0
  rw [_root_.Nat.Partition.univ_two, Finset.filter_insert, Finset.filter_singleton,
    ite_eq_right h, ite_eq_left even_colLen_ones_two]

/-- The partitions of `4` with all rows of even length are `(4)` and `(2, 2)`. -/
private theorem filter_even_rowLen_four
    [DecidablePred fun μ : Nat.Partition 4 => ∀ i, Even ((ofPartition μ).rowLen i)] :
    (Finset.univ.filter fun μ : Nat.Partition 4 => ∀ i, Even ((ofPartition μ).rowLen i)) =
      {.indiscrete 4, partitionTwoTwo} := by
  ext μ
  simp only [forall_rowLen_ofPartition_iff _ (p := Even) Even.zero, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    _root_.Nat.Partition.ext_iff, _root_.Nat.Partition.indiscrete_parts four_ne_zero]
  rw [← Multiset.sort_eq μ.parts (· ≥ ·)]
  rcases μ.sort_parts_four with h | h | h | h | h <;> simp +decide [h, ← Multiset.cons_coe]

/-- The only diagram contained in a one-row diagram, such as `(3)`, with all columns of even length
is the empty diagram. -/
example (n : ℕ) {ν : YoungDiagram} (hν : ν ≤ ofPartition (.indiscrete n)) :
    (∀ j, Even (ν.colLen j)) ↔ ν = ⊥ := by
  refine ⟨fun h => rowLen_injective (funext fun i => ?_), fun h j => by simp [h]⟩
  -- The first two rows of `ν` have the same length, and the second is empty.
  have h1 : ν.rowLen 1 = 0 := rowLen_eq_zero_iff.mpr
    ((colLen_le_of_le hν 0).trans (colLen_ofPartition_indiscrete_le_one n))
  have h0 : ν.rowLen 1 = ν.rowLen 0 := forall_even_colLen_iff.mp h 0
  rw [rowLen_bot]
  exact Nat.eq_zero_of_le_zero ((ν.rowLen_anti 0 i i.zero_le).trans (h0.symm.trans h1).le)

/-- `(3) / ∅` is a horizontal strip. -/
example : (ofPartition (.indiscrete 3)).InterlacedBy ⊥ :=
  interlacedBy_bot_iff.mpr (colLen_ofPartition_indiscrete_le_one 3)

/-- `(2, 1) / (1, 1)` is a horizontal strip; in particular `(2, 1)` contains `(1, 1)`. -/
private theorem interlacedBy_twoOne_oneOne :
    (ofPartition (Nat.Partition.singletonSecondRow 1)).InterlacedBy
      (ofPartition (Nat.Partition.ones 2)) := by
  rw [interlacedBy_iff]
  intro i
  rw [rowLen_ofPartition_ones, rowLen_ofPartition, rowLen_ofPartition,
    Nat.Partition.sort_parts_singletonSecondRow]
  rcases i with _ | _ | i <;> simp

/-- `(1, 1)` is the only diagram `ν` with all columns of even length for which `(2, 1) / ν` is a
horizontal strip. -/
example (ν : YoungDiagram) :
    (ofPartition (Nat.Partition.singletonSecondRow 1)).InterlacedBy ν ∧
        (∀ j, Even (ν.colLen j)) ↔
      ν = ofPartition (Nat.Partition.ones 2) :=
  ⟨fun h => (existsUnique_interlacedBy_forall_even_colLen _).unique h
      ⟨interlacedBy_twoOne_oneOne, even_colLen_ones_two⟩,
    fun h => h ▸ ⟨interlacedBy_twoOne_oneOne, even_colLen_ones_two⟩⟩

/-- `(2, 1) / ∅` is not a horizontal strip. -/
example : ¬ (ofPartition (Nat.Partition.singletonSecondRow 1)).InterlacedBy ⊥ := by
  rw [interlacedBy_bot_iff, colLen_zero_ofPartition]
  simp

/-! ### Terms of plethystic exponentials -/

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- **The term of degree `2` of `Ω[X + X]`** is `2 h₂ + h₁²`. -/
example (h1 : Λ.IsLine 1) :
    coeff 2 (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _
          (of _ 1 (stablePsum A one_ne_zero) + of _ 1 (stablePsum A one_ne_zero)))
        (coeff_toGradedCompletion_of_mem_ne
          (add_mem (of_mem_summand 1 _) (of_mem_summand 1 _)) one_ne_zero) :
            PowerSeries (SymmetricFunction A)) =
      2 * of _ 2 (stableHsymm A 2) + of _ 1 (stableHsymm A 1) ^ 2 := by
  have h := plethysticExp_add (R := A) (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
    coeff_zero_toGradedCompletion_stablePsum_one coeff_zero_toGradedCompletion_stablePsum_one
  simp only [map_add]
  rw [h, plethysticExp_stablePsum_one h1, Subalgebra.coe_mul, PowerSeries.coeff_mul]
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, coeff_hsymmSum]
  simp
  ring

/-- **The terms of even degree of `Ω[p₂]`**: the term of degree `2n` is `ψ₂(hₙ)`. -/
example (h1 : Λ.IsLine 1) (n : ℕ) :
    coeff (2 * n) (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stablePsum A two_ne_zero)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) :
          PowerSeries (SymmetricFunction A)) =
      SymmetricFunction.adams A 2 (of _ n (stableHsymm A n)) := by
  rw [coeff_plethysticExp_stablePsum h1 2, ite_eq_left (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n two_pos]

/-- **`Ω[p₂]` has no terms of odd degree.** -/
example (h1 : Λ.IsLine 1) {d : ℕ} (hd : Odd d) :
    coeff d (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stablePsum A two_ne_zero)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) :
          PowerSeries (SymmetricFunction A)) = 0 := by
  rw [coeff_plethysticExp_stablePsum h1 2, ite_eq_right hd.not_two_dvd_nat]

/-- **Degree `2` of `Ω[h₁ + e₂] = Σ_λ s_λ`**: the term is `s_(2) + s_(1,1)`. -/
example (h1 : Λ.IsLine 1) :
    coeff 2 (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 1 (stableHsymm A 1) + of _ 2 (stableEsymm A 2)))
        coeff_zero_toGradedCompletion_stableHsymm_one_add_stableEsymm_two :
          PowerSeries (SymmetricFunction A)) =
      of _ 2 (stableSchur A (.indiscrete 2)) + of _ 2 (stableSchur A (Nat.Partition.ones 2)) := by
  rw [plethysticExp_stableHsymm_one_add_stableEsymm_two h1, CompletedSymmetricFunction.coeff_mk,
    _root_.Nat.Partition.univ_two, Finset.sum_pair (by simp [_root_.Nat.Partition.ext_iff]),
    map_add]

/-- `h₂ + e₂ = s_(2) + s_(1,1)`. -/
example : (of _ 2 (stableHsymm A 2) + of _ 2 (stableEsymm A 2) : SymmetricFunction A) =
    of _ 2 (stableSchur A (.indiscrete 2)) + of _ 2 (stableSchur A (Nat.Partition.ones 2)) := by
  rw [stableSchur_indiscrete, stableSchur_ones]

/-- **Degree `2` of `Ω[h₂]`**: the term is `h₂ = s_(2)`. -/
example :
    coeff 2 (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) :
          PowerSeries (SymmetricFunction A)) = of _ 2 (stableSchur A (.indiscrete 2)) := by
  rw [coeff_plethysticExp_toGradedCompletion_of_mem _ (of_mem_summand 2 _)]
  simp

/-- **Degree `2` of `Ω[e₂]`**: the term is `e₂ = s_(1,1)`. -/
example :
    coeff 2 (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableEsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) :
          PowerSeries (SymmetricFunction A)) = of _ 2 (stableSchur A (Nat.Partition.ones 2)) := by
  rw [coeff_plethysticExp_toGradedCompletion_of_mem _ (of_mem_summand 2 _)]
  simp

/-- The term of degree `4` of `Ω[h₂]` is the plethysm `h₂[h₂]`. -/
example :
    coeff 4 (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) :
          PowerSeries (SymmetricFunction A)) =
      SymmetricFunction.plethysm A (symmetricFunction Λ) (of _ 2 (stableHsymm A 2))
        (of _ 2 (stableHsymm A 2)) := by
  rw [coeff_plethysticExp_toGradedCompletion_of_mem _ (of_mem_summand 2 _),
    ite_eq_left (by decide)]

/-- **Degree `4` of `Ω[h₂]`**: the term `h₂[h₂]` is `s_(4) + s_(2,2)`. -/
example (h1 : Λ.IsLine 1) :
    coeff 4 (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) :
          PowerSeries (SymmetricFunction A)) =
      of _ 4 (stableSchur A (.indiscrete 4)) + of _ 4 (stableSchur A partitionTwoTwo) := by
  classical
  rw [plethysticExp_stableHsymm_two h1, CompletedSymmetricFunction.coeff_mk,
    filter_even_rowLen_four, Finset.sum_pair (by simp [_root_.Nat.Partition.ext_iff]), map_add]

/-- **The term of degree `1` of `Ω[X(1 - t)]`** is `(1 - t) h₁`. -/
example (t : A) :
    coeff 1 (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ ((1 - t) • of _ 1 (stablePsum A one_ne_zero)))
        (coeff_zero_toGradedCompletion_smul_stablePsum_one (1 - t)) :
          PowerSeries (SymmetricFunction A)) = (1 - t) • of _ 1 (stableHsymm A 1) := by
  rw [coeff_plethysticExp_toGradedCompletion_of_mem _
    (Submodule.smul_mem _ _ (of_mem_summand 1 _))]
  simp [stablePsum_one]

/-- **`Ω[X(1 - t)]` at `t = 1`**: for a line element `t` of a special λ-ring `A`, a change of
coefficients that sends `t` to `1` sends every term of positive degree of `Ω[X(1 - t)]` to `0`. For
`A = ℤ[t]` this is setting `t = 1`. -/
example {B : Type*} [CommRing B] (hs : Λ.IsSpecial) {t : A} (ht : Λ.IsLine t) (φ : A →+* B)
    (hφ : φ t = 1) {n : ℕ} (hn : n ≠ 0) :
    SymmetricFunction.map φ (coeff n (plethysticExp
        (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ ((1 - t) • of _ 1 (stablePsum A one_ne_zero)))
        (coeff_zero_toGradedCompletion_smul_stablePsum_one (1 - t)) :
          PowerSeries (SymmetricFunction A))) = 0 := by
  rw [plethysticExp_def, coeff_plethysm_one_sub_smul_stablePsum_one_of_isLine hs ht,
    SymmetricFunction.map_mulOneSub, hφ, SymmetricFunction.mulOneSub_one_apply, coeff_hsymmSum]
  simp [hn]

end TauCeti.Examples
