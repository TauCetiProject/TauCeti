/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Littlewood
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.MulAlphabet
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Omega

/-!
# The plethysms of `h₂`, `e₂` and `p₂`

Checks of the plethysm `f[g]` of symmetric functions, `TauCeti.SymmetricFunction.plethysm` for the
λ-operations `TauCeti.PreLambdaStructure.symmetricFunction`, with the outer functions `h₂`, `e₂` and
`p₂`. Unless a coefficient ring is named, the coefficients are the integers with their binomial
λ-structure.

* The four plethysms of `h₂` and `e₂` with each other are `h₂[h₂] = s_(4) + s_(2,2)`,
  `e₂[h₂] = s_(3,1)`, `h₂[e₂] = s_(1,1,1,1) + s_(2,2)` and `e₂[e₂] = s_(2,1,1)`. So plethysm is not
  commutative: `h₂[e₂] ≠ e₂[h₂]`.
* `h₂[h₂] + e₂[h₂] = h₂²` and `h₂[h₂] - e₂[h₂] = p₂[h₂] = m_(4) + m_(2,2)`.
* The involution `ω` acts on the inner function alone if its degree is even, as in
  `ω(h₂[h₂]) = h₂[e₂]`, and on both functions if it is odd, as in
  `ω(h₂[h₁]) = (ω h₂)[ω h₁] = e₂`.
* An integer counts letters: `h₂[2 p₁] = 2 h₂ + h₁²`, and not `4 h₂`; and `p₂[2 p₁]` is not `4 p₂`.
  Over a special λ-ring `A`, a line element `q` of `A` is a letter: `h₂[q p₁] = q² h₂`.
* The negative alphabet is not a negative letter: `p₂[-p₁] = -p₂`, while the substitution
  `xᵢ ↦ -xᵢ` fixes `p₂`.

The values `pₙ[c p₁] = c pₙ` for an integer `c`, in particular `p₂[2 p₁] = 2 p₂`, and
`pₙ[q p₁] = qⁿ pₙ` for a line element `q` of a pre-λ ring are in
`TauCeti/Examples/RingTheory/MvPolynomial/Symmetric/Stable/Plethysm/PowerSum.lean`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

open DirectSum Finset TauCeti.SymmetricFunction TauCeti.PreLambdaStructure YoungDiagram

namespace TauCeti.Examples

/-! ### Two partitions of `4` -/

/-- The partition `(2, 2)` of `4`. -/
abbrev partitionTwoTwo : Nat.Partition 4 := ⟨{2, 2}, by simp, by simp⟩

/-- The partition `(2, 1, 1)` of `4`. -/
abbrev partitionTwoOneOne : Nat.Partition 4 := ⟨{2, 1, 1}, by simp, by simp⟩

/-- `(2, 2)` is its own conjugate, the only partition of `4` with two parts and largest part `2`. -/
private theorem conjugate_partitionTwoTwo : partitionTwoTwo.conjugate = partitionTwoTwo := by
  have hcard := partitionTwoTwo.card_conjugate_parts
  have hsup := partitionTwoTwo.sup_conjugate_parts
  have hmem := mem_univ partitionTwoTwo.conjugate
  simp only [_root_.Nat.Partition.univ_four, mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h | h | h
  · simp [h] at hcard
  · simp [h] at hsup
  · exact h
  · simp [h] at hcard
  · simp [h] at hcard

/-! ### The four plethysms of `h₂` and `e₂` with each other -/

/-- The Jacobi--Trudi expansion `s_(2,2) = h₂² - h₃ h₁`. -/
private theorem of_stableSchur_partitionTwoTwo :
    of _ 4 (stableSchur ℤ partitionTwoTwo) =
      (of _ 2 (stableHsymm ℤ 2) ^ 2 - of _ 3 (stableHsymm ℤ 3) * of _ 1 (stableHsymm ℤ 1) :
        SymmetricFunction ℤ) := by
  have hsort : (2 ::ₘ {2} : Multiset ℕ).sort (· ≥ ·) = [2, 2] := by
    rw [Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  rw [of_stableSchur_eq_det_hsymmInt partitionTwoTwo (r := 2) (by simp), Matrix.det_fin_two,
    ← SymmetricFunction.hsymmInt_natCast 1, ← SymmetricFunction.hsymmInt_natCast 2,
    ← SymmetricFunction.hsymmInt_natCast 3]
  simp [hsort, sq]

/-- **`h₂[h₂] = s_(4) + s_(2,2)`**, the case of degree `4` of Littlewood's identity for the
diagrams with even rows. -/
private theorem plethysm_stableHsymm_two_of_stableHsymm_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) =
      of _ 4 (stableSchur ℤ (.indiscrete 4)) + of _ 4 (stableSchur ℤ partitionTwoTwo) := by
  classical
  rw [plethysm_stableHsymm_two_of_stableHsymm isLine_binomial_one]
  simp only [forall_rowLen_ofPartition_iff Even.zero]
  have h : ({μ : Nat.Partition 4 | ∀ k ∈ μ.parts, Even k} : Finset _) =
      {Nat.Partition.indiscrete 4, partitionTwoTwo} := by
    rw [_root_.Nat.Partition.univ_four]
    simp +decide [filter_insert, filter_singleton]
  -- the sum runs over the partitions of `2 * 2`, which evaluates to `4`
  refine (sum_congr h fun _ _ => rfl).trans (sum_pair fun h => ?_)
  simpa using congrArg (·.parts.card) h

/-- `h₂[h₂] + e₂[h₂] = h₂²`. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) +
      plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableEsymm ℤ 2)) = of _ 2 (stableHsymm ℤ 2) ^ 2 :=
  plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two _

/-- **`e₂[h₂] = s_(3,1)`.** -/
private theorem plethysm_stableHsymm_two_of_stableEsymm_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableEsymm ℤ 2)) =
      of _ 4 (stableSchur ℤ (Nat.Partition.singletonSecondRow 2)) := by
  have h := plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two (R := ℤ)
    (Λ := symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
  rw [plethysm_stableHsymm_two_of_stableHsymm_two, stableSchur_indiscrete,
    of_stableSchur_partitionTwoTwo] at h
  rw [of_stableSchur_singletonSecondRow_eq_hsymm ℤ 2]
  linear_combination h

/-- `ω(f[h₂]) = f[e₂]`, the degree of the inner function `h₂` being even. -/
private theorem omega_plethysm_stableHsymm_two (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2)) f) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2)) f := by
  rw [omega_plethysm_of_even even_two, omega_of_stableHsymm]

/-- **`h₂[e₂] = s_(1,1,1,1) + s_(2,2)`**, which is `ω(h₂[h₂])`. -/
private theorem plethysm_stableEsymm_two_of_stableHsymm_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) =
      of _ 4 (stableSchur ℤ (Nat.Partition.ones 4)) + of _ 4 (stableSchur ℤ partitionTwoTwo) := by
  rw [← omega_plethysm_stableHsymm_two, plethysm_stableHsymm_two_of_stableHsymm_two, map_add]
  simp only [omega_of_stableSchur, Nat.Partition.conjugate_indiscrete, conjugate_partitionTwoTwo]

/-- **`e₂[e₂] = s_(2,1,1)`.** -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stableEsymm ℤ 2)) =
      of _ 4 (stableSchur ℤ partitionTwoOneOne) := by
  have h : (Nat.Partition.singletonSecondRow 2).conjugate = partitionTwoOneOne :=
    Nat.Partition.ext <| by
      rw [Nat.Partition.conjugate_parts_singletonSecondRow]
      simp [Multiset.replicate_succ]
  rw [← omega_plethysm_stableHsymm_two, plethysm_stableHsymm_two_of_stableEsymm_two,
    omega_of_stableSchur, h]

/-- **Plethysm is not commutative**: `h₂[e₂] ≠ e₂[h₂]`. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) ≠
      plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableEsymm ℤ 2)) := by
  rw [plethysm_stableEsymm_two_of_stableHsymm_two, plethysm_stableHsymm_two_of_stableEsymm_two,
    ← map_add]
  intro h
  simpa +decide [Finsupp.single_apply, Nat.Partition.ext_iff] using
    congrArg ((stableSchurBasis ℤ 4).repr · partitionTwoTwo) (of_injective 4 h)

/-- `p₂[h₂] = m_(4) + m_(2,2)`. -/
private theorem plethysm_stableHsymm_two_of_stablePsum_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stablePsum ℤ two_ne_zero)) =
      of _ 4 (stableMsymm ℤ (.indiscrete 4)) + of _ 4 (stableMsymm ℤ partitionTwoTwo) := by
  have h : of _ 2 (stableHsymm ℤ 2) = (of _ 2 (stableMsymm ℤ (.indiscrete 2)) +
      of _ 2 (stableMsymm ℤ (Nat.Partition.ones 2)) : SymmetricFunction ℤ) := by
    rw [stableHsymm_eq_sum_stableMsymm, _root_.Nat.Partition.univ_two,
      sum_pair fun h => by simpa using congrArg (·.parts.card) h, map_add]
  rw [plethysm_symmetricFunction_of_stablePsum 2, h, map_add]
  exact congrArg₂ (· + ·) (adams_of_stableMsymm 2 (by simp))
    (adams_of_stableMsymm 2 (by simp [Multiset.replicate_succ]))

/-- `s_(4) + s_(2,2) - s_(3,1) = m_(4) + m_(2,2)`, both sides being `h₂[h₂] - e₂[h₂] = p₂[h₂]`. -/
example :
    (of _ 4 (stableSchur ℤ (.indiscrete 4)) + of _ 4 (stableSchur ℤ partitionTwoTwo) -
        of _ 4 (stableSchur ℤ (Nat.Partition.singletonSecondRow 2)) : SymmetricFunction ℤ) =
      of _ 4 (stableMsymm ℤ (.indiscrete 4)) + of _ 4 (stableMsymm ℤ partitionTwoTwo) := by
  rw [← plethysm_stableHsymm_two_of_stableHsymm_two,
    ← plethysm_stableHsymm_two_of_stableEsymm_two,
    plethysm_of_stableHsymm_two_sub_plethysm_of_stableEsymm_two,
    plethysm_stableHsymm_two_of_stablePsum_two]

/-! ### An inner function of odd degree -/

/-- `ω(h₂[h₁]) = e₂`. -/
example :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 1 (stableHsymm ℤ 1))
        (of _ 2 (stableHsymm ℤ 2))) = of _ 2 (stableEsymm ℤ 2) := by
  rw [← stablePsum_one, plethysm_stablePsum_one isLine_binomial_one, AlgHom.id_apply,
    omega_of_stableHsymm]

/-- `(ω h₂)[ω h₁] = e₂`, the same value: the inner function `h₁` has odd degree, so `ω` acts on
both functions. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ 1 (stableHsymm ℤ 1)))
        (omega ℤ (of _ 2 (stableHsymm ℤ 2))) = of _ 2 (stableEsymm ℤ 2) := by
  rw [omega_of_stableHsymm, omega_of_stableHsymm, ← stablePsum_one_eq_stableEsymm,
    plethysm_stablePsum_one isLine_binomial_one, AlgHom.id_apply]

/-! ### Plethysm with multiples of `p₁` -/

/-- `h₂[2 p₁] = 2 h₂ + h₁²`. -/
private theorem plethysm_two_nsmul_stablePsum_one_of_stableHsymm_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (2 • of _ 1 (stablePsum ℤ one_ne_zero))
        (of _ 2 (stableHsymm ℤ 2)) =
      2 • of _ 2 (stableHsymm ℤ 2) + of _ 1 (stableHsymm ℤ 1) ^ 2 := by
  have h : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [two_nsmul, plethysm_add_of_stableHsymm, plethysm_stablePsum_one isLine_binomial_one, h,
    sum_insert (by decide), sum_pair (by decide)]
  simp only [AlgHom.id_apply, of_stableHsymm_zero]
  ring

/-- `h₂[2 p₁] ≠ 4 h₂`: in one variable equal to `1` the values are `3` and `4`. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (2 • of _ 1 (stablePsum ℤ one_ne_zero))
        (of _ 2 (stableHsymm ℤ 2)) ≠ 4 • of _ 2 (stableHsymm ℤ 2) := by
  rw [plethysm_two_nsmul_stablePsum_one_of_stableHsymm_two]
  intro h
  have h1 := congrArg (eval ℤ ![(1 : ℤ)]) h
  simp only [map_add, map_nsmul, map_pow, eval_single_of_stableHsymm] at h1
  norm_num at h1

/-- `p₂[2 p₁] ≠ 4 p₂`: in one variable equal to `1` the values are `2` and `4`. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) ((2 : ℤ) • of _ 1 (stablePsum ℤ one_ne_zero))
        (of _ 2 (stablePsum ℤ two_ne_zero)) ≠ (4 : ℤ) • of _ 2 (stablePsum ℤ two_ne_zero) := by
  rw [plethysm_zsmul_of_stablePsum, plethysm_stablePsum_one isLine_binomial_one, AlgHom.id_apply]
  intro h
  have h1 := congrArg (eval ℤ ![(1 : ℤ)]) h
  simp only [map_zsmul, eval_apply, specialization_of, coe_stableSymmetricProj_stablePsum] at h1
  norm_num [MvPolynomial.psum] at h1

/-- `h₂[q p₁] = q² h₂` for a line element `q` of a special λ-ring. -/
example {A : Type*} [CommRing A] {Λ : PreLambdaStructure A} (hΛ : Λ.IsSpecial) {q : A}
    (hq : Λ.IsLine q) :
    plethysm A (symmetricFunction Λ) (q • of _ 1 (stablePsum A one_ne_zero))
        (of _ 2 (stableHsymm A 2)) = q ^ 2 • of _ 2 (stableHsymm A 2) := by
  have h := plethysm_mul_of_isLine (isSpecial_symmetricFunction hΛ)
    (isLine_symmetricFunction_algebraMap hq) (of _ 1 (stablePsum A one_ne_zero)) (stableHsymm A 2)
  simpa only [plethysm_stablePsum_one hΛ.isLine_one, AlgHom.id_apply, ← map_pow,
    ← Algebra.smul_def] using h

/-- `p₂[-p₁] = -p₂`. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (-of _ 1 (stablePsum ℤ one_ne_zero))
        (of _ 2 (stablePsum ℤ two_ne_zero)) = -of _ 2 (stablePsum ℤ two_ne_zero) := by
  simp [isLine_binomial_one]

/-- The substitution `xᵢ ↦ -xᵢ` fixes `p₂`. -/
example : mulAlphabet (.toConv (eval ℤ ![(-1 : ℤ)])) (of _ 2 (stablePsum ℤ two_ne_zero)) =
    of _ 2 (stablePsum ℤ two_ne_zero) := by
  rw [mulAlphabet_eval_single_of, neg_one_sq, one_smul]

end TauCeti.Examples
