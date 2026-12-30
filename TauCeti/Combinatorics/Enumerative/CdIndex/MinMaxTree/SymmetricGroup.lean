/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.MinMaxTree.Equivalence
public import TauCeti.Combinatorics.Enumerative.CdIndex.SymmetricGroup
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Combinatorics.Enumerative.Descent.Andre

/-!
# The cd-index of the symmetric group

The ab-index `Ψ_n(a, b) = ∑_{σ ∈ S_n} u_{D(σ)}` of the symmetric group (`TauCeti.permAbIndex`)
records the descent sets of the permutations of `Fin n`. This file shows that `Ψ_n` is a polynomial
`Φ_n` in `c = a + b` and `d = ab + ba`, the **cd-index** of `S_n`, and that the coefficients of
`Φ_n` are natural numbers with sum the zigzag number `E_n`. For example `Φ_3 = c² + d` and
`Φ_4 = c³ + 2cd + 2dc`.

The polynomial `Φ_n` is defined as the sum of the words `Φ_σ` in `c` and `d` of the min-max trees of
the alternating permutations `σ` (`BinaryTree.cdWord`). The word `Φ_σ` becomes the sum of the words
`u_{D(τ)}` over the permutations `τ` M-equivalent to `σ`, and every M-equivalence class contains
exactly one alternating permutation, so `Φ_n(a + b, ab + ba) = Ψ_n(a, b)`. Over a commutative ring
no other polynomial has this property.

## Main definitions

* `TauCeti.permCdIndex R n`: the cd-index of `S_n`, with coefficients in `R`.

## Main results

* `TauCeti.cdSubst_permCdIndex`: `Φ_n(a + b, ab + ba) = Ψ_n(a, b)`.
* `TauCeti.permCdIndex_eq_iff`: over a commutative ring this equation characterizes `Φ_n`.
* `TauCeti.permCdIndex_mem_wordSpan`: `Φ_n` is homogeneous of weight `n - 1`, where `c` has weight
  `1` and `d` has weight `2`.
* `TauCeti.basisFreeMonoid_repr_permCdIndex`: the coefficient of a word `w` in `Φ_n` is the number
  of alternating permutations `σ` with `Φ_σ = w`.
* `TauCeti.sum_basisFreeMonoid_repr_permCdIndex`: the coefficients of `Φ_n` have sum `E_n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, Theorem 1.6.3.
* G. Hetyei, E. Reiner, *Permutation trees and variation statistics*, European J. Combin. 19 (1998),
  847–866.
* AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the results follow `cdSubst_sum_cdWord`,
  `existsUnique_cdSubst_eq_abIndex` and `exists_cdIndex_eq_sum_monomials` in
  `EnumerativeCombinatorics/Permutation/CDIndex/BetaDescent.lean`.
-/

public section

open Finset FreeAlgebra
open List (ofFn)
open TauCeti.GradedAlgebra (prod_mem_wordSpan_of_eq wordSpan)

namespace TauCeti

section CommSemiring

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- The **cd-index** of the symmetric group `S_n`, with coefficients in `R`: the sum, over the
alternating permutations `σ` of `Fin n`, of the words of their min-max trees in the letters
`c = ι 0` and `d = ι 1`. By `TauCeti.cdSubst_permCdIndex`, the substitution `c ↦ a + b`,
`d ↦ ab + ba` turns it into the ab-index of `S_n`. -/
noncomputable def permCdIndex : FreeAlgebra R (Fin 2) :=
  ∑ σ ∈ {σ : Equiv.Perm (Fin n) | IsAlternating σ}, ((ofFn σ).minMaxTree.cdWord.map (ι R)).prod

theorem permCdIndex_def :
    permCdIndex R n =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | IsAlternating σ},
        ((ofFn σ).minMaxTree.cdWord.map (ι R)).prod := by
  rw [permCdIndex]

/-- **The defining property of the cd-index of the symmetric group**: substituting `a + b` for `c`
and `ab + ba` for `d` gives the ab-index. -/
@[simp]
theorem cdSubst_permCdIndex : cdSubst R (permCdIndex R n) = permAbIndex R n := by
  simp only [permCdIndex_def, map_sum, Equiv.Perm.cdSubst_prod_map_ι_cdWord_minMaxTree,
    permAbIndex_def]
  rw [sum_sum_filter_of_existsUnique]
  refine fun τ _ ↦ (existsUnique_congr fun σ ↦ ?_).2 τ.existsUnique_minMaxEquiv_and_isAlternating
  rw [mem_filter_univ, and_comm, and_congr_left_iff]
  exact fun _ ↦ ⟨.symm, .symm⟩

/-- The cd-index of the symmetric group `S_n` is homogeneous of weight `n - 1`, where `c` has weight
`1` and `d` has weight `2`. -/
theorem permCdIndex_mem_wordSpan : permCdIndex R n ∈ wordSpan R (ι R) ![1, 2] (n - 1) := by
  rw [permCdIndex_def]
  exact sum_mem fun σ _ ↦ prod_mem_wordSpan_of_eq (by simp)

/-- The coefficient of a word `w` in the cd-index of the symmetric group is the number of
alternating permutations whose min-max tree has the word `w`. -/
@[simp]
theorem basisFreeMonoid_repr_permCdIndex (w : FreeMonoid (Fin 2)) :
    (basisFreeMonoid R (Fin 2)).repr (permCdIndex R n) w =
      #{σ : Equiv.Perm (Fin n) | IsAlternating σ ∧ (ofFn σ).minMaxTree.cdWord = w.toList} := by
  classical
  simp [permCdIndex_def, Finsupp.single_apply, filter_filter, FreeMonoid.ext_iff,
    eq_comm (a := w.toList)]

/-- **The coefficients of the cd-index of `S_n` have sum the zigzag number `E_n`**: the cd-index is
a sum of `E_n` words in `c` and `d`. -/
theorem sum_basisFreeMonoid_repr_permCdIndex :
    ((basisFreeMonoid R (Fin 2)).repr (permCdIndex R n)).sum (fun _ r ↦ r) = zigzag n := by
  simp only [permCdIndex_def, map_sum, List.basisFreeMonoid_repr_prod_map_ι]
  rw [← Finsupp.sum_finsetSum_index (by simp) (by simp)]
  simp

/-- The cd-index of `S_0` is `1`: the only permutation has the empty word. -/
@[simp]
theorem permCdIndex_zero : permCdIndex R 0 = 1 := by
  simp [permCdIndex_def, isAlternating_of_le_one]

/-- The cd-index of `S_1` is `1`: the only permutation has the empty word. -/
@[simp]
theorem permCdIndex_one : permCdIndex R 1 = 1 := by
  simp [permCdIndex_def, isAlternating_of_le_one]

variable {R} {A : Type*} [Semiring A] [Algebra R A]

/-- Substituting elements of an algebra for the letters `c` and `d` in the cd-index of the symmetric
group gives the sum of the words of the alternating permutations in these elements. -/
@[simp]
theorem lift_permCdIndex (g : Fin 2 → A) :
    lift R g (permCdIndex R n) =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | IsAlternating σ},
        ((ofFn σ).minMaxTree.cdWord.map g).prod := by
  simp [permCdIndex_def, map_list_prod, Function.comp_def]

/-- Evaluating the cd-index of the symmetric group at `a + b` and `ab + ba`, for two elements `a`
and `b` of an algebra, is evaluating the ab-index at `a` and `b`. -/
theorem lift_permCdIndex_add_mul_add_mul (a b : A) :
    lift R ![a + b, a * b + b * a] (permCdIndex R n) = lift R ![a, b] (permAbIndex R n) := by
  rw [← lift_cdSubst, cdSubst_permCdIndex]

variable (R) in
/-- Extending the scalars of the cd-index of the symmetric group with coefficients in `R` gives the
cd-index with coefficients in the `R`-algebra. -/
@[simp high]
theorem lift_ι_permCdIndex {S : Type*} [CommSemiring S] [Algebra R S] :
    lift R (ι S) (permCdIndex R n) = permCdIndex S n := by
  rw [lift_permCdIndex, permCdIndex_def]

end CommSemiring

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Uniqueness of the cd-index of the symmetric group**: over a commutative ring, `Φ` is the
cd-index of `S_n` exactly when its image under `c ↦ a + b`, `d ↦ ab + ba` is the ab-index. -/
theorem permCdIndex_eq_iff {Φ : FreeAlgebra R (Fin 2)} :
    permCdIndex R n = Φ ↔ cdSubst R Φ = permAbIndex R n := by
  rw [← cdSubst_permCdIndex, (cdSubst_injective R).eq_iff, eq_comm]

end TauCeti
