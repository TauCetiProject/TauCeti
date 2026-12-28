/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Data.Finset.CutSeq
public import TauCeti.Order.Grade.FlagVector
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Multinomial
import TauCeti.Combinatorics.Enumerative.Descent.Determinant
import TauCeti.Combinatorics.Enumerative.PropertyCounts
import TauCeti.GroupTheory.Perm.Poincare
import TauCeti.LinearAlgebra.Submodule.Flag.Card
import TauCeti.LinearAlgebra.Submodule.Grade

/-!
# The flag vectors of the lattice of subspaces over a finite field

Let `V` be a vector space of dimension `n` over a finite division ring with `q` elements. The
subspaces of `V` are graded by dimension, and the chains of subspaces whose set of dimensions is
`S = {s₁ < ⋯ < s_k}` are the partial flags of `V` with these dimensions. The flag f-vector
`TauCeti.flagF` of the lattice of subspaces counts them. Let `(s₀, …, s_{k+1}) = (0, s₁, …, s_k, n)`
be the cut sequence of `S` (`Finset.cutSeq`). Suppose from now on that no element of `S` exceeds
`n`. Then the number is

`α(S) = ∏ᵢ [s_{i+1}  s_i]_q = [n; s₁, s₂ - s₁, …, n - s_k]_q`,

a Gaussian multinomial coefficient. The same coefficient counts by inversions the permutations of
`Fin n` with descents, at positions counted from `1`, in `S`. By inclusion and exclusion, the flag
h-vector `TauCeti.flagH` counts by inversions the permutations with descent set exactly `S`:

`β(S) = ∑_{D(σ) = S} q ^ inv(σ)`.

The grading is any `GradeMinOrder ℕ (Submodule K V)`: one exists exactly when `V` is
finite-dimensional, and it is the dimension (`Submodule.grade_eq`).

## Main results

Except for the product of Gaussian binomials, the statements about a set `S` assume that none of its
elements exceeds `n`.

* `TauCeti.flagF_submodule_eq_prod_gaussianBinomial`, `TauCeti.flagF_submodule_eq_qMultinomial`,
  `TauCeti.flagF_submodule_mul_prod_qFactorial`: the flag f-vector as a product of Gaussian
  binomials, as a Gaussian multinomial coefficient, and with the `q`-factorials cleared.
* `TauCeti.flagF_submodule_eq_sum_pow_card_inversions`: the flag f-vector at `S` counts by
  inversions the permutations with descents in `S`.
* `TauCeti.flagF_submodule_Ioo`: at the full set `{1, …, n - 1}` the flag f-vector is `[n]_q!`.
* `TauCeti.flagH_submodule_eq_sum_pow_card_inversions`: the flag h-vector at `S` counts by
  inversions the permutations with descent set `S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.13, Theorem 3.13.3 and the formula for `α(S)` in its proof (p. 337).
* M. L. Wachs, *Poset topology: tools and applications*, in *Geometric Combinatorics*, IAS/Park City
  Math. Ser. 13, Amer. Math. Soc., 2007, Exercise 3.4.7.
* C. Defant, <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean`.
  `TauCeti.flagF_submodule_eq_qMultinomial` and
  `TauCeti.flagH_submodule_eq_sum_pow_card_inversions` are adapted from
  `flagF_submodule_eq_qMultinomial_eval` and `flagH_submodule_eq_sum` there, which are stated for
  `Fin n → F` over a field `F`.
-/

public section

open Finset Module

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [Finite K] [GradeMinOrder ℕ (Submodule K V)] {n : ℕ} {S : Finset ℕ}

/-- **The flag f-vector of the lattice of subspaces** as a product of Gaussian binomials: the
chains of subspaces of an `n`-dimensional space with set of dimensions `S` number
`∏ᵢ [s_{i+1}  s_i]_q`, with `(s₀, …, s_{k+1})` the cut sequence of `S`. If an element of `S`
exceeds `n`, both sides are `0`. -/
theorem flagF_submodule_eq_prod_gaussianBinomial (hn : finrank K V = n) (S : Finset ℕ) :
    flagF (Submodule K V) S = ∏ i : Fin (#S + 1),
      gaussianBinomial (Nat.card K) (S.cutSeq n i.succ) (S.cutSeq n i.castSucc) := by
  have := IsNoetherian.of_gradeOrder_submodule K V
  have h := card_partialFlag_eq_prod_gaussianBinomial (K := K) (V := V)
    (fun i ↦ S.cutSeq n i.succ) (by simp [hn])
  simp only [cutSeq_succ_castSucc] at h
  simp only [flagF_eq_natCard_monotone _ rfl, Submodule.grade_eq]
  rw [h, Fin.prod_univ_succ, Fin.castSucc_zero, cutSeq_zero, gaussianBinomial_zero_right, one_mul]
  exact prod_congr rfl fun i _ ↦ by rw [← Fin.succ_castSucc, cutSeq_succ_castSucc]

/-- **The flag f-vector of the lattice of subspaces** as a Gaussian multinomial coefficient: if no
element of `S` exceeds the dimension `n`, then the chains of subspaces with set of dimensions `S`
number `[n; s₁, s₂ - s₁, …, n - s_k]_q`, whose parts are the gaps of the cut sequence of `S`. -/
theorem flagF_submodule_eq_qMultinomial (hn : finrank K V = n) (hS : ∀ s ∈ S, s ≤ n) :
    flagF (Submodule K V) S = Multiset.qMultinomial (Nat.card K)
      (univ.val.map fun i : Fin (#S + 1) ↦ S.cutSeq n i.succ - S.cutSeq n i.castSucc) := by
  rw [flagF_submodule_eq_prod_gaussianBinomial hn,
    prod_gaussianBinomial_succ_castSucc _ (monotone_cutSeq_iff.2 hS) (cutSeq_zero S n)]

/-- **The flag f-vector of the lattice of subspaces**, with the `q`-factorials cleared: if no
element of `S` exceeds the dimension `n`, then the number of chains of subspaces with set of
dimensions `S`, times `[s₁]_q! [s₂ - s₁]_q! ⋯ [n - s_k]_q!`, is `[n]_q!`. -/
theorem flagF_submodule_mul_prod_qFactorial (hn : finrank K V = n) (hS : ∀ s ∈ S, s ≤ n) :
    flagF (Submodule K V) S * ∏ i : Fin (#S + 1),
        qFactorial (Nat.card K) (S.cutSeq n i.succ - S.cutSeq n i.castSucc) =
      qFactorial (Nat.card K) n := by
  rw [flagF_submodule_eq_qMultinomial hn hS]
  simpa only [Multiset.map_map, Function.comp_def, prod_map_val, sum_map_val,
    sum_cutSeq_succ_sub_castSucc hS] using
    Multiset.qMultinomial_mul_prod_qFactorial (Nat.card K)
      (univ.val.map fun i : Fin (#S + 1) ↦ S.cutSeq n i.succ - S.cutSeq n i.castSucc)

/-- **The flag f-vector of the lattice of subspaces and descents**: if no element of `S` exceeds
the dimension `n`, then the number of chains of subspaces with set of dimensions `S` is the sum of
`q ^ inv(σ)` over the permutations `σ` of `Fin n` whose descents, at positions counted from `1`,
lie in `S`. -/
theorem flagF_submodule_eq_sum_pow_card_inversions (hn : finrank K V = n)
    (hS : ∀ s ∈ S, s ≤ n) :
    flagF (Submodule K V) S =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ ⊆ S}, Nat.card K ^ #(univ.inversions σ) := by
  rw [flagF_submodule_eq_qMultinomial hn hS, sum_descentSubset_subset_pow_card_inversions _ hS]

/-- The flag f-vector of the lattice of subspaces of an `n`-dimensional space at `{1, …, n - 1}`,
the set of all dimensions of proper nonzero subspaces, is `[n]_q!`. This is also the number of
complete flags, `TauCeti.card_flag_submodule`. -/
theorem flagF_submodule_Ioo (hn : finrank K V = n) :
    flagF (Submodule K V) (Ioo 0 n) = qFactorial (Nat.card K) n := by
  have hD (σ : Equiv.Perm (Fin n)) : descentSubset σ ⊆ Ioo 0 n := by
    rw [← Icc_add_one_sub_one_eq_Ioo, zero_add]
    exact descentSubset_subset_Icc σ
  rw [flagF_submodule_eq_sum_pow_card_inversions hn fun s hs ↦ (mem_Ioo.1 hs).2.le,
    filter_true_of_mem fun σ _ ↦ hD σ, sum_pow_card_inversions]

/-- **The flag h-vector of the lattice of subspaces** (Stanley, *Enumerative Combinatorics* 1,
Theorem 3.13.3): if no element of `S` exceeds the dimension `n`, then the flag h-vector at `S` is
the sum of `q ^ inv(σ)` over the permutations `σ` of `Fin n` whose descent set, with positions
counted from `1`, is `S`.

The bound on `S` is needed: for `S = {s}` with `s > n` the flag h-vector is `-1`. -/
theorem flagH_submodule_eq_sum_pow_card_inversions (hn : finrank K V = n)
    (hS : ∀ s ∈ S, s ≤ n) :
    flagH (Submodule K V) S =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = S},
        (Nat.card K : ℤ) ^ #(univ.inversions σ) := by
  rw [← exactWeight_def (fun σ : Equiv.Perm (Fin n) ↦ descentSubset σ)
    fun σ ↦ (Nat.card K : ℤ) ^ #(univ.inversions σ)]
  refine flagH_eq_of_forall_flagF_eq_sum _ _ fun T hT ↦ ?_
  rw [← atMostWeight_eq_sum_subset, atMostWeight_def,
    flagF_submodule_eq_sum_pow_card_inversions hn fun s hs ↦ hS s (hT hs)]
  simp only [Nat.cast_sum, Nat.cast_pow]

end TauCeti
