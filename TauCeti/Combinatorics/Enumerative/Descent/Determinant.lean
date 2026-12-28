/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent.Class
public import TauCeti.Data.Finset.CutSeq
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Combinatorics.Enumerative.DeterminantalSieve
import TauCeti.Combinatorics.Enumerative.WordsOfContent.MacMahon
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Determinants for the permutations with a given descent set

Let `S = {s₁ < ⋯ < s_k}` be a set of natural numbers that are at most `n`, and let
`(s₀, …, s_{k+1}) = (0, s₁, …, s_k, n)` be its cut sequence (`Finset.cutSeq`). The permutations of
`Fin n` whose descents, with positions counted from `1`, lie in `S` are counted by inversions by the
Gaussian multinomial coefficient of the gaps `s_{i+1} - s_i`, which is a product of Gaussian
binomials in two ways. With `D(σ)` the descent set `TauCeti.descentSubset σ`,

`∑_{D(σ) ⊆ S} q ^ inv(σ) = ∏ᵢ [s_{i+1}  s_i]_q = ∏ᵢ [n - s_i  s_{i+1} - s_i]_q`.

Both products factor along the gaps of `S`, so the determinantal sieve
(`TauCeti.exactWeight_eq_mul_det`) gives the permutations with descent set exactly `S`:

`∑_{D(σ) = S} q ^ inv(σ) = det [[s_{j+1}  s_i]_q] = det [[n - s_i  s_{j+1} - s_i]_q]`,

where the entries of the second matrix with `s_{j+1} < s_i` are `0`. At `q = 1` these are formulas
for the numbers `α_n(S)` and `β_n(S)` (`TauCeti.alphaDescent`, `TauCeti.betaDescent`) in terms of
binomial coefficients.

Stanley takes `S ⊆ {1, …, n - 1}`. The formulas hold as soon as no element of `S` exceeds `n`: the
elements `0` and `n` are never descents, and they add empty gaps to the products and a repeated row
or column to the matrices.

## Main results

* `TauCeti.sum_descentSubset_subset_pow_card_inversions`: the sum over `D(σ) ⊆ S` as a Gaussian
  multinomial coefficient, with the two products
  `TauCeti.sum_descentSubset_subset_pow_card_inversions_eq_prod_gaussianBinomial` and
  `TauCeti.sum_descentSubset_subset_pow_card_inversions_eq_prod_gaussianBinomial_sub`.
* `TauCeti.sum_descentSubset_eq_pow_card_inversions_eq_det_gaussianBinomial`,
  `TauCeti.sum_descentSubset_eq_pow_card_inversions_eq_det_gaussianBinomial_sub`: the sum over
  `D(σ) = S` as a determinant.
* `TauCeti.alphaDescent_eq_prod_choose`, `TauCeti.alphaDescent_eq_prod_choose_sub`,
  `TauCeti.natCast_betaDescent_eq_det_choose`, `TauCeti.natCast_betaDescent_eq_det_choose_sub`: the
  case `q = 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.2, Examples 2.2.4 and 2.2.5, equations (2.15)–(2.21). In (2.16) the entries are
  `1 / (s_{j+1} - s_i)!` and the determinant has the factor `n!`; here the denominators are cleared.
* P. A. MacMahon, *Combinatory Analysis*, vol. 1, Cambridge University Press, 1915, p. 190, for the
  number of permutations with a given descent set.
* R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*, J. Combin. Theory
  Ser. A 20 (1976), 336–356, for the count by inversions.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ} {S : Finset ℕ}

/-! ### Permutations whose descents lie in a given set -/

section Semiring

variable {R : Type*} [Semiring R]

/-- **The permutations with descents in `S`, counted by inversions** (Stanley, (2.20)): if no
element of `S` exceeds `n`, then `∑_{D(σ) ⊆ S} q ^ inv(σ)` is the Gaussian multinomial coefficient
whose parts are the gaps of the cut sequence of `S`. -/
theorem sum_descentSubset_subset_pow_card_inversions (q : R) (hS : ∀ s ∈ S, s ≤ n) :
    ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ ⊆ S}, q ^ #(univ.inversions σ) =
      Multiset.qMultinomial q
        (univ.val.map fun i : Fin (#S + 1) ↦ S.cutSeq n i.succ - S.cutSeq n i.castSucc) := by
  -- The word that records the block of each element, for the blocks cut out by `S`.
  let g (i : Fin n) : Fin (#S + 1) := S.gapIndex (i + 1)
  have hg : Monotone g := fun _ _ hij ↦ S.gapIndex_monotone (Nat.succ_le_succ hij)
  have hM : (univ.val.map g).card = n := by simp
  -- The descents of `σ` lie in `S` exactly when they are positions where `g` goes up.
  have hdesc (σ : Equiv.Perm (Fin n)) :
      descentSet σ ⊆ (univ.val.map g).sortAscents ↔ descentSubset σ ⊆ S := by
    rw [descentSubset_def, image_subset_iff, subset_iff]
    refine forall₂_congr fun i hi ↦ ?_
    have hlt := lt_of_mem_descentSet hi
    exact (Multiset.mem_sortAscents_map_univ_iff hg (i := ⟨i, by omega⟩) (j := ⟨i + 1, hlt⟩)
      rfl).trans gapIndex_lt_gapIndex_add_one_iff
  simp only [← hdesc]
  rw [sum_descentSet_subset_sortAscents_pow_card_inversions q hM,
    Finsupp.qMultinomial_eq_of_support_subset q (subset_univ _)]
  congr 1
  refine Multiset.map_congr rfl fun l _ ↦ ?_
  rw [Multiset.toFinsupp_apply, ← card_filter_gapIndex_add_one_eq hS,
    ← Function.occCount_eq_count_map_univ, Function.occCount_eq_card_filter]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **The permutations with descents in `S`, counted by inversions**, as a product of Gaussian
binomials (Stanley, (2.20)): if no element of `S` exceeds `n`, then
`∑_{D(σ) ⊆ S} q ^ inv(σ) = ∏ᵢ [s_{i+1}  s_i]_q`, with `(s₀, …, s_{k+1})` the cut sequence of `S`. -/
theorem sum_descentSubset_subset_pow_card_inversions_eq_prod_gaussianBinomial (q : R)
    (hS : ∀ s ∈ S, s ≤ n) :
    ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ ⊆ S}, q ^ #(univ.inversions σ) =
      ∏ i : Fin (#S + 1), gaussianBinomial q (S.cutSeq n i.succ) (S.cutSeq n i.castSucc) := by
  rw [sum_descentSubset_subset_pow_card_inversions q hS,
    prod_gaussianBinomial_succ_castSucc q (monotone_cutSeq_iff.2 hS) (cutSeq_zero S n)]

/-- **The permutations with descents in `S`, counted by inversions**, as a second product of
Gaussian binomials (Stanley, (2.20)): if no element of `S` exceeds `n`, then
`∑_{D(σ) ⊆ S} q ^ inv(σ) = ∏ᵢ [n - s_i  s_{i+1} - s_i]_q`, with `(s₀, …, s_{k+1})` the cut sequence
of `S`. -/
theorem sum_descentSubset_subset_pow_card_inversions_eq_prod_gaussianBinomial_sub (q : R)
    (hS : ∀ s ∈ S, s ≤ n) :
    ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ ⊆ S}, q ^ #(univ.inversions σ) =
      ∏ i : Fin (#S + 1), gaussianBinomial q (n - S.cutSeq n i.castSucc)
        (S.cutSeq n i.succ - S.cutSeq n i.castSucc) := by
  rw [sum_descentSubset_subset_pow_card_inversions q hS,
    ← prod_gaussianBinomial_last_sub_castSucc q (monotone_cutSeq_iff.2 hS), cutSeq_last]

end CommSemiring

/-- **The number `α_n(S)` as a product of binomial coefficients**: if no element of `S` exceeds `n`,
then `α_n(S) = ∏ᵢ C(s_{i+1}, s_i)`, with `(s₀, …, s_{k+1})` the cut sequence of `S`. -/
theorem alphaDescent_eq_prod_choose (hS : ∀ s ∈ S, s ≤ n) :
    alphaDescent n S =
      ∏ i : Fin (#S + 1), (S.cutSeq n i.succ).choose (S.cutSeq n i.castSucc) := by
  simpa [alphaDescent_def] using
    sum_descentSubset_subset_pow_card_inversions_eq_prod_gaussianBinomial (1 : ℕ) hS

/-- **The number `α_n(S)` as a second product of binomial coefficients**: if no element of `S`
exceeds `n`, then `α_n(S) = ∏ᵢ C(n - s_i, s_{i+1} - s_i)`, with `(s₀, …, s_{k+1})` the cut sequence
of `S`. -/
theorem alphaDescent_eq_prod_choose_sub (hS : ∀ s ∈ S, s ≤ n) :
    alphaDescent n S = ∏ i : Fin (#S + 1), (n - S.cutSeq n i.castSucc).choose
      (S.cutSeq n i.succ - S.cutSeq n i.castSucc) := by
  simpa [alphaDescent_def] using
    sum_descentSubset_subset_pow_card_inversions_eq_prod_gaussianBinomial_sub (1 : ℕ) hS

/-! ### Permutations with a given descent set -/

section CommRing

variable {R : Type*} [CommRing R]

/-- **The permutations with descent set `S`, counted by inversions** (Stanley, (2.21), with the
denominators cleared): if no element of `S` exceeds `n`, then
`∑_{D(σ) = S} q ^ inv(σ) = det [[s_{j+1}  s_i]_q]`, with `(s₀, …, s_{k+1})` the cut sequence
of `S`. -/
theorem sum_descentSubset_eq_pow_card_inversions_eq_det_gaussianBinomial (q : R)
    (hS : ∀ s ∈ S, s ≤ n) :
    ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = S}, q ^ #(univ.inversions σ) =
      (Matrix.of fun i j : Fin (#S + 1) ↦
        gaussianBinomial q (S.cutSeq n j.succ) (S.cutSeq n i.castSucc)).det := by
  simpa [exactWeight_def] using
    exactWeight_eq_mul_det (fun σ : Equiv.Perm (Fin n) ↦ descentSubset σ)
      (fun σ ↦ q ^ #(univ.inversions σ)) S n 1 (fun a b ↦ gaussianBinomial q b a)
      (fun t _ ↦ gaussianBinomial_self q t)
      (fun _ _ _ _ h ↦ gaussianBinomial_eq_zero_of_lt q h) fun Y hY ↦ by
        rw [atMostWeight_def, one_mul,
          sum_descentSubset_subset_pow_card_inversions_eq_prod_gaussianBinomial q
            fun s hs ↦ hS s (hY hs)]

/-- **The permutations with descent set `S`, counted by inversions** (Stanley, (2.21)): if no
element of `S` exceeds `n`, then `∑_{D(σ) = S} q ^ inv(σ) = det [[n - s_i  s_{j+1} - s_i]_q]`, with
`(s₀, …, s_{k+1})` the cut sequence of `S`. The entry is `0` when `s_{j+1} < s_i`. -/
theorem sum_descentSubset_eq_pow_card_inversions_eq_det_gaussianBinomial_sub (q : R)
    (hS : ∀ s ∈ S, s ≤ n) :
    ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = S}, q ^ #(univ.inversions σ) =
      (Matrix.of fun i j : Fin (#S + 1) ↦
        if S.cutSeq n i.castSucc ≤ S.cutSeq n j.succ then
          gaussianBinomial q (n - S.cutSeq n i.castSucc)
            (S.cutSeq n j.succ - S.cutSeq n i.castSucc)
        else 0).det := by
  simpa [exactWeight_def] using
    exactWeight_eq_mul_det (fun σ : Equiv.Perm (Fin n) ↦ descentSubset σ)
      (fun σ ↦ q ^ #(univ.inversions σ)) S n 1
      (fun a b ↦ if a ≤ b then gaussianBinomial q (n - a) (b - a) else 0)
      (fun t _ ↦ by simp) (fun _ _ _ _ h ↦ ite_eq_right h.not_ge) fun Y hY ↦ by
        have hYn : ∀ s ∈ Y, s ≤ n := fun s hs ↦ hS s (hY hs)
        rw [atMostWeight_def, one_mul,
          sum_descentSubset_subset_pow_card_inversions_eq_prod_gaussianBinomial_sub q hYn]
        exact prod_congr rfl fun i _ ↦
          (ite_eq_left (monotone_cutSeq_iff.2 hYn i.castSucc_le_succ)).symm

/-- **The number `β_n(S)` as a determinant** (Stanley, (2.16), with the denominators cleared): if no
element of `S` exceeds `n`, then `β_n(S) = det [C(s_{j+1}, s_i)]` in every commutative ring, with
`(s₀, …, s_{k+1})` the cut sequence of `S`. -/
theorem natCast_betaDescent_eq_det_choose (hS : ∀ s ∈ S, s ≤ n) :
    (betaDescent n S : R) =
      (Matrix.of fun i j : Fin (#S + 1) ↦
        ((S.cutSeq n j.succ).choose (S.cutSeq n i.castSucc) : R)).det := by
  simpa [betaDescent_def] using
    sum_descentSubset_eq_pow_card_inversions_eq_det_gaussianBinomial (1 : R) hS

/-- **The number `β_n(S)` as a second determinant** (Stanley, (2.17)): if no element of `S` exceeds
`n`, then `β_n(S) = det [C(n - s_i, s_{j+1} - s_i)]` in every commutative ring, with
`(s₀, …, s_{k+1})` the cut sequence of `S`. The entry is `0` when `s_{j+1} < s_i`. -/
theorem natCast_betaDescent_eq_det_choose_sub (hS : ∀ s ∈ S, s ≤ n) :
    (betaDescent n S : R) =
      (Matrix.of fun i j : Fin (#S + 1) ↦
        if S.cutSeq n i.castSucc ≤ S.cutSeq n j.succ then
          ((n - S.cutSeq n i.castSucc).choose (S.cutSeq n j.succ - S.cutSeq n i.castSucc) : R)
        else 0).det := by
  simpa [betaDescent_def] using
    sum_descentSubset_eq_pow_card_inversions_eq_det_gaussianBinomial_sub (1 : R) hS

end CommRing

end TauCeti
