/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent.Class
public import TauCeti.Combinatorics.Enumerative.SortAscents
public import TauCeti.Combinatorics.Enumerative.WordsOfContent.Basic
public import TauCeti.RingTheory.Polynomial.Eulerian
import TauCeti.Combinatorics.Enumerative.Eulerian
import TauCeti.Combinatorics.Enumerative.Inversion
import TauCeti.Combinatorics.Enumerative.WordsOfContent.Standardize

/-!
# Descent classes of words with given letters, and the Eulerian polynomial of a multiset

Let `M` be a multiset with `n` elements in a linear order. The words with content `M`, that is, the
arrangements of the elements of `M` in a row, have descent sets just as permutations do. This file
counts them by descent set, with positions counted from `1` (`TauCeti.descentSubset`): `α_M(S)` is
the number of words with content `M` whose descent set is contained in `S`, and `β_M(S)` is the
number of those whose descent set is `S`. The Eulerian polynomial of `M` is `∑_w X ^ des(w)`, where
`des(w)` is the number of descents of `w`.

Standardization preserves descent sets, so each of these is the same count or sum taken over the
permutations `σ` of `Fin n` such that every descent of `σ⁻¹` is a position where the increasing list
of `M` goes up (`Multiset.sortAscents`). When the elements of `M` are distinct this is no condition
on `σ`. The numbers are then `TauCeti.alphaDescent` and `TauCeti.betaDescent` at `n`, and the
polynomial becomes `TauCeti.eulerianPolynomial n` when its coefficients are mapped to `ℤ`.

## Main definitions

* `Multiset.alphaDescent M S`: the number `α_M(S)`.
* `Multiset.betaDescent M S`: the number `β_M(S)`.
* `Multiset.eulerianPolynomial M`: the polynomial `∑_w X ^ des(w)` in `ℕ[X]`.

## Main results

* `Multiset.alphaDescent_eq_sum_betaDescent`, `Multiset.natCast_betaDescent_eq_sum_alphaDescent`:
  `α_M(S) = ∑_(T ⊆ S) β_M(T)` and `β_M(S) = ∑_(T ⊆ S) (-1)^|S \ T| α_M(T)`.
* `Multiset.alphaDescent_eq_card_perm`, `Multiset.betaDescent_eq_card_perm`,
  `Multiset.eulerianPolynomial_eq_sum_perm`: the same numbers and polynomial through permutations.
* `Multiset.Nodup.alphaDescent_eq_alphaDescent_card`,
  `Multiset.Nodup.betaDescent_eq_betaDescent_card`, `Multiset.Nodup.map_eulerianPolynomial`: the
  case of distinct letters.
* `Multiset.eulerianPolynomial_eq_sum_betaDescent`: the Eulerian polynomial of `M` is
  `∑_S β_M(S) X ^ |S|`, over the subsets `S` of `{1, …, n - 1}`.

## Implementation notes

R. P. Stanley's multiset Eulerian polynomial is `∑_w X ^ (1 + des(w))`, which is `X` times the one
here. The normalization here is that of `TauCeti.eulerianPolynomial`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, equations (1.31) and
  (1.33)–(1.34), and §1.7, pp. 62–64.
* AxiomMath/EnumerativeCombinatorics,
  `EnumerativeCombinatorics/Permutation/MultisetStatistics.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Colin Defant, Apache-2.0): the definitions follow
  `alphaMultiset`, `betaMultiset` and `multisetEulerianPoly` there.
-/

public section

open Finset TauCeti
open scoped Polynomial

namespace Multiset

variable {α : Type*} [LinearOrder α] {n : ℕ} {M : Multiset α} {S : Finset ℕ}

/-- The number `α_M(S)` of words with content `M` whose descent set, with positions counted from
`1`, is contained in `S`. -/
def alphaDescent (M : Multiset α) (S : Finset ℕ) : ℕ :=
  #{w ∈ wordsOfContent M.card M | descentSubset w ⊆ S}

/-- The number `β_M(S)` of words with content `M` whose descent set, with positions counted from
`1`, is `S`. -/
def betaDescent (M : Multiset α) (S : Finset ℕ) : ℕ :=
  #{w ∈ wordsOfContent M.card M | descentSubset w = S}

/-- The **Eulerian polynomial of a multiset** `M`: the sum of `X ^ des(w)` over the words `w` with
content `M`, where `des(w)` is the number of descents of `w`. -/
noncomputable def eulerianPolynomial (M : Multiset α) : ℕ[X] :=
  ∑ w ∈ wordsOfContent M.card M, Polynomial.X ^ #(descentSet w)

/-- `M.alphaDescent S` counts the words `w` with content `M` and `descentSubset w ⊆ S`. -/
theorem alphaDescent_def (hM : M.card = n) (S : Finset ℕ) :
    M.alphaDescent S = #{w ∈ wordsOfContent n M | descentSubset w ⊆ S} := by
  subst hM
  rfl

/-- `M.betaDescent S` counts the words `w` with content `M` and `descentSubset w = S`. -/
theorem betaDescent_def (hM : M.card = n) (S : Finset ℕ) :
    M.betaDescent S = #{w ∈ wordsOfContent n M | descentSubset w = S} := by
  subst hM
  rfl

/-- `M.eulerianPolynomial` is the sum of `X ^ des(w)` over the words `w` with content `M`. -/
theorem eulerianPolynomial_def (hM : M.card = n) :
    M.eulerianPolynomial = ∑ w ∈ wordsOfContent n M, Polynomial.X ^ #(descentSet w) := by
  subst hM
  rfl

/-! ### Inclusion and exclusion -/

/-- The words with content `M` and descent set inside `S`, sorted by their descent set:
`α_M(S) = ∑_(T ⊆ S) β_M(T)`. -/
theorem alphaDescent_eq_sum_betaDescent (M : Multiset α) (S : Finset ℕ) :
    M.alphaDescent S = ∑ T ∈ S.powerset, M.betaDescent T := by
  simp only [alphaDescent_def rfl, betaDescent_def rfl, ← Finset.mem_powerset (t := S)]
  exact (sum_card_fiberwise_eq_card_filter _ _ descentSubset).symm

/-- **Inclusion and exclusion for the descent classes of words**: in any ring,
`β_M(S) = ∑_(T ⊆ S) (-1)^|S \ T| α_M(T)`. -/
theorem natCast_betaDescent_eq_sum_alphaDescent {R : Type*} [Ring R] (M : Multiset α)
    (S : Finset ℕ) :
    (M.betaDescent S : R) = ∑ T ∈ S.powerset, (-1) ^ #(S \ T) * (M.alphaDescent T : R) := by
  simpa using (sum_subset_eq_iff (fun T ↦ (M.betaDescent T : R)) fun T ↦ M.alphaDescent T).1
    (fun T ↦ by simp [alphaDescent_eq_sum_betaDescent]) S

/-! ### Words through permutations -/

/-- As many words with content `M` have their descent set in a given family `p` as permutations `σ`
such that every descent of `σ⁻¹` is a position where the increasing list of `M` goes up. -/
private theorem card_filter_wordsOfContent_descentSubset (hM : M.card = n) (p : Finset ℕ → Prop)
    [DecidablePred p] :
    #{w ∈ wordsOfContent n M | p (descentSubset w)} =
      #{σ : Equiv.Perm (Fin n) | p (descentSubset σ) ∧ descentSet ⇑σ⁻¹ ⊆ M.sortAscents} := by
  have h := sum_wordsOfContent_standardize hM fun σ ↦ if p (descentSubset σ) then 1 else 0
  simp only [descentSubset_standardize, sum_filter, ← ite_and] at h
  simp only [card_filter, h, and_comm]

/-- `α_M(S)` is the number of permutations `σ` with descent set inside `S` such that every descent
of `σ⁻¹` is a position where the increasing list of `M` goes up. -/
theorem alphaDescent_eq_card_perm (hM : M.card = n) (S : Finset ℕ) :
    M.alphaDescent S =
      #{σ : Equiv.Perm (Fin n) | descentSubset σ ⊆ S ∧ descentSet ⇑σ⁻¹ ⊆ M.sortAscents} :=
  (alphaDescent_def hM S).trans (card_filter_wordsOfContent_descentSubset hM (· ⊆ S))

/-- `β_M(S)` is the number of permutations `σ` with descent set `S` such that every descent of
`σ⁻¹` is a position where the increasing list of `M` goes up. -/
theorem betaDescent_eq_card_perm (hM : M.card = n) (S : Finset ℕ) :
    M.betaDescent S =
      #{σ : Equiv.Perm (Fin n) | descentSubset σ = S ∧ descentSet ⇑σ⁻¹ ⊆ M.sortAscents} :=
  (betaDescent_def hM S).trans (card_filter_wordsOfContent_descentSubset hM (· = S))

/-- There are at most as many words with content `M` and descent set inside `S` as permutations of
`Fin n` with descent set inside `S`, for `n = card M`: `α_M(S) ≤ α_n(S)`. -/
theorem alphaDescent_le_alphaDescent_card (M : Multiset α) (S : Finset ℕ) :
    M.alphaDescent S ≤ TauCeti.alphaDescent M.card S := by
  rw [alphaDescent_eq_card_perm rfl, TauCeti.alphaDescent_def]
  gcongr with σ
  exact And.left

/-- There are at most as many words with content `M` and descent set `S` as permutations of `Fin n`
with descent set `S`, for `n = card M`: `β_M(S) ≤ β_n(S)`. -/
theorem betaDescent_le_betaDescent_card (M : Multiset α) (S : Finset ℕ) :
    M.betaDescent S ≤ TauCeti.betaDescent M.card S := by
  rw [betaDescent_eq_card_perm rfl, TauCeti.betaDescent_def]
  gcongr with σ
  exact And.left

/-- The Eulerian polynomial of `M` is the sum of `X ^ des(σ)` over the permutations `σ` such that
every descent of `σ⁻¹` is a position where the increasing list of `M` goes up. -/
theorem eulerianPolynomial_eq_sum_perm (hM : M.card = n) :
    M.eulerianPolynomial =
      ∑ σ : Equiv.Perm (Fin n) with descentSet (σ⁻¹ : Equiv.Perm (Fin n)) ⊆ M.sortAscents,
        Polynomial.X ^ #(descentSet σ) := by
  simp only [eulerianPolynomial_def hM, ← sum_wordsOfContent_standardize hM fun σ ↦
    Polynomial.X ^ #(descentSet σ), descentSet_standardize]

/-! ### Relabelling the letters -/

/-- Relabelling the letters along a map that is strictly monotone on the elements of `M` does not
change `α_M(S)`. -/
theorem _root_.StrictMonoOn.alphaDescent_map {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMonoOn f {a | a ∈ M}) (S : Finset ℕ) :
    (M.map f).alphaDescent S = M.alphaDescent S := by
  rw [alphaDescent_eq_card_perm (M.card_map f), alphaDescent_eq_card_perm rfl, hf.sortAscents_map]

/-- Relabelling the letters along a map that is strictly monotone on the elements of `M` does not
change `β_M(S)`. -/
theorem _root_.StrictMonoOn.betaDescent_map {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMonoOn f {a | a ∈ M}) (S : Finset ℕ) :
    (M.map f).betaDescent S = M.betaDescent S := by
  rw [betaDescent_eq_card_perm (M.card_map f), betaDescent_eq_card_perm rfl, hf.sortAscents_map]

/-- Relabelling the letters along a map that is strictly monotone on the elements of `M` does not
change the Eulerian polynomial. -/
theorem _root_.StrictMonoOn.eulerianPolynomial_map {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMonoOn f {a | a ∈ M}) :
    (M.map f).eulerianPolynomial = M.eulerianPolynomial := by
  rw [eulerianPolynomial_eq_sum_perm (M.card_map f), eulerianPolynomial_eq_sum_perm rfl,
    hf.sortAscents_map]

/-! ### The dependence on `S` -/

/-- Only the elements of `S` in `{1, …, card M - 1}` matter for `α_M(S)`. -/
@[simp]
theorem alphaDescent_inter_Icc (M : Multiset α) (S : Finset ℕ) :
    M.alphaDescent (S ∩ Finset.Icc 1 (M.card - 1)) = M.alphaDescent S := by
  simp only [alphaDescent_def rfl, Finset.subset_inter_iff, descentSubset_subset_Icc, and_true]

/-- Enlarging `S` does not decrease `α_M(S)`. -/
theorem alphaDescent_mono (M : Multiset α) : Monotone M.alphaDescent := fun S T h ↦ by
  rw [alphaDescent_def rfl, alphaDescent_def rfl]
  gcongr

/-- `β_M(S)` is at most `α_M(S)`. -/
theorem betaDescent_le_alphaDescent (M : Multiset α) (S : Finset ℕ) :
    M.betaDescent S ≤ M.alphaDescent S := by
  rw [alphaDescent_def rfl, betaDescent_def rfl]
  gcongr with w
  exact Eq.subset

/-- If `S` contains `{1, …, card M - 1}`, then `α_M(S)` counts all words with content `M`. -/
theorem alphaDescent_eq_countPerms_of_Icc_subset (h : Finset.Icc 1 (M.card - 1) ⊆ S) :
    M.alphaDescent S = M.countPerms := by
  simp [alphaDescent_def rfl, (descentSubset_subset_Icc _).trans h, card_wordsOfContent rfl]

/-- All words with content `M` have their descents in `{1, …, card M - 1}`. -/
@[simp]
theorem alphaDescent_Icc (M : Multiset α) :
    M.alphaDescent (Finset.Icc 1 (M.card - 1)) = M.countPerms :=
  alphaDescent_eq_countPerms_of_Icc_subset Finset.Subset.rfl

/-- No word with content `M` has descent set `S` unless `S ⊆ {1, …, card M - 1}`. -/
theorem betaDescent_eq_zero_of_not_subset (h : ¬ S ⊆ Finset.Icc 1 (M.card - 1)) :
    M.betaDescent S = 0 :=
  Nat.eq_zero_of_le_zero
    ((M.betaDescent_le_betaDescent_card S).trans_eq (TauCeti.betaDescent_eq_zero_iff.2 h))

/-- Only the weakly increasing word with content `M` has no descents: `β_M(∅) = 1`. -/
@[simp]
theorem betaDescent_empty (M : Multiset α) : M.betaDescent ∅ = 1 := by
  have h : descentSet ⇑(1 : Equiv.Perm (Fin M.card)) = ∅ :=
    Finset.card_eq_zero.1 ((Equiv.Perm.card_descentSet 1).trans Equiv.Perm.descentCount_one)
  refine le_antisymm (M.betaDescent_le_betaDescent_card ∅ |>.trans_eq
    (TauCeti.betaDescent_empty _)) ?_
  rw [betaDescent_eq_card_perm rfl, Nat.succ_le_iff, Finset.card_pos]
  exact ⟨1, (mem_filter_univ _).2 ⟨by rw [descentSubset_def, h, Finset.image_empty],
    by rw [inv_one, h]; exact Finset.empty_subset _⟩⟩

/-- Only the weakly increasing word with content `M` has no descents: `α_M(∅) = 1`. -/
@[simp]
theorem alphaDescent_empty (M : Multiset α) : M.alphaDescent ∅ = 1 := by
  simp [alphaDescent_eq_sum_betaDescent]

/-- The number `α_M(S)` is positive: it counts the weakly increasing word with content `M`. -/
theorem alphaDescent_pos (M : Multiset α) (S : Finset ℕ) : 0 < M.alphaDescent S :=
  Nat.one_pos.trans_le (M.alphaDescent_empty ▸ M.alphaDescent_mono (Finset.empty_subset S))

/-! ### The Eulerian polynomial -/

/-- The coefficient of `X ^ k` in the Eulerian polynomial of `M` is the number of words with
content `M` that have `k` descents. -/
theorem coeff_eulerianPolynomial (hM : M.card = n) (k : ℕ) :
    M.eulerianPolynomial.coeff k = #{w ∈ wordsOfContent n M | #(descentSet w) = k} := by
  simp [eulerianPolynomial_def hM, Polynomial.coeff_X_pow, eq_comm]

/-- The words with content `M` sorted by their descent set: the Eulerian polynomial of `M` is
`∑_S β_M(S) X ^ |S|`, over the subsets `S` of `{1, …, card M - 1}`. -/
theorem eulerianPolynomial_eq_sum_betaDescent (M : Multiset α) :
    M.eulerianPolynomial =
      ∑ S ∈ (Finset.Icc 1 (M.card - 1)).powerset, M.betaDescent S • Polynomial.X ^ #S := by
  simp only [eulerianPolynomial_def rfl, betaDescent_def rfl, ← sum_const, ← card_descentSubset]
  exact (sum_fiberwise_of_maps_to' (fun w _ ↦ Finset.mem_powerset.2 (descentSubset_subset_Icc w))
    fun S ↦ Polynomial.X ^ #S).symm

/-- The Eulerian polynomial of the empty multiset is `1`: the empty word has no descents. -/
@[simp]
theorem eulerianPolynomial_zero : (0 : Multiset α).eulerianPolynomial = 1 := by
  simp [eulerianPolynomial_eq_sum_betaDescent]

/-- The value of the Eulerian polynomial of `M` at `1` is the number of words with content `M`. -/
@[simp]
theorem eulerianPolynomial_eval_one (M : Multiset α) :
    M.eulerianPolynomial.eval 1 = M.countPerms := by
  simp [eulerianPolynomial_def rfl, Polynomial.eval_finsetSum, card_wordsOfContent rfl]

/-- The value of the Eulerian polynomial of `M` at `0` is `1`: one word with content `M`, the
weakly increasing one, has no descents. -/
@[simp]
theorem eulerianPolynomial_eval_zero (M : Multiset α) : M.eulerianPolynomial.eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_eulerianPolynomial rfl, ← M.betaDescent_empty,
    betaDescent_def rfl]
  simp only [← Finset.card_eq_zero, card_descentSubset]

/-! ### Distinct letters -/

/-- When the elements of `M` are distinct, `α_M(S)` is the number `α_n(S)` of permutations of
`Fin n` with descent set inside `S`, for `n = card M`. -/
theorem Nodup.alphaDescent_eq_alphaDescent_card (hM : M.Nodup) (S : Finset ℕ) :
    M.alphaDescent S = TauCeti.alphaDescent M.card S := by
  simp only [alphaDescent_eq_card_perm rfl, sortAscents_eq_range_iff.2 hM,
    descentSet_subset_range, and_true, TauCeti.alphaDescent_def]

/-- When the elements of `M` are distinct, `β_M(S)` is the number `β_n(S)` of permutations of
`Fin n` with descent set `S`, for `n = card M`. -/
theorem Nodup.betaDescent_eq_betaDescent_card (hM : M.Nodup) (S : Finset ℕ) :
    M.betaDescent S = TauCeti.betaDescent M.card S := by
  simp only [betaDescent_eq_card_perm rfl, sortAscents_eq_range_iff.2 hM,
    descentSet_subset_range, and_true, TauCeti.betaDescent_def]

/-- When the elements of `M` are distinct, the Eulerian polynomial of `M` is the Eulerian polynomial
of the permutations of `Fin n`, for `n = card M`. -/
theorem Nodup.map_eulerianPolynomial (hM : M.Nodup) :
    M.eulerianPolynomial.map (Nat.castRingHom ℤ) = TauCeti.eulerianPolynomial M.card := by
  ext k
  rw [Polynomial.coeff_map, TauCeti.coeff_eulerianPolynomial, eulerianNumber_def,
    eulerianPolynomial_eq_sum_perm rfl]
  simp [sortAscents_eq_range_iff.2 hM, descentSet_subset_range, Polynomial.coeff_X_pow,
    Equiv.Perm.card_descentSet, eq_comm]

end Multiset
