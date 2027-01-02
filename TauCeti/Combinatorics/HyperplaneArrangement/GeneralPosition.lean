/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Zaslavsky
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Enumerative.Bonferroni
import TauCeti.Combinatorics.HyperplaneArrangement.Geometric

/-!
# Hyperplane arrangements in general position

A hyperplane arrangement in `d → K` is in general position when any `k ≤ |d|` of its hyperplanes
meet in a flat of dimension `|d| - k`, and more than `|d|` of them have no common point. Over a
field, the first condition says that any `k ≤ |d|` of the normals are linearly independent.

The sets of hyperplanes with a common point are then those with at most `|d|` elements, and the
dimension of their flat depends only on their number. So Whitney's formula gives the characteristic
polynomial of an arrangement of `m` hyperplanes in general position in a space of dimension `n`,

`χ_A(q) = ∑_{k ≤ n} (-1)^k (m choose k) q^(n - k)`,

and Zaslavsky's theorem gives its numbers of regions over `ℝ`: there are `∑_{k ≤ n} (m choose k)`
regions, and, when `m ≥ 1`, `(m - 1 choose n)` of them are relatively bounded. For `m = 0` and
`n ≥ 1` the only region is the whole space, which is relatively bounded since the span of the
normals is `0`, so the last formula needs `m ≥ 1`.

## Main definitions

* `TauCeti.Arrangement.InGeneralPosition`: the arrangement is in general position.

## Main results

* `TauCeti.Arrangement.inGeneralPosition_iff_linearIndepOn_and_flat_eq_empty`: over a field, general
  position means that any `k ≤ |d|` normals are linearly independent and more than `|d|` hyperplanes
  have no common point.
* `TauCeti.Arrangement.InGeneralPosition.finrank_span_normal`: the normals span a space of dimension
  `min m n`.
* `TauCeti.Arrangement.charPoly_of_inGeneralPosition`: the characteristic polynomial.
* `TauCeti.Arrangement.ncard_regions_of_inGeneralPosition`,
  `TauCeti.Arrangement.ncard_relativelyBoundedRegions_of_inGeneralPosition`: the numbers of regions
  and of relatively bounded regions.
* `TauCeti.Arrangement.ncard_relativelyBoundedRegions_eq_sum_of_inGeneralPosition`: the number of
  relatively bounded regions as an alternating sum of binomial coefficients.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, §3.11, p. 327 and Proposition 3.11.8.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  Enumerative Combinatorics*, CRC Press, 2015, §6.4, item 1.
* [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant (Apache 2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The definition
  adapts `Arrangement.InGeneralPosition` of `EnumerativeCombinatorics/Definitions.lean`. The results
  adapt `Arrangement.charPoly_of_inGeneralPosition` of
  `EnumerativeCombinatorics/HyperplaneArrangement/DeletionRestriction.lean`, and
  `Arrangement.numRegions_of_inGeneralPosition`, `Arrangement.zas_rank_eq_dim_of_inGeneralPosition`,
  `Arrangement.numRelBoundedRegions_of_inGeneralPosition` and
  `Arrangement.numRelBoundedRegions_eq_choose_of_inGeneralPosition` of
  `EnumerativeCombinatorics/HyperplaneArrangement/Regions.lean`.
-/

public section

open Finset Module Polynomial

namespace TauCeti.Arrangement

section CommRing

variable {K ι d : Type*} [CommRing K] [Fintype d] {A : Arrangement K ι d}

/-- An arrangement in `d → K` is in *general position* when any `k ≤ |d|` of its hyperplanes meet in
a flat of dimension `|d| - k`, and more than `|d|` of its hyperplanes have no common point. The
hyperplanes are counted by their indices, so an arrangement with a repeated hyperplane is not in
general position (`TauCeti.Arrangement.InGeneralPosition.hyperplane_injective`). -/
def InGeneralPosition (A : Arrangement K ι d) : Prop :=
  ∀ B : Finset ι,
    (#B ≤ Fintype.card d → (A.flat B).Nonempty ∧
      finrank K (vectorSpan K (A.flat B)) = Fintype.card d - #B) ∧
    (Fintype.card d < #B → A.flat B = ∅)

/-- The defining condition of general position, on the flats of all finite sets of indices. -/
theorem inGeneralPosition_iff :
    A.InGeneralPosition ↔ ∀ B : Finset ι,
      (#B ≤ Fintype.card d → (A.flat B).Nonempty ∧
        finrank K (vectorSpan K (A.flat B)) = Fintype.card d - #B) ∧
      (Fintype.card d < #B → A.flat B = ∅) :=
  Iff.rfl

namespace InGeneralPosition

/-- More than `|d|` hyperplanes in general position in `d → K` have no common point. -/
theorem flat_eq_empty (hA : A.InGeneralPosition) {B : Finset ι} (hB : Fintype.card d < #B) :
    A.flat B = ∅ :=
  (hA B).2 hB

/-- Hyperplanes in general position in `d → K` have a common point exactly when there are at most
`|d|` of them. -/
theorem nonempty_flat_iff (hA : A.InGeneralPosition) {B : Finset ι} :
    (A.flat B).Nonempty ↔ #B ≤ Fintype.card d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((hA B).1 h).1⟩
  by_contra! hB
  simp [hA.flat_eq_empty hB] at h

/-- The flat of a set `B` of hyperplanes in general position in `d → K` has dimension `|d| - |B|`.
For `|B| > |d|` both sides are zero, since the flat is empty. -/
theorem finrank_vectorSpan_flat (hA : A.InGeneralPosition) (B : Finset ι) :
    finrank K (vectorSpan K (A.flat B)) = Fintype.card d - #B := by
  rcases le_or_gt #B (Fintype.card d) with hB | hB
  · exact ((hA B).1 hB).2
  · obtain ⟨i, -⟩ := card_pos.1 (hB.trans_le' (Nat.zero_le _))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (A.normal_ne_zero i)
    have := nontrivial_of_ne _ _ hj
    rw [hA.flat_eq_empty hB, vectorSpan_empty, finrank_bot, Nat.sub_eq_zero_of_le hB.le]

/-- The hyperplanes of an arrangement in general position are pairwise distinct. -/
theorem hyperplane_injective (hA : A.InGeneralPosition) : Function.Injective A.hyperplane := by
  classical
  intro i j hij
  by_contra hne
  have hflat : A.flat {i, j} = A.flat {j} := flat_insert_of_subset A (by rw [flat_singleton, hij])
  have hd : 0 < Fintype.card d :=
    have ⟨k, _⟩ := Function.ne_iff.1 (A.normal_ne_zero i)
    Fintype.card_pos_iff.2 ⟨k⟩
  have hcard : #{i, j} ≤ Fintype.card d := by
    rwa [← hA.nonempty_flat_iff, hflat, hA.nonempty_flat_iff, card_singleton]
  have hdim := hA.finrank_vectorSpan_flat {i, j}
  rw [hflat, hA.finrank_vectorSpan_flat, card_singleton, card_pair hne] at hdim
  rw [card_pair hne] at hcard
  omega

/-- Deleting a hyperplane preserves general position. -/
theorem delete (hA : A.InGeneralPosition) (i₀ : ι) : (A.delete i₀).InGeneralPosition := fun B ↦ by
  have h := hA (B.map (Function.Embedding.subtype _))
  rwa [← flat_delete, card_map] at h

end InGeneralPosition

end CommRing

section Field

variable {K ι d : Type*} [Field K] [Fintype d] {A : Arrangement K ι d}

/-- Over a field, an arrangement in `d → K` is in general position exactly when any `k ≤ |d|` of its
normals are linearly independent and more than `|d|` of its hyperplanes have no common point. The
first condition concerns the normals alone; it is equivalent to `Module.Dual.IsGeneralPosition` for
the linear forms `x ↦ A.normal i ⬝ᵥ x`. -/
theorem inGeneralPosition_iff_linearIndepOn_and_flat_eq_empty :
    A.InGeneralPosition ↔
      (∀ B : Finset ι, #B ≤ Fintype.card d → LinearIndepOn K A.normal (B : Set ι)) ∧
        ∀ B : Finset ι, Fintype.card d < #B → A.flat B = ∅ := by
  rw [inGeneralPosition_iff, forall_and]
  refine and_congr_left' (forall₂_congr fun B hB ↦ ⟨fun ⟨hne, hdim⟩ ↦ ?_, fun h ↦ ?_⟩)
  · rw [linearIndepOn_normal_iff_finrank_vectorSpan_flat_add_card hne, hdim, Nat.sub_add_cancel hB]
  · have hne := nonempty_flat_of_linearIndepOn h
    have := (linearIndepOn_normal_iff_finrank_vectorSpan_flat_add_card hne).1 h
    exact ⟨hne, by omega⟩

/-- At most `|d|` hyperplanes in general position in `d → K` have linearly independent normals. -/
theorem InGeneralPosition.linearIndepOn_normal (hA : A.InGeneralPosition) {B : Finset ι}
    (hB : #B ≤ Fintype.card d) : LinearIndepOn K A.normal (B : Set ι) :=
  (inGeneralPosition_iff_linearIndepOn_and_flat_eq_empty.1 hA).1 B hB

variable [Fintype ι]

/-- The normals of `m` hyperplanes in general position in a space of dimension `n` span a space of
dimension `min m n`. -/
theorem InGeneralPosition.finrank_span_normal (hA : A.InGeneralPosition) :
    finrank K (Submodule.span K (Set.range A.normal)) = min (Fintype.card ι) (Fintype.card d) := by
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (min_le_left (Fintype.card ι) (Fintype.card d))
  apply le_antisymm
  · exact le_min (finrank_range_le_card _)
      ((Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card K))
  · have h := finrank_span_eq_card (hA.linearIndepOn_normal (hB.trans_le (min_le_right _ _)))
    simp only [coe_sort_coe, Fintype.card_coe, hB] at h
    rw [← h]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

variable (A) in
/-- The characteristic polynomial of an arrangement of `m` hyperplanes in general position in a
space of dimension `n` is `∑_{k ≤ n} (-1)^k (m choose k) q^(n - k)`. -/
theorem charPoly_of_inGeneralPosition (hA : A.InGeneralPosition) :
    A.charPoly = ∑ k ∈ range (Fintype.card d + 1),
      (-1) ^ k * ((Fintype.card ι).choose k : ℤ[X]) * X ^ (Fintype.card d - k) := by
  classical
  simp only [charPoly_eq_sum, hA.nonempty_flat_iff, hA.finrank_vectorSpan_flat]
  rw [← powerset_univ, sum_powerset_filter_card univ (· ≤ Fintype.card d)
    fun k ↦ (-1 : ℤ[X]) ^ k * X ^ (Fintype.card d - k), card_univ]
  -- The terms with `k > |ι|` of the sum over `k ≤ |d|` vanish.
  refine sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) fun k _ ↦ ?_
  · exact mem_range_succ_iff.2 (mem_filter.1 hk).2
  · have hk' : Fintype.card ι < k := by
      simp only [mem_sdiff, mem_range, mem_filter] at hk
      omega
    simp [Nat.choose_eq_zero_of_lt hk']
  · rw [nsmul_eq_mul, mul_left_comm, mul_assoc]

end Field

section Real

variable {ι d : Type*} [Fintype ι] [Fintype d] (A : Arrangement ℝ ι d)

/-- An arrangement of `m` hyperplanes in general position in a real space of dimension `n` has
`∑_{k ≤ n} (m choose k)` regions. -/
theorem ncard_regions_of_inGeneralPosition (hA : A.InGeneralPosition) :
    A.regions.ncard = ∑ k ∈ range (Fintype.card d + 1), (Fintype.card ι).choose k := by
  zify
  rw [ncard_regions, A.charPoly_of_inGeneralPosition hA, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_natCast, eval_X]
  linear_combination ((Fintype.card ι).choose k : ℤ) *
    ((-1) ^ Fintype.card d * pow_mul_pow_sub (-1 : ℤ) (mem_range_succ_iff.1 hk) +
      neg_one_pow_mul_neg_one_pow (α := ℤ) (Fintype.card d))

/-- An arrangement of `m ≥ 1` hyperplanes in general position in a real space of dimension `n` has
`(m - 1 choose n)` relatively bounded regions. -/
theorem ncard_relativelyBoundedRegions_of_inGeneralPosition [Nonempty ι]
    (hA : A.InGeneralPosition) :
    A.relativelyBoundedRegions.ncard = (Fintype.card ι - 1).choose (Fintype.card d) := by
  classical
  have heval : A.charPoly.eval 1 =
      (-1) ^ Fintype.card d * ((Fintype.card ι - 1).choose (Fintype.card d) : ℤ) := by
    rw [← card_univ (α := ι), ← sum_powerset_filter_card_le_neg_one_pow univ_nonempty,
      powerset_univ]
    simp [charPoly_eq_sum, hA.nonempty_flat_iff, eval_finsetSum]
  zify
  rw [ncard_relativelyBoundedRegions, hA.finrank_span_normal, heval]
  rcases lt_or_ge (Fintype.card d) (Fintype.card ι) with h | h
  · rw [min_eq_right h.le, neg_one_pow_mul_neg_one_pow_mul]
  · have h' : Fintype.card ι - 1 < Fintype.card d := by
      have := Fintype.card_pos (α := ι)
      omega
    simp [Nat.choose_eq_zero_of_lt h']

/-- An arrangement of `m ≥ 1` hyperplanes in general position in a real space of dimension `n` has
`(-1)^n ∑_{k ≤ n} (-1)^k (m choose k)` relatively bounded regions. -/
theorem ncard_relativelyBoundedRegions_eq_sum_of_inGeneralPosition [Nonempty ι]
    (hA : A.InGeneralPosition) :
    (A.relativelyBoundedRegions.ncard : ℤ) = (-1) ^ Fintype.card d *
      ∑ k ∈ range (Fintype.card d + 1), (-1) ^ k * ((Fintype.card ι).choose k : ℤ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι))
  rw [A.ncard_relativelyBoundedRegions_of_inGeneralPosition hA, hm, Nat.add_sub_cancel,
    Int.alternating_sum_range_choose_eq_choose, neg_one_pow_mul_neg_one_pow_mul]

end Real

/-! ### Examples -/

section Examples

/-- The lines `x = 0`, `y = 0` and `x + y = 1` of the real plane are in general position. -/
example (A : Arrangement ℝ (Fin 3) (Fin 2)) (hn : A.normal = ![![1, 0], ![0, 1], ![1, 1]])
    (ho : A.offset = ![0, 0, 1]) : A.InGeneralPosition := by
  refine inGeneralPosition_iff_linearIndepOn_and_flat_eq_empty.2 ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ B := by
      by_contra! h
      simp [eq_univ_of_forall h] at hB
    have hpair (j k : Fin 3) (hjk : j ≠ k) : LinearIndepOn ℝ A.normal {j, k} := by
      rw [LinearIndepOn.pair_iff _ hjk, hn]
      fin_cases j <;> fin_cases k <;> simp_all
    refine (hpair (i + 1) (i + 2) (by fin_cases i <;> decide)).mono fun j hj ↦ ?_
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · have hB' : 3 ≤ #B := by simpa [Nat.lt_iff_add_one_le] using hB
    obtain rfl : B = univ := (card_eq_iff_eq_univ B).1 (by
      have := card_le_univ B
      simp only [Fintype.card_fin] at this ⊢
      omega)
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have h₀ : x 0 = 0 := by
      simpa [hn, ho, dotProduct, Fin.sum_univ_two] using mem_flat.1 hx 0 (mem_univ 0)
    have h₁ : x 1 = 0 := by
      simpa [hn, ho, dotProduct, Fin.sum_univ_two] using mem_flat.1 hx 1 (mem_univ 1)
    have h₂ : x 0 + x 1 = 1 := by
      simpa [hn, ho, dotProduct, Fin.sum_univ_two] using mem_flat.1 hx 2 (mem_univ 2)
    linarith

/-- Three lines in general position in the real plane have seven regions, one of them
relatively bounded. -/
example (A : Arrangement ℝ (Fin 3) (Fin 2)) (hA : A.InGeneralPosition) :
    A.regions.ncard = 7 ∧ A.relativelyBoundedRegions.ncard = 1 := by
  simp [A.ncard_regions_of_inGeneralPosition hA,
    A.ncard_relativelyBoundedRegions_of_inGeneralPosition hA, sum_range_succ]

end Examples

end TauCeti.Arrangement
