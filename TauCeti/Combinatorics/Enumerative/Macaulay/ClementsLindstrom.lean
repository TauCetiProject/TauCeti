/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.StronglyStable
import Mathlib.Combinatorics.Colex

/-!
# The Clements–Lindström theorem

Monomials in the variables `σ`, a finite linearly ordered set, are exponent vectors `u : σ →₀ ℕ`,
and the smallest variable is the largest one in the lexicographic order. Among the sets of
monomials of degree `d` below given bounds on the exponents, the lex segments grow the least: if
the bounds increase along the variables, the products of the members of a lex segment with the
variables that are below the bounds are at most as many as for any set of monomials that is at
least as large. This is the
Clements–Lindström theorem. Without bounds it is Macaulay's combinatorial theorem, from which the
Hilbert function of a homogeneous ideal of a polynomial ring is seen to be that of a lex ideal.
With all bounds equal to `2` the monomials are the squarefree ones, that is, the `d`-subsets of the
variables, and it is the Kruskal–Katona theorem for upper shadows.

Some condition on the bounds is needed: for two variables with bounds `3` and `2`, the lex segment
`{X 0}` has the two products `X 0 ^ 2` and `X 0 * X 1` below the bounds, and `{X 1}` has only
`X 0 * X 1`.

## Main results

* `TauCeti.IsLexSegment.card_filter_monomialUpShadow_le`: the Clements–Lindström theorem.
* `TauCeti.IsLexSegment.card_monomialUpShadow_le`: Macaulay's combinatorial theorem, the case
  without bounds.

## Implementation notes

The proof compresses, as in Mermin–Peeva. A variable `X i` with `e i ≤ 1` does not occur in the
monomials below the bounds, so that setting the bound of a variable to `1` removes this variable.
The induction is on the number of the remaining variables, which stay in the type `σ` throughout.

* A set `A` splits according to the exponent `j` of a variable `X z`. Replacing each part by the lex
  segment of the same size in the other variables does not enlarge the shadow, by the theorem in
  the other variables, and makes the set larger in the colexicographic order on finite sets of
  monomials. So there is a set of the size of `A`, with at most as large a shadow, that is
  compressed: it is not changed by this operation, for any `z`.
* In at least three variables, a compressed set is strongly stable, and the shadows of strongly
  stable sets are counted by Bigatti's formula. Its terms for a lex segment `L` and for a compressed
  set `C` are compared through an exchange argument: the members of `C` outside `L` have smaller
  exponents of the last variable than the members of `L` outside `C`.
* In at most two variables, either `A` is strongly stable and the same comparison applies, or
  multiplication by the two variables gives enough members of the shadow directly.

## References

* G. F. Clements and B. Lindström, *A generalization of a combinatorial theorem of Macaulay*,
  J. Combinatorial Theory 7 (1969), 230–238.
* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), Theorem 2.20
  and its proof.
-/

public section

open Finset Finsupp

namespace TauCeti

variable {σ : Type*} [LinearOrder σ] {e : σ → ℕ∞} {d : ℕ} {z : σ}

omit [LinearOrder σ] in
/-- A variable that occurs in a monomial below the bounds has a bound greater than `1`. -/
private theorem one_lt_of_apply_ne_zero {u : σ →₀ ℕ} (hu : u ∈ boxMonomials e d) {k : σ}
    (hk : u k ≠ 0) : 1 < e k :=
  lt_of_le_of_lt (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk) ((mem_boxMonomials.1 hu).2 k)

/-- `C` is *compressed* in the variable `z`: with each of its members it contains every
lexicographically larger member of `boxMonomials e d` with the same exponent of `X z`. -/
private def IsCompressed (e : σ → ℕ∞) (d : ℕ) (z : σ) (C : Finset (σ →₀ ℕ)) : Prop :=
  ∀ ⦃u v : σ →₀ ℕ⦄, u ∈ C → v ∈ boxMonomials e d → v z = u z → toLex u ≤ toLex v → v ∈ C

/-! ### Strongly stable sets compressed in the last variable -/

section Exchange

variable {C L : Finset (σ →₀ ℕ)}

/-- Let `C` be strongly stable and compressed in the last variable `z`. Then `C` contains, with each
of its members `u`, every lexicographically larger member of the box whose exponent of `X z` is at
most that of `u`. -/
private theorem IsStronglyStable.mem_of_toLex_le (hC : IsStronglyStable e C)
    (hCbox : (C : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (hz : IsCompressed e d z C) (hlast : ∀ i, 1 < e i → i ≤ z) {u v : σ →₀ ℕ} (hu : u ∈ C)
    (hv : v ∈ boxMonomials e d) (huv : toLex u ≤ toLex v) (hvu : v z ≤ u z) : v ∈ C := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hvu
  induction n generalizing v with
  | zero => exact hz hu hv (by omega) huv
  | succ n ih =>
    have hub := mem_boxMonomials.1 (hCbox hu)
    have hvb := mem_boxMonomials.1 hv
    -- write `v` as `X q * w` with `q` before `z` and `u ≤ X z * w`
    obtain ⟨w, q, hqz, hwv, hw⟩ := exists_add_single_eq_and_toLex_le_add_single (z := z)
      (hub.1.trans hvb.1.symm) huv (by omega)
    subst hwv
    have hwz : (w + single q 1 : σ →₀ ℕ) z = w z := by simp [single_eq_of_ne hqz.symm]
    rw [hwz] at hn
    have hwq : (w q : ℕ∞) + 1 < e q := by simpa using hvb.2 q
    have hlt : q < z := (hlast q (lt_of_le_of_lt (by simp) hwq)).lt_of_ne hqz
    have hbox : w + single z 1 ∈ boxMonomials e d :=
      add_single_mem_boxMonomials hv (lt_of_le_of_lt (by exact_mod_cast (by omega)) (hub.2 z))
    exact hC.add_single_mem hlt (ih hbox hw (by simp; omega) (by simp; omega)) hwq

/-- Let `C` be strongly stable and compressed in the last variable `z`, and let `L` be a lex
segment. Then the members of `C` outside `L` have smaller exponents of `X z` than the members of `L`
outside `C`. -/
private theorem IsStronglyStable.apply_lt_apply (hC : IsStronglyStable e C)
    (hCbox : (C : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (hz : IsCompressed e d z C) (hlast : ∀ i, 1 < e i → i ≤ z) (hL : IsLexSegment e d L)
    {u v : σ →₀ ℕ} (hu : u ∈ C \ L) (hv : v ∈ L \ C) : u z < v z := by
  rw [mem_sdiff] at hu hv
  by_contra! h
  refine hv.2 (hC.mem_of_toLex_le hCbox hz hlast hu.1 (hL.subset_boxMonomials hv.1) ?_ h)
  by_contra! hlt
  exact hu.2 (hL.mem_of_toLex_le hv.1 (hCbox hu.1) hlt.le)

variable [Fintype σ]

/-- The Clements–Lindström theorem for a strongly stable set that is compressed in the last
variable, by comparing the terms of Bigatti's formula one by one. -/
private theorem IsStronglyStable.card_filter_monomialUpShadow_le (hC : IsStronglyStable e C)
    (hCbox : (C : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (hz : IsCompressed e d z C) (hlast : ∀ i, 1 < e i → i ≤ z) (hL : IsLexSegment e d L)
    (hcard : #L ≤ #C) :
    #{v ∈ L.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
      #{v ∈ C.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} := by
  rw [hL.isStronglyStable.card_filter_monomialUpShadow, hC.card_filter_monomialUpShadow]
  have hsdiff := card_sdiff_le_card_sdiff_iff.2 hcard
  refine sum_le_sum fun i _ ↦ ?_
  rcases le_or_gt (e i) 1 with hi | hi
  · -- `X i` does not occur, and its term vanishes
    rw [filter_false_of_mem fun u _ h ↦ (h.2.trans_le hi).not_ge (by simp)]
    simp
  rcases (hlast i hi).lt_or_eq with hiz | rfl
  · -- the members of `L` without `X z` lie in `C`
    refine card_le_card fun u hu ↦ ?_
    rw [mem_filter] at hu ⊢
    refine ⟨by_contra fun huC ↦ ?_, hu.2⟩
    have huLC := mem_sdiff.2 ⟨hu.1, huC⟩
    obtain ⟨v, hv⟩ := card_pos.1 ((card_pos.2 ⟨u, huLC⟩).trans_le hsdiff)
    have := hC.apply_lt_apply hCbox hz hlast hL hv huLC
    have huz : u z = 0 := notMem_support_iff.1 fun h ↦ (hu.2.1 z h).not_gt hiz
    omega
  · -- the members of `C \ L` have the smaller exponents of `X i`
    by_cases h : ∃ v ∈ L \ C, (v i : ℕ∞) + 1 < e i
    swap
    · push Not at h
      refine card_le_card fun u hu ↦ ?_
      rw [mem_filter] at hu ⊢
      exact ⟨by_contra fun huC ↦ (h u (mem_sdiff.2 ⟨hu.1, huC⟩)).not_gt hu.2.2, hu.2⟩
    obtain ⟨v, hv, hvi⟩ := h
    -- so if some member of `L \ C` is counted, all members of `C \ L` are
    refine card_sdiff_le_card_sdiff_iff.1 <| (card_le_card fun u hu ↦ ?_).trans <|
      hsdiff.trans <| card_le_card fun u hu ↦ ?_
    · simp only [mem_sdiff, mem_filter] at hu ⊢
      tauto
    · have hui := hC.apply_lt_apply hCbox hz hlast hL hu hv
      rw [mem_sdiff] at hu
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨hu.1, fun j hj ↦ hlast j ?_, lt_of_le_of_lt ?_ hvi⟩,
        fun h ↦ hu.2 (mem_filter.1 h).1⟩
      · exact one_lt_of_apply_ne_zero (hCbox hu.1) (mem_support_iff.1 hj)
      · gcongr

end Exchange

/-! ### Slices -/

section Slice

variable {A B : Finset (σ →₀ ℕ)} {j : ℕ}

/-- The monomials `w` without the variable `X z` such that `X z ^ j * w` lies in `A`. -/
private noncomputable def slice (A : Finset (σ →₀ ℕ)) (z : σ) (j : ℕ) : Finset (σ →₀ ℕ) :=
  {u ∈ A | u z = j}.image (erase z)

private theorem mem_slice {w : σ →₀ ℕ} : w ∈ slice A z j ↔ w z = 0 ∧ w + single z j ∈ A := by
  simp only [slice, mem_image, mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, rfl⟩, rfl⟩
    exact ⟨erase_same, by rwa [erase_add_single]⟩
  · rintro ⟨hw, hA⟩
    refine ⟨_, ⟨hA, by simp [hw]⟩, ?_⟩
    rw [erase_add, erase_single, add_zero, erase_of_notMem_support (by simpa using hw)]

private theorem card_slice : #(slice A z j) = #{u ∈ A | u z = j} := by
  refine card_image_of_injOn fun u hu v hv h ↦ ?_
  rw [mem_coe, mem_filter] at hu hv
  rw [← erase_add_single z u, ← erase_add_single z v, hu.2, hv.2]
  exact congrArg (· + single z j) h

private theorem card_eq_sum_card_slice {N : ℕ} (hN : ∀ u ∈ A, u z < N) :
    #A = ∑ j ∈ range N, #(slice A z j) := by
  simp_rw [card_slice]
  exact card_eq_sum_card_fiberwise fun u hu ↦ by simpa using hN u hu

private theorem card_le_card_of_card_slice_le (h : ∀ j, #(slice A z j) ≤ #(slice B z j)) :
    #A ≤ #B := by
  have hN : ∀ u ∈ A ∪ B, u z < (A ∪ B).sup (· z) + 1 := fun u hu ↦
    Nat.lt_succ_of_le (le_sup (f := (· z)) hu)
  rw [card_eq_sum_card_slice fun u hu ↦ hN u (mem_union_left _ hu),
    card_eq_sum_card_slice fun u hu ↦ hN u (mem_union_right _ hu)]
  exact sum_le_sum fun j _ ↦ h j

/-- A monomial `w` without `X z` lies in the box with the variable `X z` removed exactly when
`X z ^ j * w` lies in the box. -/
private theorem add_single_mem_boxMonomials_iff {w : σ →₀ ℕ} (hj : (j : ℕ∞) < e z) (hd : j ≤ d) :
    w z = 0 ∧ w + single z j ∈ boxMonomials e d ↔
      w ∈ boxMonomials (Function.update e z 1) (d - j) := by
  simp only [mem_boxMonomials, map_add, degree_single]
  constructor
  · rintro ⟨hw, hdeg, hbox⟩
    refine ⟨by omega, fun k ↦ ?_⟩
    rcases eq_or_ne k z with rfl | hk
    · simp [hw]
    · simpa [hk, single_eq_of_ne hk] using hbox k
  · rintro ⟨hdeg, hbox⟩
    have hw : w z = 0 := by simpa using hbox z
    refine ⟨hw, by omega, fun k ↦ ?_⟩
    rcases eq_or_ne k z with rfl | hk
    · simpa [hw] using hj
    · simpa [hk, single_eq_of_ne hk] using hbox k

private theorem slice_subset_boxMonomials (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d) :
    (slice A z j : Set (σ →₀ ℕ)) ⊆ boxMonomials (Function.update e z 1) (d - j) := by
  intro w hw
  obtain ⟨hwz, hwA⟩ := mem_slice.1 hw
  have hbox := mem_boxMonomials.1 (hA hwA)
  refine (add_single_mem_boxMonomials_iff ?_ ?_).1 ⟨hwz, hA hwA⟩
  · simpa [hwz] using hbox.2 z
  · rw [← hbox.1]
    simp

variable [Fintype σ]

/-- A member of the slice of exponent `j` of the shadow either comes from multiplying a member of
the same slice by another variable, or it lies in the slice of exponent `j - 1`. -/
private theorem mem_slice_filter_monomialUpShadow {w : σ →₀ ℕ}
    (hw : w ∈ slice {v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} z j) :
    w ∈ ({v ∈ (slice A z j).monomialUpShadow |
        ∀ i, (v i : ℕ∞) < Function.update e z 1 i} : Finset (σ →₀ ℕ)) ∨
      ∃ k, j = k + 1 ∧ w ∈ slice A z k := by
  obtain ⟨hwz, hw⟩ := mem_slice.1 hw
  obtain ⟨hw, hbox⟩ := mem_filter.1 hw
  obtain ⟨u, hu, i, h⟩ := mem_monomialUpShadow.1 hw
  rcases eq_or_ne i z with rfl | hi
  · right
    have hj : u i + 1 = j := by simpa [hwz] using DFunLike.congr_fun h i
    refine ⟨u i, hj.symm, mem_slice.2 ⟨hwz, ?_⟩⟩
    rw [← hj, single_add, ← add_assoc] at h
    rwa [← add_right_cancel h]
  · left
    have hwi : w i ≠ 0 := by
      have := DFunLike.congr_fun h i
      simp only [add_apply, single_eq_same, single_eq_of_ne hi] at this
      omega
    refine mem_filter.2 ⟨mem_monomialUpShadow.2
      ⟨w - single i 1, mem_slice.2 ⟨by simp [hwz], ?_⟩, i, sub_add_single_one_cancel hwi⟩,
      fun k ↦ ?_⟩
    · rw [← sub_add_single_one_cancel hwi, add_right_comm] at h
      rwa [← add_right_cancel h]
    · rcases eq_or_ne k z with rfl | hk
      · simp [hwz]
      · simpa [hk, single_eq_of_ne hk] using hbox k

private theorem filter_monomialUpShadow_slice_subset (hj : (j : ℕ∞) < e z) :
    ({v ∈ (slice A z j).monomialUpShadow |
        ∀ i, (v i : ℕ∞) < Function.update e z 1 i} : Finset (σ →₀ ℕ)) ⊆
      slice {v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} z j := by
  intro w hw
  obtain ⟨hw, hbox⟩ := mem_filter.1 hw
  have hwz : w z = 0 := by simpa using hbox z
  obtain ⟨u, hu, i, rfl⟩ := mem_monomialUpShadow.1 hw
  refine mem_slice.2 ⟨hwz, mem_filter.2 ⟨?_, fun k ↦ ?_⟩⟩
  · rw [add_right_comm]
    exact add_single_mem_monomialUpShadow (mem_slice.1 hu).2 i
  · rcases eq_or_ne k z with rfl | hk
    · rw [add_apply, hwz]
      simpa using hj
    · simpa [hk, single_eq_of_ne hk] using hbox k

private theorem slice_subset_slice_filter_monomialUpShadow
    (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d) (hj : ((j + 1 : ℕ) : ℕ∞) < e z) :
    slice A z j ⊆ slice {v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} z (j + 1) := by
  intro w hw
  obtain ⟨hwz, hw⟩ := mem_slice.1 hw
  refine mem_slice.2 ⟨hwz, mem_filter.2 ⟨?_, fun k ↦ ?_⟩⟩
  · rw [single_add, ← add_assoc]
    exact add_single_mem_monomialUpShadow hw z
  · rcases eq_or_ne k z with rfl | hk
    · simpa [hwz] using hj
    · simpa [single_eq_of_ne hk] using (mem_boxMonomials.1 (hA hw)).2 k

end Slice

/-! ### Compression -/

section Compression

variable {A : Finset (σ →₀ ℕ)}

/-- The compression of `A` in the variable `X z`: the set whose slices are lex segments of the
sizes of the slices of `A`. -/
private theorem exists_slice_isLexSegment [Finite σ]
    (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d) (z : σ) :
    ∃ B : Finset (σ →₀ ℕ), (B : Set (σ →₀ ℕ)) ⊆ boxMonomials e d ∧
      ∀ j, IsLexSegment (Function.update e z 1) (d - j) (slice B z j) ∧
        #(slice B z j) = #(slice A z j) := by
  have hex (j : ℕ) : ∃ L, IsLexSegment (Function.update e z 1) (d - j) L ∧
      #L = #(slice A z j) := by
    refine exists_isLexSegment_card _ _ ?_
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (slice_subset_boxMonomials hA) (finite_boxMonomials _ _)
  choose L hL hcard using hex
  -- a nonempty `L j` only occurs for exponents `j` of members of `A`
  have hbox {j : ℕ} {w : σ →₀ ℕ} (hw : w ∈ L j) :
      j ≤ d ∧ w z = 0 ∧ w + single z j ∈ boxMonomials e d := by
    obtain ⟨a, ha⟩ := card_pos.1 ((card_pos.2 ⟨w, hw⟩).trans_eq (hcard j))
    obtain ⟨haz, ha⟩ := mem_slice.1 ha
    have ha := mem_boxMonomials.1 (hA ha)
    have hjd : j ≤ d := by
      rw [← ha.1]
      simp
    exact ⟨hjd, (add_single_mem_boxMonomials_iff (by simpa [haz] using ha.2 z) hjd).2
      ((hL j).subset_boxMonomials hw)⟩
  set B := (range (d + 1)).biUnion fun j ↦ (L j).image (· + single z j)
  have hB {v : σ →₀ ℕ} (hv : v ∈ B) : ∃ j, ∃ w ∈ L j, w + single z j = v := by
    simp only [B, mem_biUnion, mem_image] at hv
    obtain ⟨j, -, w, hw, rfl⟩ := hv
    exact ⟨j, w, hw, rfl⟩
  have hslice (j : ℕ) : slice B z j = L j := by
    ext w
    rw [mem_slice]
    constructor
    · rintro ⟨hwz, hwB⟩
      obtain ⟨k, w', hw', h⟩ := hB hwB
      obtain rfl : k = j := by
        simpa [hwz, (hbox hw').2.1] using DFunLike.congr_fun h z
      rwa [← add_right_cancel h]
    · refine fun hw ↦ ⟨(hbox hw).2.1, mem_biUnion.2 ⟨j, ?_, mem_image_of_mem _ hw⟩⟩
      exact mem_range.2 (Nat.lt_succ_of_le (hbox hw).1)
  refine ⟨B, fun v hv ↦ ?_, fun j ↦ hslice j ▸ ⟨hL j, hcard j⟩⟩
  obtain ⟨j, w, hw, rfl⟩ := hB hv
  exact (hbox hw).2.2

/-- A set whose slices in the variable `X z` are lex segments is compressed in `X z`. -/
private theorem isCompressed_of_isLexSegment_slice (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (h : ∀ j, IsLexSegment (Function.update e z 1) (d - j) (slice A z j)) :
    IsCompressed e d z A := by
  intro u v hu hv hvu huv
  have hv' : v.erase z ∈ slice A z (u z) := by
    refine (h (u z)).mem_of_toLex_le (u := u.erase z) (mem_slice.2 ⟨erase_same, ?_⟩)
      ((add_single_mem_boxMonomials_iff ?_ ?_).1 ⟨erase_same, ?_⟩) ?_
    · rwa [erase_add_single]
    · exact (mem_boxMonomials.1 (hA hu)).2 z
    · rw [← (mem_boxMonomials.1 (hA hu)).1]
      exact le_degree z u
    · rwa [← hvu, erase_add_single]
    · refine le_of_add_le_add_right (a := toLex (single z (u z))) ?_
      rwa [← toLex_add, ← toLex_add, erase_add_single, ← hvu, erase_add_single]
  have := (mem_slice.1 hv').2
  rwa [← hvu, erase_add_single] at this

/-- Compression makes a set larger in the colexicographic order on finite sets of monomials. -/
private theorem toColex_le_toColex_of_slice {B : Finset (σ →₀ ℕ)}
    (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (hB : ∀ j, IsLexSegment (Function.update e z 1) (d - j) (slice B z j))
    (hcard : ∀ j, #(slice B z j) = #(slice A z j)) :
    toColex (A.image toLex) ≤ toColex (B.image toLex) := by
  simp only [Colex.toColex_le_toColex, mem_image, not_exists, not_and, forall_exists_index, and_imp]
  rintro _ a ha rfl haB
  have haA' : a.erase z ∈ slice A z (a z) := mem_slice.2 ⟨erase_same, by rwa [erase_add_single]⟩
  have haB' : a.erase z ∉ slice B z (a z) := fun h ↦ by
    refine haB a ?_ rfl
    simpa [erase_add_single] using (mem_slice.1 h).2
  -- the slice of `B` has a member `b` that is not in the slice of `A`, and `b` is larger than `a`
  obtain ⟨b, hbB, hbA⟩ : ∃ b ∈ slice B z (a z), b ∉ slice A z (a z) := by
    by_contra! h
    exact haB' (eq_of_subset_of_card_le h (hcard _).ge ▸ haA')
  refine ⟨_, ⟨b + single z (a z), (mem_slice.1 hbB).2, rfl⟩, fun c hc h ↦ hbA ?_, ?_⟩
  · exact mem_slice.2 ⟨(mem_slice.1 hbB).1, toLex_inj.1 h ▸ hc⟩
  · have hab : toLex (a.erase z) ≤ toLex b := le_of_not_ge fun h ↦
      haB' ((hB _).mem_of_toLex_le hbB (slice_subset_boxMonomials hA haA') h)
    calc toLex a = toLex (a.erase z) + toLex (single z (a z)) := by
          rw [← toLex_add, erase_add_single]
      _ ≤ toLex b + toLex (single z (a z)) := by gcongr
      _ = toLex (b + single z (a z)) := (toLex_add _ _).symm

variable [Fintype σ]

/-- The Clements–Lindström theorem for the bounds `e`, as the statement of an induction. -/
private def ShadowBound (e : σ → ℕ∞) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃A L : Finset (σ →₀ ℕ)⦄, (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d →
    IsLexSegment e d L → #L ≤ #A →
      #{v ∈ L.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
        #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i}

/-- Compression in the variable `X z` does not enlarge the shadow, if the Clements–Lindström theorem
holds with this variable removed. -/
private theorem card_filter_monomialUpShadow_le_of_slice {B : Finset (σ →₀ ℕ)}
    (ih : ShadowBound (Function.update e z 1)) (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (hB : ∀ j, IsLexSegment (Function.update e z 1) (d - j) (slice B z j))
    (hcard : ∀ j, #(slice B z j) = #(slice A z j)) :
    #{v ∈ B.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
      #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} := by
  refine card_le_card_of_card_slice_le (z := z) fun j ↦ ?_
  by_cases hj : (j : ℕ∞) < e z
  swap
  · -- no member of the shadow has an exponent of `X z` that reaches the bound
    rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun w hw ↦ hj ?_)]
    · exact Nat.zero_le _
    · obtain ⟨hwz, hw⟩ := mem_slice.1 hw
      simpa [hwz] using (mem_filter.1 hw).2 z
  have hsame := (ih (slice_subset_boxMonomials hA) (hB j) (hcard j).le).trans
    (card_le_card (filter_monomialUpShadow_slice_subset (A := A) hj))
  -- the slice of the shadow of `B` is the union of two lex segments, so it is one of them
  cases j with
  | zero =>
    refine (card_le_card fun w hw ↦ ?_).trans hsame
    simpa using mem_slice_filter_monomialUpShadow hw
  | succ j =>
    have hprev : #(slice B z j) ≤
        #(slice {v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} z (j + 1)) :=
      (hcard j).le.trans (card_le_card (slice_subset_slice_filter_monomialUpShadow hA hj))
    have hsub : slice {v ∈ B.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} z (j + 1) ⊆
        {v ∈ (slice B z (j + 1)).monomialUpShadow |
          ∀ i, (v i : ℕ∞) < Function.update e z 1 i} ∪ slice B z j := fun w hw ↦ by
      rcases mem_slice_filter_monomialUpShadow hw with h | ⟨k, hk, h⟩
      · exact mem_union_left _ h
      · obtain rfl : j = k := by omega
        exact mem_union_right _ h
    refine (card_le_card hsub).trans ?_
    rcases (slice B z (j + 1)).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · simpa [h0] using hprev
    have hjd : j + 1 ≤ d := by
      obtain ⟨a, ha⟩ := card_pos.1 ((card_pos.2 ⟨w, hw⟩).trans_eq (hcard _))
      rw [← (mem_boxMonomials.1 (hA (mem_slice.1 ha).2)).1]
      simp
    have hlex := (hB (j + 1)).filter_monomialUpShadow
    rw [show d - (j + 1) + 1 = d - j by omega] at hlex
    rcases hlex.subset_or_subset (hB j) with h | h
    · rwa [union_eq_right.2 h]
    · rwa [union_eq_left.2 h]

/-- Among the sets of monomials of the size of `A` whose shadow is at most as large as that of `A`,
there is one that is compressed in every variable. -/
private theorem exists_isCompressed
    (ih : ∀ z, 1 < e z → ShadowBound (Function.update e z 1))
    (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d) :
    ∃ C : Finset (σ →₀ ℕ), (C : Set (σ →₀ ℕ)) ⊆ boxMonomials e d ∧ #C = #A ∧
      #{v ∈ C.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
        #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ∧
      ∀ z, 1 < e z → IsCompressed e d z C := by
  -- take the largest such set in the colexicographic order
  set F : Finset (Finset (σ →₀ ℕ)) := {C ∈ (finite_boxMonomials e d).toFinset.powerset | #C = #A ∧
    #{v ∈ C.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
      #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i}}
  have hF {C : Finset (σ →₀ ℕ)} : C ∈ F ↔ (C : Set (σ →₀ ℕ)) ⊆ boxMonomials e d ∧ #C = #A ∧
      #{v ∈ C.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
        #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} := by
    simp only [F, mem_filter, mem_powerset, Set.Finite.subset_toFinset]
  obtain ⟨C, hC, hmax⟩ := F.exists_max_image (fun C ↦ toColex (C.image toLex))
    ⟨A, hF.2 ⟨hA, rfl, le_rfl⟩⟩
  obtain ⟨hCbox, hCcard, hCA⟩ := hF.1 hC
  refine ⟨C, hCbox, hCcard, hCA, fun z hz ↦ ?_⟩
  obtain ⟨B, hBbox, hB⟩ := exists_slice_isLexSegment hCbox z
  have hBC : #B = #C :=
    (card_le_card_of_card_slice_le fun j ↦ (hB j).2.le).antisymm
      (card_le_card_of_card_slice_le fun j ↦ (hB j).2.ge)
  have hBF : B ∈ F := hF.2 ⟨hBbox, hBC.trans hCcard,
    (card_filter_monomialUpShadow_le_of_slice (ih z hz) hCbox (fun j ↦ (hB j).1)
      fun j ↦ (hB j).2).trans hCA⟩
  have heq := (toColex_le_toColex_of_slice hCbox (fun j ↦ (hB j).1) fun j ↦ (hB j).2).antisymm
    (hmax B hBF)
  obtain rfl : C = B := image_injective toLex.injective (toColex_inj.1 heq)
  exact isCompressed_of_isLexSegment_slice hCbox fun j ↦ (hB j).1

end Compression

/-! ### Monomials in two variables -/

section Pair

/-- In two variables, the degree of a monomial is the sum of its two exponents. -/
private theorem apply_add_apply_eq {i j : σ} (hij : i ≠ j) (hvar : ∀ k, 1 < e k → k = i ∨ k = j)
    {u : σ →₀ ℕ} (hu : u ∈ boxMonomials e d) : u i + u j = d := by
  have hsub : u.support ⊆ {i, j} := fun k hk ↦ by
    simpa using hvar k (one_lt_of_apply_ne_zero hu (mem_support_iff.1 hk))
  rw [← (mem_boxMonomials.1 hu).1, degree_apply, sum_subset hsub (by simp), sum_pair hij]

/-- In two variables, a monomial of degree `d` is determined by one of its exponents. -/
private theorem eq_of_apply_eq {i j : σ} (hvar : ∀ k, 1 < e k → k = i ∨ k = j) {u v : σ →₀ ℕ}
    (hu : u ∈ boxMonomials e d) (hv : v ∈ boxMonomials e d) (h : u j = v j) : u = v := by
  ext k
  rcases eq_or_ne k j with rfl | hkj
  · exact h
  by_cases hk : 1 < e k
  · obtain rfl := (hvar k hk).resolve_right hkj
    have := apply_add_apply_eq hkj hvar hu
    have := apply_add_apply_eq hkj hvar hv
    omega
  · rw [by_contra fun h ↦ hk (one_lt_of_apply_ne_zero hu h),
      by_contra fun h ↦ hk (one_lt_of_apply_ne_zero hv h)]

end Pair

/-! ### The theorem -/

section Main

variable [Fintype σ] {A L : Finset (σ →₀ ℕ)}

/-- In at least three variables, a set that is compressed in every variable is strongly stable. -/
private theorem isStronglyStable_of_isCompressed (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (h3 : 2 < #{i | 1 < e i}) (hz : ∀ z, 1 < e z → IsCompressed e d z A) :
    IsStronglyStable e A := by
  refine ⟨fun u hu ↦ (mem_boxMonomials.1 (hA hu)).2, fun w i j hij hw hi ↦ ?_⟩
  -- compress in a variable different from the two that are exchanged
  obtain ⟨z, hz', hzij⟩ :=
    exists_mem_notMem_of_card_lt_card ((card_le_two (a := i) (b := j)).trans_lt h3)
  simp only [mem_filter, mem_univ, true_and] at hz'
  simp only [mem_insert, mem_singleton, not_or] at hzij
  refine hz z hz' hw (add_single_mem_boxMonomials (hA hw) hi) ?_ ?_
  · simp [single_eq_of_ne hzij.1, single_eq_of_ne hzij.2]
  · rw [toLex_add, toLex_add]
    exact add_le_add_right (Lex.single_le_iff.2 hij.le) _

/-- In two variables, the shadow of a lex segment has at most one member more than the segment, and
at most as many members as the segment if the exponent of the first variable can reach its
bound. -/
private theorem card_filter_monomialUpShadow_le_card_add {i j : σ} (hij : i < j)
    (hvar : ∀ k, 1 < e k → k = i ∨ k = j) (hL : IsLexSegment e d L) :
    #{v ∈ L.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
      #L + if (d : ℕ∞) + 1 < e i then 1 else 0 := by
  rw [hL.isStronglyStable.card_filter_monomialUpShadow,
    sum_eq_add i j hij.ne ?_ (by simp) (by simp), add_comm]
  · refine add_le_add (card_filter_le _ _) ?_
    -- only `X i ^ d` contributes to the term of the variable `X i`
    have hpow {u : σ →₀ ℕ} (hu : u ∈ L) (hui : ∀ k ∈ u.support, k ≤ i) : u j = 0 ∧ u i = d := by
      have huj : u j = 0 := notMem_support_iff.1 fun h ↦ (hui j h).not_gt hij
      have := apply_add_apply_eq hij.ne hvar (hL.subset_boxMonomials hu)
      exact ⟨huj, by omega⟩
    split_ifs with hd
    · refine card_le_one.2 fun u hu v hv ↦ ?_
      rw [mem_filter] at hu hv
      exact eq_of_apply_eq hvar (hL.subset_boxMonomials hu.1) (hL.subset_boxMonomials hv.1)
        ((hpow hu.1 hu.2.1).1.trans (hpow hv.1 hv.2.1).1.symm)
    · refine (card_eq_zero.2 (filter_false_of_mem fun u hu h ↦ hd ?_)).le
      rw [← (hpow hu h.1).2]
      exact h.2
  · intro k _ hk
    refine card_eq_zero.2 (filter_false_of_mem fun u _ h ↦ ?_)
    have := hvar k (lt_of_le_of_lt (by simp) h.2)
    tauto

/-- In two variables, the shadow of a set `A` that is not strongly stable has more members than
there are members of `A` whose product with the second variable is below the bounds. -/
private theorem card_filter_lt_card_filter_monomialUpShadow {i j : σ} (hij : i < j)
    (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d) {w : σ →₀ ℕ} (hw : w + single j 1 ∈ A)
    (hi : (w i : ℕ∞) + 1 < e i) (hwA : w + single i 1 ∉ A) :
    #{u ∈ A | (u j : ℕ∞) + 1 < e j} < #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} := by
  have hmem {u : σ →₀ ℕ} {k : σ} (hu : u ∈ A) (hk : (u k : ℕ∞) + 1 < e k) :
      u + single k 1 ∈
        ({v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} : Finset (σ →₀ ℕ)) := by
    refine mem_filter.2 ⟨add_single_mem_monomialUpShadow hu k, fun l ↦ ?_⟩
    rcases eq_or_ne l k with rfl | hl
    · simpa using hk
    · simpa [single_eq_of_ne hl] using (mem_boxMonomials.1 (hA hu)).2 l
  -- `X i * X j * w` is not the product of `X j` and a member of `A`
  rw [← card_image_of_injective _ (add_left_injective (single j 1))]
  refine card_lt_card ((ssubset_iff_of_subset fun v hv ↦ ?_).2
    ⟨w + single j 1 + single i 1, hmem hw (by simpa [single_eq_of_ne hij.ne] using hi), fun h ↦ ?_⟩)
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    rw [mem_filter] at hu
    exact hmem hu.1 hu.2
  · obtain ⟨u, hu, h⟩ := mem_image.1 h
    rw [add_right_comm] at h
    exact hwA (add_right_cancel h ▸ (mem_filter.1 hu).1)

/-- The case of two variables, for a set that is not strongly stable. -/
private theorem card_filter_monomialUpShadow_le_of_pair {i j : σ} (hij : i < j) (heij : e i ≤ e j)
    (hvar : ∀ k, 1 < e k → k = i ∨ k = j) (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (hL : IsLexSegment e d L) (hcard : #L ≤ #A) {w : σ →₀ ℕ} (hw : w + single j 1 ∈ A)
    (hi : (w i : ℕ∞) + 1 < e i) (hwA : w + single i 1 ∉ A) :
    #{v ∈ L.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
      #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} := by
  have hLs := card_filter_monomialUpShadow_le_card_add hij hvar hL
  have hAs := card_filter_lt_card_filter_monomialUpShadow hij hA hw hi hwA
  split_ifs at hLs with hd
  · -- every member of `A` can be multiplied by `X j`
    rw [filter_true_of_mem fun u hu ↦ ?_] at hAs
    · omega
    · refine lt_of_le_of_lt ?_ (hd.trans_le heij)
      have hud := (le_degree j u).trans_eq (mem_boxMonomials.1 (hA hu)).1
      gcongr
  · -- at most one member of `A` cannot be multiplied by `X j`
    have hone : #{u ∈ A | ¬ (u j : ℕ∞) + 1 < e j} ≤ 1 := by
      have hle {u v : σ →₀ ℕ} (hu : ¬ (u j : ℕ∞) + 1 < e j) (hv : v ∈ A) : v j ≤ u j := by
        have := ((mem_boxMonomials.1 (hA hv)).2 j).trans_le (not_lt.1 hu)
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      refine card_le_one.2 fun u hu v hv ↦ ?_
      rw [mem_filter] at hu hv
      exact eq_of_apply_eq hvar (hA hu.1) (hA hv.1) ((hle hv.2 hu.1).antisymm (hle hu.2 hv.1))
    have := card_filter_add_card_filter_not (s := A) fun u ↦ (u j : ℕ∞) + 1 < e j
    omega

/-- The Clements–Lindström theorem when at most two variables occur. -/
private theorem card_filter_monomialUpShadow_le_of_card_le_two (he : MonotoneOn e {i | 1 < e i})
    (h2 : #{i | 1 < e i} ≤ 2) {z : σ} (hz : 1 < e z) (hlast : ∀ i, 1 < e i → i ≤ z)
    (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d) (hL : IsLexSegment e d L) (hcard : #L ≤ #A) :
    #{v ∈ L.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
      #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} := by
  by_cases hst : IsStronglyStable e A
  · -- the last exponent determines the monomial, so `A` is compressed in the last variable
    refine hst.card_filter_monomialUpShadow_le hA (fun u v hu hv hvu _ ↦ ?_) hlast hL hcard
    have : Nonempty σ := ⟨z⟩
    obtain ⟨y, hy⟩ := card_le_one_iff_subset_singleton.1
      (show #(({i | 1 < e i} : Finset σ).erase z) ≤ 1 by
        rw [card_erase_of_mem (by simpa using hz)]
        omega)
    rwa [eq_of_apply_eq (i := y) (j := z) (fun k hk ↦ ?_) hv (hA hu) hvu]
    by_contra! hne
    exact hne.1 (by simpa using hy (by simpa using ⟨hne.2, hk⟩))
  · -- there are exactly two variables, and an exchange of them leaves `A`
    obtain ⟨w, i, j, hij, hw, hi, hwA⟩ : ∃ w i j, i < j ∧ w + single j 1 ∈ A ∧
        (w i : ℕ∞) + 1 < e i ∧ w + single i 1 ∉ A := by
      by_contra! h
      exact hst ⟨fun u hu ↦ (mem_boxMonomials.1 (hA hu)).2, fun w i j hij hw hi ↦ h w i j hij hw hi⟩
    have hi1 : 1 < e i := lt_of_le_of_lt (by simp) hi
    have hj1 : 1 < e j := one_lt_of_apply_ne_zero (hA hw) (by simp)
    refine card_filter_monomialUpShadow_le_of_pair hij (he hi1 hj1 hij.le) (fun k hk ↦ ?_)
      hA hL hcard hw hi hwA
    have heq : ({i, j} : Finset σ) = ({i | 1 < e i} : Finset σ) :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, hi1, hj1])
        (h2.trans_eq (card_pair hij.ne).symm)
    simpa using heq.ge (by simpa using hk)

/-- The Clements–Lindström theorem, by induction on the number of variables that occur. -/
private theorem shadowBound (he : MonotoneOn e {i | 1 < e i}) : ShadowBound e := by
  induction h : #{i | 1 < e i} using Nat.strong_induction_on generalizing e with
  | _ n ih =>
  subst h
  intro d A L hA hL hcard
  rcases ({i | 1 < e i} : Finset σ).eq_empty_or_nonempty with h0 | hne
  · -- no variable occurs, and the shadow of `L` has no member below the bounds
    rw [card_eq_zero.2 (filter_false_of_mem fun v hv hbox ↦ ?_)]
    · exact Nat.zero_le _
    obtain ⟨u, -, i, rfl⟩ := mem_monomialUpShadow.1 hv
    have : i ∈ ({i | 1 < e i} : Finset σ) := by
      simpa using lt_of_le_of_lt (by simp) (hbox i)
    simp [h0] at this
  have hz : 1 < e (max' _ hne) := by simpa using max'_mem _ hne
  have hlast (i : σ) (hi : 1 < e i) : i ≤ max' _ hne := le_max' _ _ (by simpa using hi)
  rcases le_or_gt #{i | 1 < e i} 2 with h2 | h3
  · exact card_filter_monomialUpShadow_le_of_card_le_two he h2 hz hlast hA hL hcard
  -- the theorem holds with a variable `X z` removed
  have ih (z : σ) (hz : 1 < e z) : ShadowBound (Function.update e z 1) := by
    have hupd {k : σ} (hk : 1 < Function.update e z 1 k) :
        1 < e k ∧ Function.update e z 1 k = e k := by
      rcases eq_or_ne k z with rfl | hkz
      · simp at hk
      · simpa [hkz] using hk
    refine ih _ (card_lt_card ((ssubset_iff_of_subset fun k hk ↦ ?_).2 ⟨z, ?_, ?_⟩)) ?_ rfl
    · simpa using (hupd (by simpa using hk)).1
    · simpa using hz
    · simp
    · intro k hk l hl hkl
      rw [(hupd hk).2, (hupd hl).2]
      exact he (hupd hk).1 (hupd hl).1 hkl
  obtain ⟨C, hC, hCA, hle, hcomp⟩ := exists_isCompressed ih hA
  exact ((isStronglyStable_of_isCompressed hC h3 hcomp).card_filter_monomialUpShadow_le hC
    (hcomp _ hz) hlast hL (hcard.trans_eq hCA.symm)).trans hle

/-- The **Clements–Lindström theorem**. Suppose that the bounds `e` increase along the variables
whose bound is greater than `1`; the other variables do not occur in the monomials below the bounds.
Then among the sets of monomials of degree `d` below the bounds, a lex segment `L` has the smallest
upper shadow below the bounds: it has at most as many members as that of any set `A` with at least
as many members as `L`. For bounds that increase along all the variables, use
`Monotone.monotoneOn`. -/
theorem IsLexSegment.card_filter_monomialUpShadow_le (hL : IsLexSegment e d L)
    (he : MonotoneOn e {i | 1 < e i}) (hA : (A : Set (σ →₀ ℕ)) ⊆ boxMonomials e d)
    (hcard : #L ≤ #A) :
    #{v ∈ L.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} ≤
      #{v ∈ A.monomialUpShadow | ∀ i, (v i : ℕ∞) < e i} :=
  shadowBound he hA hL hcard

/-- **Macaulay's combinatorial theorem**: among the sets of monomials of degree `d`, a lex segment
has the smallest upper shadow, compared with every set that has at least as many members. -/
theorem IsLexSegment.card_monomialUpShadow_le (hL : IsLexSegment ⊤ d L)
    (hA : ∀ u ∈ A, u.degree = d) (hcard : #L ≤ #A) :
    #L.monomialUpShadow ≤ #A.monomialUpShadow := by
  simpa using hL.card_filter_monomialUpShadow_le (monotone_const.monotoneOn _)
    (fun u hu ↦ by simpa using hA u hu) hcard

end Main

end TauCeti
