/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Leading coefficient pairs of two flags

A vector common to two flags spanned by ordered families can be represented in both families.
To test whether prescribed leading coefficients can occur, it suffices to compare the two
leading terms against linear forms killing all the earlier vectors of both families; over any
semiring, such a form compares the leading terms of a common vector
(`TauCeti.PairOccursInColumnsAt.mul_apply_eq`). For
consecutive steps, those linear forms kill every term in a shifted relation except the new
leading terms. This permits lifting coefficient pairs without choosing bases for the flag
intersections.

A relation between the two families with nonzero coefficients has a leading pair, at the largest
index where a coefficient is nonzero (`TauCeti.exists_pairOccursInColumnsAt_of_sum_eq`). Over `Fin`,
a pair that passes from each index to the next occurs at every later index: this is
`Fin.monotone_iff_le_succ` for the predicate `fun i ↦ PairOccursInColumnsAt v w i a b`.

If pairs with unit leading coefficients occur at every index from `j` on, descending induction
prescribes the coefficients of a common vector from `j` on
(`TauCeti.exists_sum_eq_and_apply_eq_of_pairOccursInColumnsAt`). This induction is adapted from
`New.Filling.exists_frameImage_eq_of_pairOccursAt` in `src/New/Spanning/Unfolding/Link.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean.

The dual test and shift are the algebraic steps in `pairOccursInColumnsAt_of_forall_mul_vecMul_eq`
and `pairOccursAt_succ` in lsernau/grh-lean, `New/Spanning/Unfolding/Climbing.lean` at `72fead1`.
The leading pair of a relation is adapted from `New.IsTopIndex`, `New.exists_isTopIndex` and
`New.IsTopIndex.ne_zero_or_ne_zero` in `src/New/Spanning/Unfolding/Climbing.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. `TauCeti.PairOccursInColumnsAt.mul_apply_eq` is adapted from
`New.PairOccursAt.frameImage_mul_eq` in `src/New/Spanning/Unfolding/SquareExpansion.lean` of the
same repository at the same commit.
-/

public section

open Finset Submodule

namespace TauCeti

variable {K V ι : Type*} [PartialOrder ι] [LocallyFiniteOrderBot ι]

section Semiring

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- The two initial segments of `v` and `w` through `j` have a common vector with coefficients
`a` and `b` at `j`, respectively. The earlier coefficients are unrestricted. -/
def PairOccursInColumnsAt (v w : ι → V) (j : ι) (a b : K) : Prop :=
  ∃ x y : ι → K,
    (∑ i ∈ Iio j, x i • v i) + a • v j = (∑ i ∈ Iio j, y i • w i) + b • w j

/-- A leading pair occurs exactly when the two leading terms can be completed to the same
vector using coefficients at indices strictly below `j`. -/
theorem pairOccursInColumnsAt_iff {v w : ι → V} {j : ι} {a b : K} :
    PairOccursInColumnsAt v w j a b ↔
      ∃ x y : ι → K,
        (∑ i ∈ Iio j, x i • v i) + a • v j = (∑ i ∈ Iio j, y i • w i) + b • w j := .rfl

/-- A common vector of the two flags is one of the flags read in the other order. -/
theorem PairOccursInColumnsAt.symm {v w : ι → V} {j : ι} {a b : K}
    (h : PairOccursInColumnsAt v w j a b) :
    PairOccursInColumnsAt w v j b a :=
  let ⟨x, y, hxy⟩ := pairOccursInColumnsAt_iff.1 h
  pairOccursInColumnsAt_iff.2 ⟨y, x, hxy.symm⟩

/-- A linear map carries a common vector of two flags to a common vector of their images. -/
theorem PairOccursInColumnsAt.map {W : Type*} [AddCommMonoid W] [Module K W] {v w : ι → V}
    {j : ι} {a b : K} (L : V →ₗ[K] W) (h : PairOccursInColumnsAt v w j a b) :
    PairOccursInColumnsAt (L ∘ v) (L ∘ w) j a b := by
  obtain ⟨x, y, hxy⟩ := pairOccursInColumnsAt_iff.1 h
  exact pairOccursInColumnsAt_iff.2 ⟨x, y, by
    simpa only [Function.comp_apply, map_add, map_sum, map_smul] using congrArg L hxy⟩

/-- A linear form that kills the earlier vectors of both families compares the leading terms of a
common vector: `a ℓ(v j) = b ℓ(w j)`. -/
theorem PairOccursInColumnsAt.mul_apply_eq {v w : ι → V} {j : ι} {a b : K}
    (h : PairOccursInColumnsAt v w j a b) (ℓ : V →ₗ[K] K) (hv : ∀ i < j, ℓ (v i) = 0)
    (hw : ∀ i < j, ℓ (w i) = 0) :
    a * ℓ (v j) = b * ℓ (w j) := by
  obtain ⟨x, y, h_ℓ⟩ := pairOccursInColumnsAt_iff.1 (h.map ℓ)
  simp only [Function.comp_apply, smul_eq_mul] at h_ℓ
  rwa [Finset.sum_eq_zero fun i hi ↦ by rw [hv i (Finset.mem_Iio.1 hi), mul_zero],
    Finset.sum_eq_zero fun i hi ↦ by rw [hw i (Finset.mem_Iio.1 hi), mul_zero], zero_add,
    zero_add] at h_ℓ

end Semiring

section Ring

variable [Ring K] [AddCommGroup V] [Module K V]

/-- Leading coefficients can be realized precisely when the difference of the leading terms
lies in the sum of the two earlier spans. -/
theorem pairOccursInColumnsAt_iff_sub_mem_span {v w : ι → V} {j : ι} {a b : K} :
    PairOccursInColumnsAt v w j a b ↔
      a • v j - b • w j ∈ span K (v '' Set.Iio j ∪ w '' Set.Iio j) := by
  have hspan (z : ι → V) (u : V) :
      u ∈ span K (z '' Set.Iio j) ↔ ∃ c : ι → K, ∑ i ∈ Iio j, c i • z i = u := by
    simpa only [Finset.coe_Iio] using
      (mem_span_image_finset_iff_exists_fun' (R := K) (v := z) (x := u) (s := Iio j))
  rw [span_union]
  constructor
  · rintro ⟨x, y, h⟩
    have hx := (hspan v _).2 ⟨x, rfl⟩
    have hy := (hspan w _).2 ⟨y, rfl⟩
    have he : a • v j - b • w j = (∑ i ∈ Iio j, y i • w i) - ∑ i ∈ Iio j, x i • v i := by
      calc
        _ = ((∑ i ∈ Iio j, x i • v i) + a • v j) -
            (∑ i ∈ Iio j, x i • v i) - b • w j := by abel
        _ = _ := by rw [h]; abel
    rw [he]
    exact mem_sup.mpr ⟨-_, neg_mem hx, _, hy, by abel⟩
  · intro h
    obtain ⟨u, hu, t, ht, he⟩ := mem_sup.mp h
    obtain ⟨x, hx⟩ := (hspan v _).1 (neg_mem hu)
    obtain ⟨y, hy⟩ := (hspan w _).1 ht
    exact ⟨x, y, by rw [hx, hy, eq_add_of_sub_eq he.symm]; abel⟩

/-- A common vector of two flags survives a unitriangular change of the first family: if each
`v i - v' i` with `i ≤ j` lies in the span of the earlier `v'`, a pair occurring for `v` and `w`
occurs for `v'` and `w`. -/
theorem PairOccursInColumnsAt.of_sub_mem_span {v v' w : ι → V} {j : ι} {a b : K}
    (h : PairOccursInColumnsAt v w j a b)
    (hv : ∀ i ≤ j, v i - v' i ∈ span K (v' '' Set.Iio i)) :
    PairOccursInColumnsAt v' w j a b := by
  rw [pairOccursInColumnsAt_iff_sub_mem_span, span_union] at h ⊢
  -- The earlier vectors of `v` and of `v'` span the same submodule.
  have hspan := Submodule.span_image_Iio_eq_span_image_Iio (R := K) j
    fun i hi ↦ hv i hi.le
  rw [hspan] at h
  have hsub : a • v' j - b • w j = (a • v j - b • w j) - a • (v j - v' j) := by
    rw [smul_sub]
    abel
  rw [hsub]
  exact sub_mem h (smul_mem _ _ (mem_sup_left (hv j le_rfl)))

end Ring

section Semiring

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- For finite index types, a leading pair is witnessed by a relation between full coordinate
vectors, both supported on the closed initial segment. -/
theorem pairOccursInColumnsAt_iff_exists_sum_eq [Fintype ι] {v w : ι → V} {j : ι} {a b : K} :
    PairOccursInColumnsAt v w j a b ↔
      ∃ x y : ι → K, (∑ i, x i • v i) = (∑ i, y i • w i) ∧ x j = a ∧ y j = b ∧
        ∀ i, ¬ i ≤ j → x i = 0 ∧ y i = 0 := by
  classical
  have hsum (z : ι → V) (x : ι → K) (hx : ∀ i, ¬ i ≤ j → x i = 0) :
      (∑ i, x i • z i) = (∑ i ∈ Iio j, x i • z i) + x j • z j := by
    rw [sum_Iio_add_eq_sum_Iic]
    exact (sum_subset (subset_univ (Iic j)) fun i _ hi ↦ by
      rw [hx i (fun h ↦ hi (mem_Iic.mpr h)), zero_smul]).symm
  let extend (x : ι → K) (c : K) (i : ι) : K := if i = j then c else if i < j then x i else 0
  have hzero x c i (hi : ¬ i ≤ j) : extend x c i = 0 := by
    have hne : i ≠ j := fun h ↦ hi h.le
    have hlt : ¬ i < j := fun h ↦ hi h.le
    simp [extend, hne, hlt]
  have hext (z : ι → V) (x : ι → K) (c : K) :
      (∑ i, extend x c i • z i) = (∑ i ∈ Iio j, x i • z i) + c • z j := by
    have hj : extend x c j = c := by simp [extend]
    rw [hsum z _ (hzero x c), hj]
    congr 1
    exact sum_congr rfl fun i hi ↦ by
      have hij := mem_Iio.mp hi
      simp [extend, hij, hij.ne]
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨extend x a, extend y b, ?_, by simp [extend], by simp [extend],
      fun i hi ↦ ⟨hzero x a i hi, hzero y b i hi⟩⟩
    rwa [hext, hext]
  · rintro ⟨x, y, h, hx, hy, hz⟩
    refine ⟨x, y, ?_⟩
    simpa only [hsum v x (fun i hi ↦ (hz i hi).1), hsum w y (fun i hi ↦ (hz i hi).2),
      hx, hy] using h

end Semiring

section Field

variable [Field K] [AddCommGroup V] [Module K V]

/-- A leading pair occurs if and only if all linear forms vanishing on both earlier
segments give the same value on the two prescribed leading terms. -/
theorem pairOccursInColumnsAt_iff_forall_dual_apply_eq {v w : ι → V} {j : ι} {a b : K} :
    PairOccursInColumnsAt v w j a b ↔
      ∀ ℓ : Module.Dual K V, (∀ i < j, ℓ (v i) = 0) → (∀ i < j, ℓ (w i) = 0) →
        a * ℓ (v j) = b * ℓ (w j) := by
  rw [pairOccursInColumnsAt_iff_sub_mem_span,
    ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  have hann (ℓ : Module.Dual K V) :
      ℓ ∈ (span K (v '' Set.Iio j ∪ w '' Set.Iio j)).dualAnnihilator ↔
        (∀ i < j, ℓ (v i) = 0) ∧ (∀ i < j, ℓ (w i) = 0) := by
    rw [← SetLike.mem_coe, coe_dualAnnihilator_span, Set.mem_ofPred_eq, Set.union_subset_iff]
    simp only [Set.subset_def, SetLike.mem_coe, LinearMap.mem_ker, Set.forall_mem_image,
      Set.mem_Iio]
  simp only [hann, and_imp, map_sub, map_smul, smul_eq_mul, sub_eq_zero]

variable {n : ℕ} {v w : Fin (n + 1) → V} {a b : K}

/-- A pair occurring at `j.castSucc` also occurs at `j.succ` if, for every common relation
supported through `j.castSucc`, shifting it by one gives equal values under every linear form
vanishing on both prefixes through `j.castSucc`. The shift drops the zero coefficient at the
last index. -/
theorem PairOccursInColumnsAt.succ_of_forall_dual_apply_shift_eq {j : Fin n}
    (h : PairOccursInColumnsAt v w j.castSucc a b)
    (hshift : ∀ (x y : Fin (n + 1) → K), (∑ i, x i • v i) = (∑ i, y i • w i) →
      (∀ i > j.castSucc, x i = 0 ∧ y i = 0) →
      ∀ ℓ : Module.Dual K V, (∀ i < j.succ, ℓ (v i) = 0) → (∀ i < j.succ, ℓ (w i) = 0) →
        (∑ i : Fin n, x i.castSucc * ℓ (v i.succ)) = ∑ i : Fin n, y i.castSucc * ℓ (w i.succ)) :
    PairOccursInColumnsAt v w j.succ a b := by
  obtain ⟨x, y, hxy, hx, hy, hz⟩ := pairOccursInColumnsAt_iff_exists_sum_eq.mp h
  refine pairOccursInColumnsAt_iff_forall_dual_apply_eq.mpr fun ℓ hv hw ↦ ?_
  have hs (z : Fin (n + 1) → V) (c : Fin (n + 1) → K)
      (hc : ∀ i > j.castSucc, c i = 0) (hℓ : ∀ i < j.succ, ℓ (z i) = 0) :
      (∑ i : Fin n, c i.castSucc * ℓ (z i.succ)) = c j.castSucc * ℓ (z j.succ) := by
    apply Fintype.sum_eq_single j
    intro i hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [hℓ _ (Fin.succ_lt_succ_iff.mpr hlt), mul_zero]
    · rw [hc _ (Fin.castSucc_lt_castSucc_iff.mpr hgt), zero_mul]
  have htest := hshift x y hxy (fun i hi ↦ hz i hi.not_ge) ℓ hv hw
  rwa [hs v x (fun i hi ↦ (hz i hi.not_ge).1) hv,
    hs w y (fun i hi ↦ (hz i hi.not_ge).2) hw, hx, hy] at htest

end Field

section Prescribe

variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {n : ℕ} {v w : Fin n → V}

/-- If at every index `k ≥ j` a pair occurs for `v` and `w` whose leading coefficient on the side
of `w` is a unit, then a common vector of the spans of `v` and `w` can be found whose coefficients
in `w` are prescribed from `j` on. If the prescribed coefficients vanish from some index `m` on, so
do the coefficients of this vector in both families. -/
theorem exists_sum_eq_and_apply_eq_of_pairOccursInColumnsAt {j : ℕ} {a b : Fin n → K}
    (h : ∀ k : Fin n, j ≤ k → PairOccursInColumnsAt v w k (a k) (b k))
    (hb : ∀ k : Fin n, j ≤ k → IsUnit (b k)) (z : Fin n → K) :
    ∃ x y : Fin n → K, ∑ i, x i • v i = ∑ i, y i • w i ∧
      (∀ k : Fin n, j ≤ k → y k = z k) ∧
      ∀ m : ℕ, (∀ k : Fin n, m ≤ k → z k = 0) →
        ∀ k : Fin n, m ≤ k → x k = 0 ∧ y k = 0 := by
  -- Descending induction on `k`: the coefficients at the indices `i ≥ k` are corrected one by one
  -- by a multiple of the pair at `i`, which has no coefficients above `i`. The multiple is `0` as
  -- long as the prescribed coefficients vanish.
  suffices H : ∀ k : Fin (n + 1), ∃ x y : Fin n → K, ∑ i, x i • v i = ∑ i, y i • w i ∧
      (∀ i : Fin n, k ≤ i.castSucc → j ≤ i → y i = z i) ∧
      ∀ m : ℕ, (∀ i : Fin n, m ≤ i → z i = 0) →
        ∀ i : Fin n, m ≤ i → x i = 0 ∧ y i = 0 by
    obtain ⟨x, y, hxy, H, H0⟩ := H 0
    exact ⟨x, y, hxy, fun i hi ↦ H i (Fin.zero_le _) hi, H0⟩
  intro k
  induction k using Fin.reverseInduction with
  | last => exact ⟨0, 0, by simp, fun i hi ↦ absurd hi (not_le.2 i.castSucc_lt_last), by simp⟩
  | cast k ih =>
    obtain ⟨x, y, hxy, H, H0⟩ := ih
    by_cases hk : j ≤ k
    · obtain ⟨X, Y, hXY, -, hYk, habove⟩ := pairOccursInColumnsAt_iff_exists_sum_eq.1 (h k hk)
      set t := (z k - y k) * ↑(hb k hk).unit⁻¹
      refine ⟨x + t • X, y + t • Y, ?_, fun i hki hi ↦ ?_, fun m hm i hi ↦ ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, sum_add_distrib,
          ← smul_sum, hxy, hXY]
      · obtain rfl | hlt := eq_or_lt_of_le (Fin.castSucc_le_castSucc_iff.1 hki)
        · simp [t, hYk, mul_assoc]
        · simp [H i (Fin.succ_le_castSucc_iff.2 hlt) hi, (habove i (not_le.2 hlt)).2]
      · by_cases hik : i ≤ k
        · have hmk : m ≤ k := hi.trans hik
          simp [t, H0 m hm i hi, hm k hmk, (H0 m hm k hmk).2]
        · simp [H0 m hm i hi, habove i hik]
    · refine ⟨x, y, hxy, fun i hki hi ↦ H i (Fin.succ_le_castSucc_iff.2 ?_) hi, H0⟩
      refine lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.1 hki) ?_
      rintro rfl
      exact hk hi

end Prescribe

end TauCeti

namespace TauCeti

open Finset

variable {K V ι : Type*}

section Semiring

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- Scaling a common vector of two flags by `c` multiplies both leading coefficients by `c` on the
left. -/
theorem PairOccursInColumnsAt.mul_left [PartialOrder ι] [LocallyFiniteOrderBot ι] {v w : ι → V}
    {j : ι} {a b : K} (c : K) (h : PairOccursInColumnsAt v w j a b) :
    PairOccursInColumnsAt v w j (c * a) (c * b) := by
  obtain ⟨x, y, hxy⟩ := pairOccursInColumnsAt_iff.1 h
  refine pairOccursInColumnsAt_iff.2 ⟨fun i ↦ c * x i, fun i ↦ c * y i, ?_⟩
  simpa only [mul_smul, ← smul_sum, ← smul_add] using congrArg (c • ·) hxy

/-- A relation `∑ x i • v i = ∑ y i • w i` with `x` or `y` nonzero has a leading pair: at the
largest index `j` where `x` or `y` is nonzero, the pair `(x j, y j)` occurs, and both vanish above
`j`. -/
theorem exists_pairOccursInColumnsAt_of_sum_eq [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [Fintype ι] {v w : ι → V} {x y : ι → K} (h : ∑ i, x i • v i = ∑ i, y i • w i)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ j, (x j ≠ 0 ∨ y j ≠ 0) ∧ (∀ i, j < i → x i = 0 ∧ y i = 0) ∧
      PairOccursInColumnsAt v w j (x j) (y j) := by
  classical
  set s := univ.filter fun i ↦ x i ≠ 0 ∨ y i ≠ 0
  have hs : s.Nonempty := by
    obtain hx | hy := hxy
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact ⟨i, mem_filter.2 ⟨mem_univ i, .inl hi⟩⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      exact ⟨i, mem_filter.2 ⟨mem_univ i, .inr hi⟩⟩
  have habove (i : ι) (hi : s.max' hs < i) : x i = 0 ∧ y i = 0 := by
    by_contra hne
    exact hi.not_ge (le_max' s i (mem_filter.2 ⟨mem_univ i, not_and_or.1 hne⟩))
  exact ⟨s.max' hs, (mem_filter.1 (max'_mem s hs)).2, habove,
    pairOccursInColumnsAt_iff_exists_sum_eq.2
      ⟨x, y, h, rfl, rfl, fun i hi ↦ habove i (not_le.1 hi)⟩⟩

end Semiring

end TauCeti
