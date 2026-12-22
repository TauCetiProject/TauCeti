/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-!
# Subspaces spanned by part of a basis: a criterion with a valuation

Let `V` be a vector space over a field `K` with a valuation `v`, let `b` be a basis of `V`, let `C`
be a finite set of indices and let `M` be a subspace of dimension at most `#C`. Suppose that for
each `c ∈ C` there is a vector of `M` that agrees with `b c` modulo vectors whose coordinates have
valuation less than `1`. This alone does not put `b c` in `M`: for `K = ℚ(t)` with the `t`-adic
valuation, take `M` spanned by `b₀ + t b₁` and `C = {0}`.

This file proves that `b c ∈ M` for all `c ∈ C` if `M` also contains vectors `t c` that are
unitriangular in the coordinates in `C`, and whose coordinates outside `C` are zero as soon as they
have valuation less than `1`. If the `t c` lie in a submodule `P ⊆ M` over a ring `A` and their
coordinates in `C` come from `A`, then `b c ∈ P`.

The example to have in mind is a global basis in the sense of Kashiwara. There `K = ℚ(q)`, the
valuation is that of the local ring at `q = 0`, and `A = ℤ[q, q⁻¹]`. The last condition holds for
vectors `t c` in the `A`-span of the basis that are fixed by a semilinear involution which fixes the
basis: their coordinates lie in `A` and are fixed by `q ↦ q⁻¹`, and such an element of `A` is zero
if it vanishes at `q = 0`. It is not enough that the `t c` are fixed by the involution: the
coordinate `q / (1 + q²)` is fixed by `q ↦ q⁻¹` and vanishes at `q = 0`, and the span of
`b₀ + q / (1 + q²) b₁` does not contain `b₀`.

## Main results

* `Module.Basis.valuation_repr_lt_one_of_mem`: if the coordinates in `C` of a vector of `M` have
  valuation at most `1`, then the other coordinates have valuation less than `1`.
* `Module.Basis.mem_of_triangular`: the criterion for `b c ∈ P`.
* `Module.Basis.eq_span_image_of_triangular`: under the same conditions `M` is the span of the
  `b c`, `c ∈ C`.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*,
  Duke Math. J. 71 (1993), 839–858, §3.
-/

public section

open Module Submodule

namespace Module.Basis

variable {K V I Γ₀ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {b : Basis I K V} {C : Finset I}
  {x : I → V}

/-- If `x k` agrees with `b k` modulo coordinates of valuation less than `1` for `k ∈ C`, and
`a i ≠ 0` has the largest valuation among the coefficients, then the `i`-th coordinate of
`∑ k ∈ C, a k • x k` has the valuation of `a i`. -/
private theorem valuation_repr_sum_eq (hx : ∀ c ∈ C, ∀ j, v (b.repr (x c - b c) j) < 1)
    {a : I → K} {i : I} (hi : i ∈ C) (ha : a i ≠ 0) (hmax : ∀ k ∈ C, v (a k) ≤ v (a i)) :
    v (b.repr (∑ k ∈ C, a k • x k) i) = v (a i) := by
  classical
  have h : b.repr (∑ k ∈ C, a k • x k) i =
      a i + ∑ k ∈ C, a k * b.repr (x k - b k) i := by
    have h1 : ∑ k ∈ C, a k * b.repr (b k) i = a i := by
      simp [Finsupp.single_apply, hi]
    rw [← h1, ← Finset.sum_add_distrib, ← b.coord_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← b.coord_apply, ← b.coord_apply, ← map_add, add_sub_cancel, map_smul,
      smul_eq_mul]
  have hpos : 0 < v (a i) := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr ha)
  rw [h]
  refine v.map_add_eq_of_lt_left (v.map_sum_lt hpos.ne' fun k hk => ?_)
  rw [map_mul]
  calc v (a k) * v (b.repr (x k - b k) i) ≤ v (a i) * v (b.repr (x k - b k) i) :=
        mul_le_mul_of_nonneg_right (hmax k hk) zero_le
    _ < v (a i) := mul_lt_of_lt_one_right hpos (hx k hk i)

variable {M : Submodule K V}

/-- Vectors that agree with the `b c`, `c ∈ C`, modulo coordinates of valuation less than `1` span
every subspace of dimension at most `#C` that contains them. -/
private theorem exists_eq_sum (hM : Module.rank K M ≤ C.card) (hxM : ∀ c ∈ C, x c ∈ M)
    (hx : ∀ c ∈ C, ∀ j, v (b.repr (x c - b c) j) < 1) {y : V} (hy : y ∈ M) :
    ∃ a : I → K, y = ∑ k ∈ C, a k • x k := by
  classical
  have hind : LinearIndepOn K x (C : Set I) := by
    rw [linearIndepOn_finset_iff]
    intro a ha
    by_contra! hne
    obtain ⟨j, hj, hj0⟩ := hne
    obtain ⟨i, hi, hmax⟩ := C.exists_max_image (fun k => v (a k)) ⟨j, hj⟩
    have hi0 : a i ≠ 0 := fun h0 => hj0 (by simpa [h0] using hmax j hj)
    have h1 := valuation_repr_sum_eq hx hi hi0 hmax
    have h2 : b.repr (0 : V) i = 0 := by simp
    rw [ha, h2, map_zero] at h1
    exact v.ne_zero_iff.mpr hi0 h1.symm
  have hfin : FiniteDimensional K M :=
    Module.rank_lt_aleph0_iff.mp (hM.trans_lt (Cardinal.natCast_lt_aleph0))
  have hle : span K (x '' C) ≤ M := span_le.mpr (by rintro _ ⟨c, hc, rfl⟩; exact hxM c hc)
  have heq : span K (x '' C) = M := eq_of_le_of_finrank_le hle (by
    rw [finrank_span_set_eq_ncard hind.id_image, hind.injOn.ncard_image,
      Set.ncard_coe_finset]
    exact finrank_le_of_rank_le hM)
  rw [← heq] at hy
  obtain ⟨a, ha⟩ := (mem_span_image_finset_iff_exists_fun' K).mp hy
  exact ⟨a, ha.symm⟩

/-- Let `M` be a subspace of dimension at most `#C` that contains, for each `c ∈ C`, a vector which
agrees with `b c` modulo coordinates of valuation less than `1`. If the coordinates in `C` of a
vector of `M` have valuation at most `1`, then its coordinates outside `C` have valuation less
than `1`. -/
theorem valuation_repr_lt_one_of_mem (hM : Module.rank K M ≤ C.card) (hxM : ∀ c ∈ C, x c ∈ M)
    (hx : ∀ c ∈ C, ∀ j, v (b.repr (x c - b c) j) < 1) {y : V} (hy : y ∈ M)
    (hyC : ∀ c ∈ C, v (b.repr y c) ≤ 1) {j : I} (hj : j ∉ C) : v (b.repr y j) < 1 := by
  classical
  obtain ⟨a, rfl⟩ := exists_eq_sum hM hxM hx hy
  have ha : ∀ k ∈ C, v (a k) ≤ 1 := by
    intro k hk
    obtain ⟨i, hi, hmax⟩ := C.exists_max_image (fun k => v (a k)) ⟨k, hk⟩
    refine (hmax k hk).trans ?_
    rcases eq_or_ne (a i) 0 with h0 | h0
    · simp [h0]
    · exact (valuation_repr_sum_eq hx hi h0 hmax) ▸ hyC i hi
  have h : b.repr (∑ k ∈ C, a k • x k) j = ∑ k ∈ C, a k * b.repr (x k - b k) j := by
    rw [← b.coord_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    have h1 : b.coord j (b k) = 0 := by simp [hkj]
    rw [← b.coord_apply, map_sub, h1, sub_zero, map_smul, smul_eq_mul]
  rw [h]
  refine v.map_sum_lt one_ne_zero fun k hk => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (ha k hk)).trans_lt (hx k hk j)

section Triangular

variable {A : Type*} [CommRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
  {P : Submodule A V} {t : I → V} {α : Type*} [Preorder α] {l : I → α}

/-- **Criterion for basis vectors to lie in a submodule.** Let `M` be a subspace of dimension at
most `#C` that contains, for each `c ∈ C`, a vector `x c` which agrees with `b c` modulo coordinates
of valuation less than `1`. Let `l` be a map from the indices to a preorder. Let `P` be an
`A`-submodule contained in `M`, and let `t c ∈ P`, `c ∈ C`, be vectors such that

* the coordinate of `t c` at `c` is `1`, and its coordinates at other `d ∈ C` lie in the image of
  `A` and vanish unless `l c < l d`;
* a coordinate of `t c` outside `C` is zero if its valuation is less than `1`.

Then `b c ∈ P` for every `c ∈ C`. -/
theorem mem_of_triangular (hM : Module.rank K M ≤ C.card) (hxM : ∀ c ∈ C, x c ∈ M)
    (hx : ∀ c ∈ C, ∀ j, v (b.repr (x c - b c) j) < 1) (hPM : ∀ y ∈ P, y ∈ M)
    (htP : ∀ c ∈ C, t c ∈ P) (ht : ∀ c ∈ C, b.repr (t c) c = 1)
    (htl : ∀ c ∈ C, ∀ d ∈ C, d ≠ c → b.repr (t c) d ≠ 0 → l c < l d)
    (htA : ∀ c ∈ C, ∀ d ∈ C, d ≠ c → b.repr (t c) d ∈ (algebraMap A K).range)
    (htC : ∀ c ∈ C, ∀ j ∉ C, v (b.repr (t c) j) < 1 → b.repr (t c) j = 0) {c : I} (hc : c ∈ C) :
    b c ∈ P := by
  classical
  have hwf : (C : Set I).WellFoundedOn fun d c => l c < l d :=
    have : IsStrictOrder I fun d c => l c < l d :=
      { irrefl := fun _ => lt_irrefl _, trans := fun _ _ _ h h' => h'.trans h }
    C.finite_toSet.wellFoundedOn
  refine hwf.induction (P := fun c => b c ∈ P) hc fun c hc ih => ?_
  -- Subtract from `t c` the terms with index in `C` other than `c`.
  let y := t c - ∑ d ∈ C.erase c, b.repr (t c) d • b d
  have hyP : y ∈ P := by
    refine sub_mem (htP c hc) (sum_mem fun d hd => ?_)
    obtain ⟨hdc, hd⟩ := Finset.mem_erase.mp hd
    by_cases h0 : b.repr (t c) d = 0
    · simp [h0]
    · obtain ⟨a, ha⟩ := htA c hc d hd hdc
      rw [← ha, algebraMap_smul]
      exact P.smul_mem a (ih d hd (htl c hc d hd hdc h0))
  have hyr (j : I) : b.repr y j = if j ∈ C.erase c then 0 else b.repr (t c) j := by
    have h1 : ∑ d ∈ C.erase c, b.coord j (b.repr (t c) d • b d) =
        if j ∈ C.erase c then b.repr (t c) j else 0 := by
      simp only [map_smul, coord_apply, repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq]
    rw [← b.coord_apply, map_sub, map_sum, h1, coord_apply]
    split_ifs <;> simp
  have hyC : ∀ d ∈ C, v (b.repr y d) ≤ 1 := by
    intro d hd
    rcases eq_or_ne d c with rfl | hdc
    · simp [hyr, ht d hd]
    · simp [hyr, hd, hdc]
  have hy : y = b c := b.ext_elem fun j => by
    by_cases hj : j ∈ C
    · rcases eq_or_ne j c with rfl | hjc
      · simp [hyr, ht j hj]
      · simp [hyr, hj, hjc]
    · have hjc : c ≠ j := fun h => hj (h ▸ hc)
      have h1 := valuation_repr_lt_one_of_mem hM hxM hx (hPM y hyP) hyC hj
      simp only [hyr, Finset.mem_erase, hj, and_false, ite_false] at h1 ⊢
      simp [htC c hc j hj h1, hjc]
  exact hy ▸ hyP

/-- Under the conditions of `Module.Basis.mem_of_triangular` with `A = K` and `P = M`, where the
condition that coordinates come from `A` is empty, the subspace `M` is spanned by the vectors `b c`,
`c ∈ C`. -/
theorem eq_span_image_of_triangular (hM : Module.rank K M ≤ C.card) (hxM : ∀ c ∈ C, x c ∈ M)
    (hx : ∀ c ∈ C, ∀ j, v (b.repr (x c - b c) j) < 1) (htM : ∀ c ∈ C, t c ∈ M)
    (ht : ∀ c ∈ C, b.repr (t c) c = 1)
    (htl : ∀ c ∈ C, ∀ d ∈ C, d ≠ c → b.repr (t c) d ≠ 0 → l c < l d)
    (htC : ∀ c ∈ C, ∀ j ∉ C, v (b.repr (t c) j) < 1 → b.repr (t c) j = 0) :
    M = span K (b '' C) := by
  have hfin : FiniteDimensional K M :=
    Module.rank_lt_aleph0_iff.mp (hM.trans_lt (Cardinal.natCast_lt_aleph0))
  refine (eq_of_le_of_finrank_le (span_le.mpr ?_) ?_).symm
  · rintro _ ⟨c, hc, rfl⟩
    exact mem_of_triangular (A := K) (P := M) hM hxM hx (fun _ h => h) htM ht htl
      (fun _ _ _ _ _ => ⟨_, rfl⟩) htC hc
  · rw [b.linearIndependent.finrank_span_image, Set.ncard_coe_finset]
    exact finrank_le_of_rank_le hM

end Triangular

end Module.Basis
