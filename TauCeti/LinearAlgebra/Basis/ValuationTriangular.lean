/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.LinearAlgebra.Matrix.Valuation.Dominant

/-!
# Subspaces spanned by part of a basis: a criterion with a valuation

Let `V` be a vector space over a field `K` with a valuation `v`, let `b` be a basis of `V`, let `C`
be a finite set of indices and let `M` be a subspace of dimension at most `#C`. Suppose that for
each `c ∈ C` there is a vector of `M` that agrees with `b c` modulo vectors whose coordinates have
valuation less than `1`. This alone does not put `b c` in `M`: for `K = ℚ(t)` with the `t`-adic
valuation, take `M` spanned by `b₀ + t b₁` and `C = {0}`.

This file proves that `b c ∈ M` for all `c ∈ C` if `M` also contains vectors `t c` that are
unitriangular in the coordinates in `C`, and whose coordinates outside `C` are zero as soon as they
have valuation less than `1`. If the `t c` also lie in a submodule `P` of `V` over a ring `A`, and
their coordinates in `C` come from `A`, then `b c ∈ P`. The submodule `P` need not be contained
in `M`.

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

/-- If the coordinates in `C` of `x k - b k` have valuation less than `1` for `k ∈ C`, then a bound
for the valuations of the coordinates in `C` of `∑ k ∈ C, a k • x k` is a bound for the valuations
of the coefficients `a k`. -/
private theorem valuation_le_of_repr_sum_le (hx : ∀ c ∈ C, ∀ j ∈ C, v (b.repr (x c - b c) j) < 1)
    {a : I → K} {B : Γ₀} (hB : ∀ i ∈ C, v (b.repr (∑ k ∈ C, a k • x k) i) ≤ B) {i : I}
    (hi : i ∈ C) : v (a i) ≤ B := by
  classical
  have h := v.map_mul_le_of_map_mul_add_mulVec_le (z := 1)
    (u := Matrix.of fun i k : C => b.repr (x k - b k) i) (x := fun k : C => a k) (b := B)
    (fun i k => by simpa only [Matrix.of_apply, map_one] using hx k k.property i i.property)
    (fun i => ?_) ⟨i, hi⟩
  · simpa only [one_mul] using h
  -- The coordinate at `i` of the sum is `a i` plus the `i`-th entry of the matrix times `a`.
  have h1 : ∑ k ∈ C, a k * b.repr (b k) i = a i := by
    simp [Finsupp.single_apply, i.property]
  have h2 : b.repr (∑ k ∈ C, a k • x k) i = a i + ∑ k ∈ C, b.repr (x k - b k) i * a k := by
    rw [map_sum, sum_apply, ← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, map_sub, sub_apply]
    ring
  have h3 := hB i i.property
  rw [h2, ← Finset.sum_coe_sort] at h3
  simpa only [one_mul, Matrix.mulVec, dotProduct, Matrix.of_apply] using h3

variable {M : Submodule K V}

/-- Vectors whose coordinates in `C` agree with those of the `b c`, `c ∈ C`, up to valuation less
than `1` span every subspace of dimension at most `#C` that contains them. -/
private theorem exists_eq_sum (hM : Module.rank K M ≤ C.card) (hxM : ∀ c ∈ C, x c ∈ M)
    (hx : ∀ c ∈ C, ∀ j ∈ C, v (b.repr (x c - b c) j) < 1) {y : V} (hy : y ∈ M) :
    ∃ a : I → K, y = ∑ k ∈ C, a k • x k := by
  classical
  have hind : LinearIndepOn K x (C : Set I) := by
    rw [linearIndepOn_finset_iff]
    intro a ha i hi
    refine v.zero_iff.mp (le_antisymm (valuation_le_of_repr_sum_le hx (fun j _ => ?_) hi) zero_le)
    rw [ha, map_zero, zero_apply, map_zero]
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
  have hxC : ∀ c ∈ C, ∀ j ∈ C, v (b.repr (x c - b c) j) < 1 := fun c hc j _ => hx c hc j
  obtain ⟨a, rfl⟩ := exists_eq_sum hM hxM hxC hy
  have h : b.repr (∑ k ∈ C, a k • x k) j = ∑ k ∈ C, a k * b.repr (x k - b k) j := by
    rw [← b.coord_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    have h1 : b.coord j (b k) = 0 := by simp [hkj]
    rw [← b.coord_apply, map_sub, h1, sub_zero, map_smul, smul_eq_mul]
  rw [h]
  refine v.map_sum_lt one_ne_zero fun k hk => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (valuation_le_of_repr_sum_le hxC hyC hk)).trans_lt
    (hx k hk j)

section Triangular

variable {A : Type*} [CommRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
  {P : Submodule A V} {t : I → V} {α : Type*} [Preorder α] {l : I → α}

/-- **Criterion for basis vectors to lie in a submodule.** Let `M` be a subspace of dimension at
most `#C` that contains, for each `c ∈ C`, a vector `x c` which agrees with `b c` modulo coordinates
of valuation less than `1`. Let `l` be a map from the indices to a preorder. Let `P` be an
`A`-submodule of `V`, and let `t c`, `c ∈ C`, be vectors in both `P` and `M` such that

* the coordinate of `t c` at `c` is `1`, and its coordinates at other `d ∈ C` lie in the image of
  `A` and vanish unless `l c < l d`;
* a coordinate of `t c` outside `C` is zero if its valuation is less than `1`.

Then `b c ∈ P` for every `c ∈ C`. -/
theorem mem_of_triangular (hM : Module.rank K M ≤ C.card) (hxM : ∀ c ∈ C, x c ∈ M)
    (hx : ∀ c ∈ C, ∀ j, v (b.repr (x c - b c) j) < 1) (htP : ∀ c ∈ C, t c ∈ P)
    (htM : ∀ c ∈ C, t c ∈ M) (ht : ∀ c ∈ C, b.repr (t c) c = 1)
    (htl : ∀ c ∈ C, ∀ d ∈ C, d ≠ c → b.repr (t c) d ≠ 0 → l c < l d)
    (htA : ∀ c ∈ C, ∀ d ∈ C, d ≠ c → b.repr (t c) d ∈ (algebraMap A K).range)
    (htC : ∀ c ∈ C, ∀ j ∉ C, v (b.repr (t c) j) < 1 → b.repr (t c) j = 0) {c : I} (hc : c ∈ C) :
    b c ∈ P := by
  classical
  have hwf : (C : Set I).WellFoundedOn fun d c => l c < l d :=
    have : IsStrictOrder I fun d c => l c < l d :=
      { irrefl := fun _ => lt_irrefl _, trans := fun _ _ _ h h' => h'.trans h }
    C.finite_toSet.wellFoundedOn
  suffices h : b c ∈ P ∧ b c ∈ M from h.1
  refine hwf.induction (P := fun c => b c ∈ P ∧ b c ∈ M) hc fun c hc ih => ?_
  -- Subtract from `t c` the terms with index in `C` other than `c`.
  let y := t c - ∑ d ∈ C.erase c, b.repr (t c) d • b d
  have hyP : y ∈ P := by
    refine sub_mem (htP c hc) (sum_mem fun d hd => ?_)
    obtain ⟨hdc, hd⟩ := Finset.mem_erase.mp hd
    by_cases h0 : b.repr (t c) d = 0
    · simp [h0]
    · obtain ⟨a, ha⟩ := htA c hc d hd hdc
      rw [← ha, algebraMap_smul]
      exact P.smul_mem a (ih d hd (htl c hc d hd hdc h0)).1
  have hyM : y ∈ M := by
    refine sub_mem (htM c hc) (sum_mem fun d hd => ?_)
    obtain ⟨hdc, hd⟩ := Finset.mem_erase.mp hd
    by_cases h0 : b.repr (t c) d = 0
    · simp [h0]
    · exact M.smul_mem _ (ih d hd (htl c hc d hd hdc h0)).2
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
      have h1 := valuation_repr_lt_one_of_mem hM hxM hx hyM hyC hj
      simp only [hyr, Finset.mem_erase, hj, and_false, ite_false] at h1 ⊢
      simp [htC c hc j hj h1, hjc]
  exact hy ▸ ⟨hyP, hyM⟩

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
    exact mem_of_triangular (A := K) (P := M) hM hxM hx htM htM ht htl
      (fun _ _ _ _ _ => ⟨_, Algebra.algebraMap_self_apply _⟩) htC hc
  · rw [b.linearIndependent.finrank_span_image, Set.ncard_coe_finset]
    exact finrank_le_of_rank_le hM

end Triangular

end Module.Basis
