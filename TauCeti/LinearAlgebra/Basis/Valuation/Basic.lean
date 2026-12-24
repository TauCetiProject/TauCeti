/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.Valuation.Dominant

/-!
# Families that are close to a basis for a valuation

Let `V` be a module over a commutative ring with a valuation, let `b` be a basis of `V`, and let `C`
be a finite set of indices. Let `x c`, `c ∈ C`, be vectors such that the coordinates in `C` of
`x c - b c` have valuation less than `1`. The matrix of the coordinates in `C` of the `x c` is then
the identity plus a matrix with entries of valuation less than `1`, so it is strictly diagonally
dominant. This file gives the consequences for the family `x`. All results but the first are for
vector spaces over a field. Only the last result has a condition on the coordinates outside `C`.

## Main results

* `Module.Basis.valuation_le_of_valuation_repr_sum_le`: a bound for the coordinates in `C` of a
  linear combination of the `x c` is a bound for its coefficients.
* `Module.Basis.linearIndepOn_of_valuation_repr_sub_lt_one`: the `x c` are linearly independent.
* `Module.Basis.span_image_eq_of_valuation_repr_sub_lt_one`: the `x c` span every subspace of
  dimension at most `#C` that contains them.
* `Module.Basis.valuation_repr_lt_one_of_mem`: if all coordinates of the `x c - b c` have valuation
  less than `1`, and the coordinates in `C` of a vector of such a subspace have valuation at most
  `1`, then its other coordinates have valuation less than `1`.
-/

public section

open Module Submodule

namespace Module.Basis

variable {K V I Γ₀ : Type*} [AddCommGroup V] [LinearOrderedCommGroupWithZero Γ₀] {C : Finset I}
  {x : I → V}

section CommRing

variable [CommRing K] [Module K V] {v : Valuation K Γ₀} (b : Basis I K V)

/-- If the coordinates in `C` of `x k - b k` have valuation less than `1` for `k ∈ C`, then a bound
for the valuations of the coordinates in `C` of `∑ k ∈ C, a k • x k` is a bound for the valuations
of the coefficients `a k`. -/
theorem valuation_le_of_valuation_repr_sum_le (hx : ∀ c ∈ C, ∀ j ∈ C, v (b.repr (x c - b c) j) < 1)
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

end CommRing

section Field

variable [Field K] [Module K V] {v : Valuation K Γ₀} (b : Basis I K V)

/-- Vectors `x c`, `c ∈ C`, are linearly independent if the coordinates in `C` of the `x c - b c`
have valuation less than `1`. -/
theorem linearIndepOn_of_valuation_repr_sub_lt_one
    (hx : ∀ c ∈ C, ∀ j ∈ C, v (b.repr (x c - b c) j) < 1) : LinearIndepOn K x (C : Set I) := by
  rw [linearIndepOn_finset_iff]
  intro a ha i hi
  refine v.zero_iff.mp (le_antisymm
    (b.valuation_le_of_valuation_repr_sum_le hx (fun j _ => ?_) hi) zero_le)
  rw [ha, map_zero, zero_apply, map_zero]

variable {M : Submodule K V}

/-- Vectors `x c`, `c ∈ C`, span every subspace of dimension at most `#C` that contains them if the
coordinates in `C` of the `x c - b c` have valuation less than `1`. -/
theorem span_image_eq_of_valuation_repr_sub_lt_one (hM : Module.rank K M ≤ C.card)
    (hxM : ∀ c ∈ C, x c ∈ M) (hx : ∀ c ∈ C, ∀ j ∈ C, v (b.repr (x c - b c) j) < 1) :
    span K (x '' C) = M := by
  have hind := b.linearIndepOn_of_valuation_repr_sub_lt_one hx
  have hfin : FiniteDimensional K M :=
    Module.rank_lt_aleph0_iff.mp (hM.trans_lt Cardinal.natCast_lt_aleph0)
  refine eq_of_le_of_finrank_le (span_le.mpr ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact hxM c hc
  · rw [finrank_span_set_eq_ncard hind.id_image, hind.injOn.ncard_image, Set.ncard_coe_finset]
    exact finrank_le_of_rank_le hM

/-- Let `M` be a subspace of dimension at most `#C` that contains, for each `c ∈ C`, a vector which
agrees with `b c` modulo coordinates of valuation less than `1`. If the coordinates in `C` of a
vector of `M` have valuation at most `1`, then its coordinates outside `C` have valuation less
than `1`. -/
theorem valuation_repr_lt_one_of_mem (hM : Module.rank K M ≤ C.card) (hxM : ∀ c ∈ C, x c ∈ M)
    (hx : ∀ c ∈ C, ∀ j, v (b.repr (x c - b c) j) < 1) {y : V} (hy : y ∈ M)
    (hyC : ∀ c ∈ C, v (b.repr y c) ≤ 1) {j : I} (hj : j ∉ C) : v (b.repr y j) < 1 := by
  classical
  have hxC : ∀ c ∈ C, ∀ j ∈ C, v (b.repr (x c - b c) j) < 1 := fun c hc j _ => hx c hc j
  rw [← b.span_image_eq_of_valuation_repr_sub_lt_one hM hxM hxC] at hy
  obtain ⟨a, rfl⟩ := (mem_span_image_finset_iff_exists_fun' K).mp hy
  have h : b.repr (∑ k ∈ C, a k • x k) j = ∑ k ∈ C, a k * b.repr (x k - b k) j := by
    rw [← b.coord_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    have h1 : b.coord j (b k) = 0 := by simp [hkj]
    rw [← b.coord_apply, map_sub, h1, sub_zero, map_smul, smul_eq_mul]
  rw [h]
  refine v.map_sum_lt one_ne_zero fun k hk => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le
    (b.valuation_le_of_valuation_repr_sum_le hxC hyC hk)).trans_lt (hx k hk j)

end Field

end Module.Basis
