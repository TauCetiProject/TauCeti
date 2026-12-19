/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Inverting a triangular family against a basis

Let `b` be a basis of a module `E` over a ring `R`, indexed by a preordered set `ι`. Let `v`
be a family such that `v i` is a unit multiple of `b i` plus a combination of the vectors `b j`
with `j < i`. Then the family `v` is linearly independent. If the order is well
founded, then `v` spans `E`, so `v` is a basis, and every submodule that contains all `v i` is `E`.

## Main results

* `Module.Basis.repr_apply_of_sub_smul_mem_span_image_apply_lt`: the coordinates of `v i` at the
  indices that are not below `i`.
* `Module.Basis.linearIndependent_of_sub_smul_mem_span_image_Iio`: the family `v` is linearly
  independent.
* `Module.Basis.span_range_eq_top_of_sub_smul_mem_span_image_Iio`: over a well-founded
  order, `v` spans.
* `Module.Basis.eq_top_of_mem_of_sub_smul_mem_span_image_Iio`: a submodule that contains all
  `v i` is the whole module.
* `Module.Basis.ofTriangular`: the basis given by `v`, with `Module.Basis.ofTriangular_apply`.

For a finite index type and a commutative ring, the determinant of such a family is computed in
`TauCeti.LinearAlgebra.Basis.Triangular`.

## References

* G. Böckle, M. Harris, C. Khare and J. Thorne, *Ĝ-local systems on smooth projective curves are
  potentially automorphic*, Acta Math. 223 (2019), Proposition 8.3 and its proof.
-/

public section

open Submodule

namespace Module.Basis

variable {ι R E : Type*} [Ring R] [AddCommGroup E] [Module R E] (b : Basis ι R E)

/-- If `x - c • b i` is a combination of the `b j` with `f j < f i`, then the coordinates of `x` at
the indices `j` with `¬ f j < f i` are those of `c • b i`. -/
theorem repr_apply_of_sub_smul_mem_span_image_apply_lt {α : Type*} [LT α] (f : ι → α) {i j : ι}
    {c : R} {x : E} (hij : ¬ f j < f i) (hx : x - c • b i ∈ span R (b '' {j | f j < f i})) :
    b.repr x j = c * Finsupp.single i 1 j := by
  have h0 : b.repr (x - c • b i) j = 0 := by
    by_contra h
    exact hij (b.mem_span_image.1 hx (Finsupp.mem_support_iff.2 h))
  rw [map_sub, sub_apply, sub_eq_zero] at h0
  rw [h0, map_smul, repr_self, smul_apply, smul_eq_mul]

variable [Preorder ι] {v : ι → E} {u : ι → R}

/-- If `v i` is a unit multiple of `b i` plus a combination of the `b j` with `j < i`, for each
`i`, then `v` is linearly independent. -/
theorem linearIndependent_of_sub_smul_mem_span_image_Iio (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' Set.Iio i)) : LinearIndependent R v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀s, hi₀⟩ := hcon
  obtain ⟨m, hmax⟩ := Finset.exists_maximal (s := s.filter fun j => g j ≠ 0)
    ⟨i₀, Finset.mem_filter.2 ⟨hi₀s, hi₀⟩⟩
  obtain ⟨hms, hgm⟩ := Finset.mem_filter.1 hmax.1
  have h0 : b.coord m (∑ j ∈ s, g j • v j) = ∑ j ∈ s, g j * b.repr (v j) m := by
    simp only [map_sum, map_smul, smul_eq_mul, coord_apply]
  rw [hg, map_zero, Finset.sum_eq_single_of_mem m hms] at h0
  · rw [b.repr_apply_of_sub_smul_mem_span_image_apply_lt id (lt_irrefl m) (hv m),
      Finsupp.single_eq_same, mul_one] at h0
    exact hgm ((IsUnit.mul_left_eq_zero (hu m)).1 h0.symm)
  · intro j hj hjm
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · have hjF : j ∈ s.filter fun j => g j ≠ 0 := Finset.mem_filter.2 ⟨hj, hgj⟩
      have hnlt : ¬ m < j := fun hlt =>
        lt_irrefl m (lt_of_lt_of_le hlt (hmax.2 hjF hlt.le))
      rw [b.repr_apply_of_sub_smul_mem_span_image_apply_lt id hnlt (hv j),
        Finsupp.single_eq_of_ne hjm.symm, mul_zero, mul_zero]

/-- If `v i` is a unit multiple of `b i` plus a combination of the `b j` with `j < i`, for each
`i`, and the order is well founded, then `v` spans the module. -/
theorem span_range_eq_top_of_sub_smul_mem_span_image_Iio [WellFoundedLT ι] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' Set.Iio i)) : span R (Set.range v) = ⊤ := by
  have key : ∀ i, b i ∈ span R (Set.range v) := by
    intro i
    refine WellFoundedLT.induction (motive := fun i => b i ∈ span R (Set.range v)) i ?_
    intro i ih
    have hlow : span R (b '' Set.Iio i) ≤ span R (Set.range v) := by
      rw [span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact ih k hk
    have h1 : u i • b i ∈ span R (Set.range v) := by
      have := Submodule.sub_mem _ (subset_span (Set.mem_range_self i)) (hlow (hv i))
      rwa [sub_sub_cancel] at this
    exact (Submodule.smul_mem_iff_of_isUnit _ (hu i)).1 h1
  rw [eq_top_iff, ← b.span_eq, span_le]
  rintro _ ⟨i, rfl⟩
  exact key i

/-- Under the hypotheses of `span_range_eq_top_of_sub_smul_mem_span_image_Iio`, a submodule that
contains every `v i` is the whole module. -/
theorem eq_top_of_mem_of_sub_smul_mem_span_image_Iio [WellFoundedLT ι] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' Set.Iio i)) {N : Submodule R E}
    (hN : ∀ i, v i ∈ N) : N = ⊤ := by
  rw [eq_top_iff, ← b.span_range_eq_top_of_sub_smul_mem_span_image_Iio hu hv,
    span_le]
  rintro _ ⟨i, rfl⟩
  exact hN i

/-- The basis given by a family `v` such that `v i` is a unit multiple of `b i` plus a combination
of the `b j` with `j < i`, over a well-founded order. -/
protected noncomputable def ofTriangular [WellFoundedLT ι] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' Set.Iio i)) : Basis ι R E :=
  Basis.mk (b.linearIndependent_of_sub_smul_mem_span_image_Iio hu hv)
    (b.span_range_eq_top_of_sub_smul_mem_span_image_Iio hu hv).ge

@[simp]
theorem ofTriangular_apply [WellFoundedLT ι] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' Set.Iio i)) (i : ι) :
    b.ofTriangular hu hv i = v i :=
  Basis.mk_apply _ _ i

end Module.Basis
