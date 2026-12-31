/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.UpperLower.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Inverting a triangular family against a basis

Let `b` be a basis of a module `E` over a ring `R`, and let `f : ι → α` rank its indices by a
preorder `α`; for a preordered index set, take `f = id`. Let `v` be a family such that `v i` is a
multiple `u i • b i` plus a combination of the vectors `b j` with `f j < f i`. If each `u i` is
right regular, then `v` is linearly independent. If each `u i` is a unit and the preorder is well
founded, then `v` spans `E`, so `v` is a basis, and every submodule that contains all `v i` is `E`.
The families `f (b i)` for an endomorphism `f` that is triangular on `b` are of this form.

## Main results

* `Module.Basis.repr_apply_of_sub_smul_mem_span_image_apply_lt`: the coordinates of `v i` at the
  indices that are not below `i`.
* `Module.Basis.sub_repr_smul_mem_span_image_Iio`: conversely, a vector supported on the indices
  `j ≤ i` is its term at `i` plus a combination of the `b j` with `j < i`.
* `Module.Basis.smul_one_sub_apply_sub_smul_mem_span_image_Iio`: if an endomorphism `f` is
  triangular at `i`, then so is `c - f` for a scalar `c`.
* `Module.Basis.linearIndependent_of_sub_smul_mem_span_image_apply_lt`: the family `v` is linearly
  independent. `Module.Basis.linearIndependent_of_sub_smul_comp_mem_span_image_apply_lt` is the same
  for leading terms `b (g k)` with `g` injective.
* `Module.Basis.disjoint_span_image_ker_of_sub_smul_mem_span_image_apply_lt`: a linear map is
  injective on the span of vectors whose images have distinct leading terms.
* `Module.Basis.span_range_eq_top_of_sub_smul_mem_span_image_apply_lt`: over a
  well-founded preorder, `v` spans.
* `Module.Basis.eq_top_of_mem_of_sub_smul_mem_span_image_apply_lt`: a submodule that contains all
  `v i` is the whole module.
* `Module.Basis.ofTriangular`: the basis given by `v`, with `Module.Basis.coe_ofTriangular`.

For a finite index type and a commutative ring, the determinant of such a family is computed in
`TauCeti.LinearAlgebra.Basis.Triangular`.

## References

* G. Böckle, M. Harris, C. Khare and J. Thorne, *$\hat{G}$-local systems on smooth projective
  curves are potentially automorphic*, Acta Math. 223 (2019), Proposition 8.3 and its proof.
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

/-- A vector supported on the indices `j ≤ i` is its term at `i` plus a combination of the `b j`
with `j < i`. -/
theorem sub_repr_smul_mem_span_image_Iio [PartialOrder ι] {i : ι} {x : E}
    (hx : ∀ j, ¬ j ≤ i → b.repr x j = 0) :
    x - b.repr x i • b i ∈ span R (b '' Set.Iio i) := by
  refine b.mem_span_image_iff_repr_eq_zero.2 fun j hj ↦ ?_
  rw [map_sub, sub_apply, map_smul, smul_apply, repr_self]
  obtain rfl | hji := eq_or_ne j i
  · simp
  · rw [hx j fun h ↦ hj (h.lt_of_ne hji), Finsupp.single_eq_of_ne hji, smul_zero, sub_zero]

/-- If an endomorphism `f` over a commutative ring is triangular on `b` at `i`, that is, if
`f (b i)` is supported on the indices `j ≤ i`, then so is `c - f` for a scalar `c`, with the
diagonal coefficient of `f` subtracted from `c`. -/
theorem smul_one_sub_apply_sub_smul_mem_span_image_Iio [PartialOrder ι] {S : Type*} [CommRing S]
    [Module S E] (b : Basis ι S E) (f : Module.End S E) (c : S) {i : ι}
    (hf : ∀ j, ¬ j ≤ i → b.repr (f (b i)) j = 0) :
    (c • 1 - f) (b i) - (c - b.repr (f (b i)) i) • b i ∈ span S (b '' Set.Iio i) := by
  have h : (c • 1 - f) (b i) - (c - b.repr (f (b i)) i) • b i =
      -(f (b i) - b.repr (f (b i)) i • b i) := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_smul]
    abel
  rw [h]
  exact neg_mem (b.sub_repr_smul_mem_span_image_Iio hf)

section Ranking

variable {α : Type*} [Preorder α] (f : ι → α) {v : ι → E} {u : ι → R}

/-- Let `f` rank the indices by a preorder and let `g` be injective. If `v k` is a right regular
multiple of `b (g k)` plus a combination of the `b j` with `f j < f (g k)`, for each `k`, then `v`
is linearly independent. -/
theorem linearIndependent_of_sub_smul_comp_mem_span_image_apply_lt {κ : Type*} {g : κ → ι}
    (hg : Function.Injective g) {v : κ → E} {u : κ → R} (hu : ∀ k, IsRightRegular (u k))
    (hv : ∀ k, v k - u k • b (g k) ∈ span R (b '' {j | f j < f (g k)})) :
    LinearIndependent R v := by
  classical
  rw [linearIndependent_iff']
  intro s a ha
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀s, hi₀⟩ := hcon
  -- Let `m` have a leading term of maximal rank among the indices with a nonzero coefficient.
  obtain ⟨m, hm, hmax⟩ := (s.filter fun j ↦ a j ≠ 0).exists_maximalFor (fun k ↦ f (g k))
    ⟨i₀, Finset.mem_filter.2 ⟨hi₀s, hi₀⟩⟩
  obtain ⟨hms, ham⟩ := Finset.mem_filter.1 hm
  -- Only the summand at `m` has a nonzero coordinate at `g m`, and this coordinate is `a m * u m`.
  have h0 : b.coord (g m) (∑ j ∈ s, a j • v j) = ∑ j ∈ s, a j * b.repr (v j) (g m) := by
    simp only [map_sum, map_smul, smul_eq_mul, coord_apply]
  rw [ha, map_zero, Finset.sum_eq_single_of_mem m hms] at h0
  · rw [b.repr_apply_of_sub_smul_mem_span_image_apply_lt f (lt_irrefl (f (g m))) (hv m),
      Finsupp.single_eq_same, mul_one] at h0
    exact ham ((hu m).mul_right_eq_zero_iff.1 h0.symm)
  · intro j hj hjm
    by_cases haj : a j = 0
    · rw [haj, zero_mul]
    · have hnlt : ¬ f (g m) < f (g j) := fun hlt ↦
        hlt.not_ge (hmax (Finset.mem_filter.2 ⟨hj, haj⟩) hlt.le)
      rw [b.repr_apply_of_sub_smul_mem_span_image_apply_lt f hnlt (hv j),
        Finsupp.single_eq_of_ne (hg.ne hjm.symm), mul_zero, mul_zero]

/-- Let `f` rank the indices by a preorder. If `v i` is a right regular multiple of `b i` plus a
combination of the `b j` with `f j < f i`, for each `i`, then `v` is linearly independent. For
leading coefficients equal to `1`, `LinearIndependent.of_eq_add_mem_span_image_Iio` gives this for
every independent family `b`. -/
theorem linearIndependent_of_sub_smul_mem_span_image_apply_lt (hu : ∀ i, IsRightRegular (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' {j | f j < f i})) : LinearIndependent R v :=
  b.linearIndependent_of_sub_smul_comp_mem_span_image_apply_lt f Function.injective_id hu hv

/-- **Injectivity from leading terms.** Let `f` rank the indices by a preorder, let `A` be a linear
map into the module with basis `b`, and let `x` be a family in its source. If, for `k` in a set `T`
on which `g` is injective, `A (x k)` is a right regular multiple of `b (g k)` plus a combination of
the `b j` with `f j < f (g k)`, then `A` is injective on the span of the `x k`, `k ∈ T`. -/
theorem disjoint_span_image_ker_of_sub_smul_mem_span_image_apply_lt {κ E' : Type*}
    [AddCommGroup E'] [Module R E'] {A : E' →ₗ[R] E} {x : κ → E'} {T : Set κ} {g : κ → ι}
    {u : κ → R} (hg : Set.InjOn g T) (hu : ∀ k ∈ T, IsRightRegular (u k))
    (hA : ∀ k ∈ T, A (x k) - u k • b (g k) ∈ span R (b '' {j | f j < f (g k)})) :
    Disjoint (span R (x '' T)) (LinearMap.ker A) := by
  rw [Set.image_eq_range]
  exact Submodule.range_ker_disjoint (f := A) (v := fun k : T ↦ x k)
    (b.linearIndependent_of_sub_smul_comp_mem_span_image_apply_lt f (g := fun k : T ↦ g k)
      hg.injective (fun k ↦ hu k k.property) fun k ↦ hA k k.property)

/-- Let `f` rank the indices by a well-founded preorder. If `v i` is a unit multiple of `b i` plus a
combination of the `b j` with `f j < f i`, for each `i`, then `v` spans the module. -/
theorem span_range_eq_top_of_sub_smul_mem_span_image_apply_lt [WellFoundedLT α]
    (hu : ∀ i, IsUnit (u i)) (hv : ∀ i, v i - u i • b i ∈ span R (b '' {j | f j < f i})) :
    span R (Set.range v) = ⊤ := by
  -- Order the indices by their rank, so that `{j | f j < f i}` is the interval below `i`.
  let : Preorder ι := Preorder.lift f
  have : WellFoundedLT ι := InvImage.wf f wellFounded_lt
  -- After scaling `b` by the units `u i`, the family `v` is a unitriangular change of the basis.
  let b' := b.isUnitSMul hu
  have hb' (i : ι) : b' i = u i • b i := b.isUnitSMul_apply hu i
  have hle (i : ι) : span R (b '' {j | f j < f i}) ≤ span R (b' '' Set.Iio i) := by
    refine span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine (Submodule.smul_mem_iff_of_isUnit _ (hu j)).1 ?_
    rw [← hb']
    exact subset_span (Set.mem_image_of_mem b' hj)
  have h := TauCeti.Submodule.span_image_eq_span_image_of_isLowerSet (A := R) (x := b') (z := v)
    (fun i _ ↦ by rw [hb']; exact hle i (hv i)) isLowerSet_univ
  rwa [Set.image_univ, Set.image_univ, b'.span_eq] at h

/-- Under the hypotheses of `span_range_eq_top_of_sub_smul_mem_span_image_apply_lt`, a submodule
that contains every `v i` is the whole module. -/
theorem eq_top_of_mem_of_sub_smul_mem_span_image_apply_lt [WellFoundedLT α]
    (hu : ∀ i, IsUnit (u i)) (hv : ∀ i, v i - u i • b i ∈ span R (b '' {j | f j < f i}))
    {N : Submodule R E} (hN : ∀ i, v i ∈ N) : N = ⊤ := by
  rw [eq_top_iff, ← b.span_range_eq_top_of_sub_smul_mem_span_image_apply_lt f hu hv, span_le]
  exact Set.range_subset_iff.2 hN

/-- The basis given by a family `v` such that `v i` is a unit multiple of `b i` plus a combination
of the `b j` with `f j < f i`, where `f` ranks the indices by a well-founded preorder. -/
protected noncomputable def ofTriangular [WellFoundedLT α] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' {j | f j < f i})) : Basis ι R E :=
  Basis.mk (b.linearIndependent_of_sub_smul_mem_span_image_apply_lt f
      (fun i ↦ (hu i).isRegular.right) hv)
    (b.span_range_eq_top_of_sub_smul_mem_span_image_apply_lt f hu hv).ge

/-- The basis `b.ofTriangular f hu hv` is the family `v`. -/
@[simp]
theorem coe_ofTriangular [WellFoundedLT α] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' {j | f j < f i})) :
    ⇑(b.ofTriangular f hu hv) = v :=
  Basis.coe_mk _ _

/-- The vector of `b.ofTriangular f hu hv` at `i` is `v i`. -/
theorem ofTriangular_apply [WellFoundedLT α] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' {j | f j < f i})) (i : ι) :
    b.ofTriangular f hu hv i = v i :=
  Basis.mk_apply _ _ i

end Ranking

end Module.Basis
