/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Order.Preorder.Finite

/-!
# Inverting a triangular family against a basis

Let `b` be a basis of a module `E` over a ring `R`, indexed by a partially ordered set `ι`. Let `v`
be a family such that `v i` is a unit multiple of `b i` plus a combination of the vectors `b j`
with `j < i`. Then the family `v` is linearly independent. If the order is well
founded, for instance if every lower interval is finite, then `v` spans `E`, so `v` is a basis, and
every submodule that contains all `v i` is `E`.

## Main results

* `Module.Basis.linearIndependent_of_sub_smul_mem_span_Iio`: the family `v` is linearly
  independent.
* `Module.Basis.span_range_eq_top_of_sub_smul_mem_span_Iio`: over a well-founded order, `v` spans.
* `Module.Basis.eq_top_of_mem_of_sub_smul_mem_span_Iio`: a submodule that contains all `v i` is
  the whole module.
* `Module.Basis.ofTriangular`: the basis given by `v`, with `Module.Basis.ofTriangular_apply`.
* `TauCeti.wellFoundedLT_of_finite_Iio`: an order whose lower intervals are finite is well
  founded.

For a finite index type and a commutative ring, the determinant of such a family is computed in
`TauCeti.LinearAlgebra.Basis.Triangular`.

## References

* G. Böckle, M. Harris, C. Khare and J. Thorne, *Ĝ-local systems on smooth projective curves are
  potentially automorphic*, Acta Math. 223 (2019), Proposition 8.3 and its proof.
-/

public section

open Submodule

namespace TauCeti

/-- A partially ordered set in which every lower interval `{j | j < i}` is finite is well
founded. -/
theorem wellFoundedLT_of_finite_Iio {ι : Type*} [PartialOrder ι]
    (h : ∀ i : ι, (Set.Iio i).Finite) : WellFoundedLT ι := by
  have hsub : Subrelation ((· < ·) : ι → ι → Prop)
      (InvImage (· < ·) fun i : ι => (Set.Iio i).ncard) := by
    intro k i hki
    have hss : Set.Iio k ⊂ Set.Iio i :=
      ⟨Set.Iio_subset_Iio hki.le, fun hle => lt_irrefl k (hle hki)⟩
    exact Set.ncard_lt_ncard hss (h i)
  exact ⟨(hsub.wf (InvImage.wf _ wellFounded_lt)).apply⟩

end TauCeti

namespace Module.Basis

variable {ι R E : Type*} [PartialOrder ι] [Ring R] [AddCommGroup E] [Module R E]
  (b : Basis ι R E) {v : ι → E} {u : ι → R}

/-- The coordinate of `v i` at an index `m` that is not below `i`: it is `u i` at `m = i` and
`0` elsewhere. -/
private lemma repr_apply_of_not_lt [DecidableEq ι] {i m : ι} (hmi : ¬ m < i)
    (h : v i - u i • b i ∈ span R (b '' Set.Iio i)) :
    b.repr (v i) m = if i = m then u i else 0 := by
  have hm : b.repr (v i - u i • b i) m = 0 := by
    by_contra hne
    exact hmi (b.mem_span_image.1 h (Finsupp.mem_support_iff.2 hne))
  rw [map_sub, map_smul, sub_apply, smul_apply, repr_self_apply,
    smul_eq_mul] at hm
  by_cases hc : i = m
  · rw [ite_eq_left hc, mul_one] at hm
    rw [ite_eq_left hc]
    exact sub_eq_zero.1 hm
  · rw [ite_eq_right hc, mul_zero, sub_zero] at hm
    rw [ite_eq_right hc]
    exact hm

/-- If `v i` is a unit multiple of `b i` plus a combination of the `b j` with `j < i`, for each
`i`, then `v` is linearly independent. -/
theorem linearIndependent_of_sub_smul_mem_span_Iio (hu : ∀ i, IsUnit (u i))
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
  rw [hg, map_zero] at h0
  rw [Finset.sum_eq_single_of_mem m hms, repr_apply_of_not_lt b (lt_irrefl m) (hv m),
    ite_eq_left (rfl : m = m)] at h0
  · exact hgm ((IsUnit.mul_left_eq_zero (hu m)).1 h0.symm)
  · intro j hj hjm
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · have hjF : j ∈ s.filter fun j => g j ≠ 0 := Finset.mem_filter.2 ⟨hj, hgj⟩
      have hnlt : ¬ m < j := fun hlt =>
        lt_irrefl m (lt_of_lt_of_le hlt (hmax.2 hjF hlt.le))
      rw [repr_apply_of_not_lt b hnlt (hv j), ite_eq_right hjm, mul_zero]

/-- If `v i` is a unit multiple of `b i` plus a combination of the `b j` with `j < i`, for each
`i`, and the order is well founded, then `v` spans the module. -/
theorem span_range_eq_top_of_sub_smul_mem_span_Iio [WellFoundedLT ι] (hu : ∀ i, IsUnit (u i))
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
    obtain ⟨w, hw⟩ := hu i
    have hb : b i = ((w⁻¹ : Rˣ) : R) • (u i • b i) := by
      rw [smul_smul, ← hw, Units.inv_mul, one_smul]
    rw [hb]
    exact Submodule.smul_mem _ _ h1
  rw [eq_top_iff, ← b.span_eq, span_le]
  rintro _ ⟨i, rfl⟩
  exact key i

/-- Under the hypotheses of `span_range_eq_top_of_sub_smul_mem_span_Iio`, a submodule that contains
every `v i` is the whole module. -/
theorem eq_top_of_mem_of_sub_smul_mem_span_Iio [WellFoundedLT ι] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' Set.Iio i)) {N : Submodule R E}
    (hN : ∀ i, v i ∈ N) : N = ⊤ := by
  rw [eq_top_iff, ← b.span_range_eq_top_of_sub_smul_mem_span_Iio hu hv,
    span_le]
  rintro _ ⟨i, rfl⟩
  exact hN i

/-- The basis given by a family `v` such that `v i` is a unit multiple of `b i` plus a combination
of the `b j` with `j < i`, over a well-founded order. -/
protected noncomputable def ofTriangular [WellFoundedLT ι] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' Set.Iio i)) : Basis ι R E :=
  Basis.mk (b.linearIndependent_of_sub_smul_mem_span_Iio hu hv)
    (b.span_range_eq_top_of_sub_smul_mem_span_Iio hu hv).ge

@[simp]
theorem ofTriangular_apply [WellFoundedLT ι] (hu : ∀ i, IsUnit (u i))
    (hv : ∀ i, v i - u i • b i ∈ span R (b '' Set.Iio i)) (i : ι) :
    b.ofTriangular hu hv i = v i :=
  Basis.mk_apply _ _ i

end Module.Basis
