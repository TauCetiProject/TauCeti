/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Algebra.Module.Submodule.Lineal
import TauCeti.Algebra.CharZero.IntCast
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-!
# Subgroups with free, integral and vanishing coordinates

For a basis `v` of an `R`-module `M` and sets `s`, `t` of indices, `v.coordAddSubgroup s t` is the
additive subgroup of the vectors whose coordinates are arbitrary on `s \ t`, integers on `t`, and
zero outside `s ∪ t`. For disjoint `s` and `t` it is the sum of the `R`-span of the `v i` with
`i ∈ s` and the `ℤ`-span of the `v i` with `i ∈ t`.

Over `ℝ` these are the normal forms of the closed subgroups of a finite-dimensional space. For
finite disjoint `s` and `t`, the numbers of free and of integral coordinates depend only on the
subgroup: the number of indices in `s` is the dimension of the largest linear subspace it contains,
and the number of indices in `s ∪ t` is the dimension of its linear span.

## Main definitions

* `Module.Basis.coordAddSubgroup`: the subgroup of vectors with free coordinates on `s \ t`,
  integral coordinates on `t` and zero coordinates outside `s ∪ t`.

## Main results

* `Module.Basis.coordAddSubgroup_eq_sup`: it is the sum of an `R`-span and a `ℤ`-span.
* `Module.Basis.span_coordAddSubgroup`, `Module.Basis.finrank_span_coordAddSubgroup`: its span.
* `Module.Basis.lineal_coordAddSubgroup`, `Module.Basis.finrank_lineal_coordAddSubgroup`: the
  largest linear subspace contained in it.
-/

public section

open Submodule

namespace Module.Basis

variable {ι R M : Type*}

section Ring

variable [Ring R] [AddCommGroup M] [Module R M] (v : Basis ι R M) {s t : Set ι}

/-- The additive subgroup of the vectors whose coordinates in the basis `v` are arbitrary on
`s \ t`, integers on `t`, and zero outside `s ∪ t`. -/
def coordAddSubgroup (s t : Set ι) : AddSubgroup M where
  carrier := {x | (∀ i ∈ t, ∃ n : ℤ, v.repr x i = n) ∧ ∀ i ∉ s ∪ t, v.repr x i = 0}
  zero_mem' := ⟨fun _ _ ↦ ⟨0, by simp⟩, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [hx' i hi, hy' i hi]⟩
    obtain ⟨m, hm⟩ := hx i hi
    obtain ⟨n, hn⟩ := hy i hi
    exact ⟨m + n, by simp [hm, hn]⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [hx' i hi]⟩
    obtain ⟨m, hm⟩ := hx i hi
    exact ⟨-m, by simp [hm]⟩

variable {v} in
/-- A vector lies in `v.coordAddSubgroup s t` when its coordinates are integers on `t` and vanish
outside `s ∪ t`. -/
@[simp]
theorem mem_coordAddSubgroup {x : M} : x ∈ v.coordAddSubgroup s t ↔
    (∀ i ∈ t, ∃ n : ℤ, v.repr x i = n) ∧ ∀ i ∉ s ∪ t, v.repr x i = 0 :=
  .rfl

/-- The basis vectors with index in `s ∪ t` lie in `v.coordAddSubgroup s t`. -/
theorem apply_mem_coordAddSubgroup {i : ι} (hi : i ∈ s ∪ t) : v i ∈ v.coordAddSubgroup s t := by
  classical
  refine mem_coordAddSubgroup.2 ⟨fun j _ ↦ ⟨if i = j then 1 else 0, ?_⟩, fun j hj ↦ ?_⟩
  · rw [v.repr_self_apply]
    split_ifs <;> simp
  · rw [v.repr_self_apply, ite_eq_right (ne_of_mem_of_not_mem hi hj)]

/-- For disjoint `s` and `t`, the subgroup `v.coordAddSubgroup s t` is the sum of the `R`-span of
the basis vectors with index in `s` and the `ℤ`-span of those with index in `t`. -/
theorem coordAddSubgroup_eq_sup (hst : Disjoint s t) : v.coordAddSubgroup s t =
    (span R (v '' s)).toAddSubgroup ⊔ (span ℤ (v '' t)).toAddSubgroup := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (fun x hx ↦ ?_) ?_)
  · obtain ⟨hint, hzero⟩ := mem_coordAddSubgroup.1 hx
    rw [← v.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine sum_mem fun i _ ↦ ?_
    by_cases hs : i ∈ s
    · exact AddSubgroup.mem_sup_left (smul_mem _ _ (subset_span ⟨i, hs, rfl⟩))
    by_cases ht : i ∈ t
    · obtain ⟨n, hn⟩ := hint i ht
      have hi : v i ∈ (span ℤ (v '' t)).toAddSubgroup := subset_span ⟨i, ht, rfl⟩
      simpa only [hn, Int.cast_smul_eq_zsmul] using AddSubgroup.mem_sup_right (zsmul_mem hi n)
    · simp [hzero i (by simp [hs, ht])]
  · have h := v.mem_span_image_iff_repr_eq_zero.1 hx
    exact mem_coordAddSubgroup.2 ⟨fun i hi ↦ ⟨0, by simpa using h i (hst.notMem_of_mem_right hi)⟩,
      fun i hi ↦ h i fun hs ↦ hi (.inl hs)⟩
  · refine (span_le (p := (v.coordAddSubgroup s t).toIntSubmodule)).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact v.apply_mem_coordAddSubgroup (.inr hi)

/-- The span of `v.coordAddSubgroup s t` is the coordinate subspace of `s ∪ t`. -/
@[simp]
theorem span_coordAddSubgroup (s t : Set ι) :
    span R (v.coordAddSubgroup s t : Set M) = span R (v '' (s ∪ t)) := by
  refine le_antisymm (span_le.2 fun x hx ↦ ?_) (span_mono ?_)
  · exact v.mem_span_image_iff_repr_eq_zero.2 (mem_coordAddSubgroup.1 hx).2
  · rintro _ ⟨i, hi, rfl⟩
    exact v.apply_mem_coordAddSubgroup hi

/-- The `finrank` of the span of `v.coordAddSubgroup s t` is `(s ∪ t).ncard`. For finite `s ∪ t`,
this says that the dimension of the span is the number of indices in `s ∪ t`. -/
@[simp↓]
theorem finrank_span_coordAddSubgroup [StrongRankCondition R] (s t : Set ι) :
    finrank R (span R (v.coordAddSubgroup s t : Set M)) = (s ∪ t).ncard := by
  rw [span_coordAddSubgroup, v.linearIndependent.finrank_span_image]

end Ring

section DivisionRing

variable [DivisionRing R] [CharZero R] [AddCommGroup M] [Module R M] (v : Basis ι R M) {s t : Set ι}

/-- For disjoint `s` and `t`, the largest linear subspace contained in `v.coordAddSubgroup s t` is
the coordinate subspace of `s`. -/
@[simp]
theorem lineal_coordAddSubgroup (hst : Disjoint s t) :
    (v.coordAddSubgroup s t).lineal R = span R (v '' s) := by
  refine le_antisymm (fun x hx ↦ ?_) (AddSubgroup.le_lineal_iff.2 ?_)
  · refine v.mem_span_image_iff_repr_eq_zero.2 fun i hs ↦ ?_
    by_cases ht : i ∈ t
    · -- Otherwise some multiple of `x` has the non-integral coordinate `1 / 2` at `i`.
      by_contra h0
      obtain ⟨n, hn⟩ := (mem_coordAddSubgroup.1
        (AddSubgroup.mem_lineal.1 hx (1 / 2 * (v.repr x i)⁻¹))).1 i ht
      rw [map_smul, smul_apply, smul_eq_mul, inv_mul_cancel_right₀ h0] at hn
      exact TauCeti.intCast_add_one_half_ne_intCast (K := R) 0 n (by simpa using hn)
    · exact (mem_coordAddSubgroup.1 (AddSubgroup.lineal_le R _ hx)).2 i (by simp [hs, ht])
  · rw [v.coordAddSubgroup_eq_sup hst]
    exact le_sup_left

/-- For disjoint `s` and `t`, the `finrank` of the largest linear subspace contained in
`v.coordAddSubgroup s t` is `s.ncard`. For finite `s`, this says that its dimension is the number
of indices in `s`. -/
@[simp↓]
theorem finrank_lineal_coordAddSubgroup (hst : Disjoint s t) :
    finrank R ((v.coordAddSubgroup s t).lineal R) = s.ncard := by
  rw [v.lineal_coordAddSubgroup hst, v.linearIndependent.finrank_span_image]

end DivisionRing

end Module.Basis
