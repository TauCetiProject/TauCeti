/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Eigenvectors of a triangular endomorphism with a given leading term

Let `T` be an endomorphism of a vector space `V` over a field `K`, and let `b : ι → V` be a family
of vectors indexed by a preorder in which `T` is *triangular* with diagonal `d : ι → K`: each
`T (b j) - d j • b j` lies in the span of the `b k` with `k < j`. The order need not be linear, and
the family need not be linearly independent.

If `b j = 0` or `d j ≠ d i` for every `j < i`, then exactly one vector of the form
`v = b i + ∑_{j < i} c_j b_j` satisfies `T v = d i • v`, provided only finitely many indices lie
below `i`; it is an eigenvector unless `b i` is itself a combination of the earlier `b j`. An
endomorphism that commutes with `T` and is triangular in the same family scales this vector too.
Orthogonal polynomials and their multivariate analogues that are eigenfunctions of a triangular
operator, such as the Macdonald polynomials, are constructed in this way.

## Main results

* `Module.End.bijOn_sub_smul_span_image_of_isLowerSet`: `T - a` maps the span of the `b j`, `j` in
  a finite lower set, bijectively to itself, if `d j ≠ a` whenever `b j ≠ 0`.
* `Module.End.existsUnique_sub_mem_span_image_Iio_and_apply_eq_smul`: existence and uniqueness of
  the solution of `T v = d i • v` with leading term `b i`.
* `Module.End.apply_eq_smul_of_commute_of_sub_mem_span_image_Iio`: an endomorphism commuting with
  `T` and triangular on this vector scales it.
* `Module.End.eq_of_apply_eq_smul_of_sub_mem_span_image_Iio`: an eigenvector with leading term `b i`
  has eigenvalue `d i`, if `b i` is not a combination of the `b j` with `j < i`.
* `Submodule.sub_mem_span_image_Iio_iff`: the vectors with leading term `b i` are the combinations
  `∑_{j ≤ i} c_j b_j` with `c_i = 1`.
-/

public section

open Submodule Set

variable {K V ι : Type*}

namespace Submodule

/-- Subtracting its leading term from a combination `∑_{j ≤ i} c_j b_j` leaves a combination of the
`b j` with `j < i`. -/
theorem sum_smul_sub_smul_mem_span_image_Iio [Ring K] [AddCommGroup V] [Module K V] [Fintype ι]
    [PartialOrder ι] (b : ι → V) {i : ι} {c : ι → K} (hc : ∀ j, c j ≠ 0 → j ≤ i) :
    ∑ j, c j • b j - c i • b i ∈ span K (b '' Iio i) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
  refine sum_mem fun j hj ↦ ?_
  by_cases hj0 : c j = 0
  · simp [hj0]
  · exact smul_mem _ _ (subset_span ⟨j, lt_of_le_of_ne (hc j hj0) (Finset.ne_of_mem_erase hj), rfl⟩)

/-- **Vectors with a given leading term.** Over a finite partial order, `v - b i` lies in the span
of the `b j` with `j < i` exactly when `v = ∑_j c_j b_j` for coefficients with `c_i = 1` that are
supported on the `j ≤ i`. -/
theorem sub_mem_span_image_Iio_iff [Ring K] [AddCommGroup V] [Module K V] [Fintype ι]
    [PartialOrder ι] {b : ι → V} {i : ι} {v : V} :
    v - b i ∈ span K (b '' Iio i) ↔
      ∃ c : ι → K, c i = 1 ∧ (∀ j, c j ≠ 0 → j ≤ i) ∧ v = ∑ j, c j • b j := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (mem_span_image_finset_iff_exists_fun' (R := K) (v := b)
      (s := Finset.univ.filter (· < i))).1 (by simpa [Iio] using h)
    refine ⟨fun j ↦ if j = i then 1 else if j < i then c j else 0, by simp, fun j hj ↦ ?_, ?_⟩
    · grind
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_eq_iff_eq_add']
      beta_reduce
      rw [ite_eq_left rfl, one_smul, ← hc, Finset.sum_filter,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (lt_irrefl i), zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hj), ite_smul, zero_smul]
  · rintro ⟨c, hci, hc, rfl⟩
    simpa [hci] using sum_smul_sub_smul_mem_span_image_Iio b hc

end Submodule

namespace Module.End

section CommRing

variable [CommRing K] [AddCommGroup V] [Module K V] [Preorder ι] {b : ι → V} {d : ι → K}
  {T : Module.End K V}

/-- **A triangular endomorphism preserves the span of a lower set.** If `T (b j) - d j • b j` lies
in the span of the `b k` with `k < j` for every `j` in a lower set `s`, then `v ↦ T v - a • v` maps
the span of the `b j` with `j ∈ s` to itself, for every scalar `a`. -/
theorem mapsTo_sub_smul_span_image_of_isLowerSet {s : Set ι} (hs : IsLowerSet s)
    (hT : ∀ j ∈ s, T (b j) - d j • b j ∈ span K (b '' Iio j)) (a : K) :
    MapsTo (fun v ↦ T v - a • v) (span K (b '' s)) (span K (b '' s)) := by
  suffices span K (b '' s) ≤ (span K (b '' s)).comap (T - a • 1) from fun v hv ↦ by
    simpa using this hv
  refine span_le.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  have h := add_mem (span_mono (image_mono fun _ hk ↦ hs (le_of_lt hk) hj) (hT j hj))
    (smul_mem _ (d j - a) (subset_span (R := K) (mem_image_of_mem b hj)))
  rw [sub_smul, sub_add_sub_cancel] at h
  simpa using h

/-- **A triangular endomorphism scales leading terms by its diagonal**: if `T` is triangular with
diagonal `d` in the family `b` up to the index `i`, and `v` is `b i` plus a combination of the `b j`
with `j < i`, then `T v - d i • v` is a combination of the `b j` with `j < i`. -/
theorem apply_sub_smul_mem_span_image_Iio {i : ι}
    (hT : ∀ j ≤ i, T (b j) - d j • b j ∈ span K (b '' Iio j)) {v : V}
    (hv : v - b i ∈ span K (b '' Iio i)) : T v - d i • v ∈ span K (b '' Iio i) := by
  have h := add_mem (mapsTo_sub_smul_span_image_of_isLowerSet (IsLowerSet.Iio i)
    (fun j hj ↦ hT j (le_of_lt hj)) (d i) hv) (hT i le_rfl)
  beta_reduce at h
  rwa [map_sub, smul_sub, sub_sub_sub_comm, sub_add_cancel] at h

end CommRing

variable [Field K] [AddCommGroup V] [Module K V] [Preorder ι] {b : ι → V} {d : ι → K}
  {T S : Module.End K V}

/-- **A triangular endomorphism is bijective away from its diagonal.** Let `s` be a finite lower
set of indices such that `T (b j) - d j • b j` lies in the span of the `b k` with `k < j`, for
`j ∈ s`. If `a` differs from `d j` whenever `j ∈ s` and `b j ≠ 0`, then `v ↦ T v - a • v` maps the
span of the `b j` with `j ∈ s` bijectively to itself. -/
theorem bijOn_sub_smul_span_image_of_isLowerSet {s : Set ι} (hs : IsLowerSet s) (hfin : s.Finite)
    (hT : ∀ j ∈ s, T (b j) - d j • b j ∈ span K (b '' Iio j)) {a : K}
    (ha : ∀ j ∈ s, b j ≠ 0 → d j ≠ a) :
    BijOn (fun v ↦ T v - a • v) (span K (b '' s)) (span K (b '' s)) := by
  set f : Module.End K V := T - a • 1
  have hf (v : V) : f v = T v - a • v := by simp [f]
  have hmaps (v : V) (hv : v ∈ span K (b '' s)) : f v ∈ span K (b '' s) :=
    hf v ▸ mapsTo_sub_smul_span_image_of_isLowerSet hs hT a hv
  -- Each `b j` is a value: `f (b j) = (d j - a) b j` modulo earlier vectors, which are values.
  have hsurj : span K (b '' s) ≤ (span K (b '' s)).map f := by
    refine span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have := hfin.to_subtype
    induction h : (⟨j, hj⟩ : s) using WellFoundedLT.induction generalizing j with
    | _ x ih
    subst h
    by_cases hbj : b j = 0
    · exact hbj ▸ zero_mem _
    have hlt : span K (b '' Iio j) ≤ (span K (b '' s)).map f := by
      refine span_le.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      exact ih ⟨k, hs (le_of_lt hk) hj⟩ hk k (hs (le_of_lt hk) hj) rfl
    have h := sub_mem (mem_map_of_mem (f := f) (subset_span (R := K) (mem_image_of_mem b hj)))
      (hlt (hT j hj))
    rw [hf, sub_sub_sub_cancel_left, ← sub_smul] at h
    exact (smul_mem_iff _ (sub_ne_zero.2 (ha j hj hbj))).1 h
  have := FiniteDimensional.span_of_finite K (hfin.image b)
  have hsurj' : Function.Surjective (f.restrict hmaps) := fun ⟨w, hw⟩ ↦ by
    obtain ⟨v, hv, rfl⟩ := hsurj hw
    exact ⟨⟨v, hv⟩, rfl⟩
  have hinj := LinearMap.injective_iff_surjective.2 hsurj'
  refine ⟨mapsTo_sub_smul_span_image_of_isLowerSet hs hT a, fun v hv w hw hvw ↦ ?_, fun w hw ↦ ?_⟩
  · exact congrArg Subtype.val (@hinj ⟨v, hv⟩ ⟨w, hw⟩ (Subtype.ext (by simpa [hf] using hvw)))
  · obtain ⟨v, hv, rfl⟩ := hsurj hw
    exact ⟨v, hv, (hf v).symm⟩

/-- **The eigenvector with a given leading term.** Let `T` be triangular with diagonal `d` in the
family `b`, up to the index `i`, with finitely many indices below `i`. If `d j ≠ d i` for every
`j < i` with `b j ≠ 0`, then there is exactly one vector `v` with `T v = d i • v` that is `b i` plus
a combination of the `b j` with `j < i`. -/
theorem existsUnique_sub_mem_span_image_Iio_and_apply_eq_smul {i : ι} (hfin : (Iio i).Finite)
    (hT : ∀ j ≤ i, T (b j) - d j • b j ∈ span K (b '' Iio j))
    (hd : ∀ j < i, b j ≠ 0 → d j ≠ d i) :
    ∃! v, v - b i ∈ span K (b '' Iio i) ∧ T v = d i • v := by
  have hbij := bijOn_sub_smul_span_image_of_isLowerSet (IsLowerSet.Iio i) hfin
    (fun j hj ↦ hT j (le_of_lt hj)) hd
  obtain ⟨w, hw, hTw⟩ := hbij.surjOn (hT i le_rfl)
  beta_reduce at hTw
  refine ⟨b i - w, ⟨by simpa using hw, ?_⟩, fun v ⟨hv, hTv⟩ ↦ ?_⟩
  · rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, hTw]
  · have h : v - b i = -w := by
      refine hbij.injOn hv (neg_mem hw) ?_
      simp only [map_sub, map_neg, hTv, smul_sub, smul_neg]
      rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub (T w), hTw]
      abel
    rw [← sub_add_cancel v (b i), h, neg_add_eq_sub]

/-- **The eigenvalue is read off the leading term**: if `T (b i)` is `d i • b i` plus a combination
of the `b j` with `j < i`, which does not contain `b i` itself, then an eigenvector of `T` with
leading term `b i` has eigenvalue `d i`. -/
theorem eq_of_apply_eq_smul_of_sub_mem_span_image_Iio {i : ι}
    (hT : ∀ j ≤ i, T (b j) - d j • b j ∈ span K (b '' Iio j)) (hb : b i ∉ span K (b '' Iio i))
    {v : V} (hv : v - b i ∈ span K (b '' Iio i)) {a : K} (hTv : T v = a • v) : a = d i := by
  by_contra ha
  have h := apply_sub_smul_mem_span_image_Iio hT hv
  rw [hTv, ← sub_smul, smul_mem_iff _ (sub_ne_zero.2 ha)] at h
  exact hb ((sub_mem_iff_right _ h).1 hv)

/-- **Commuting triangular endomorphisms share the eigenvector with a given leading term.** Let
`T v = d i • v`, where `T` is triangular with diagonal `d` and `d j ≠ d i` for `j < i` with
`b j ≠ 0`. If `S` commutes with `T` and `S v` is
`a • v` up to a combination of the `b j` with `j < i`, then `S v = a • v`. -/
theorem apply_eq_smul_of_commute_of_sub_mem_span_image_Iio {i : ι} (hfin : (Iio i).Finite)
    (hT : ∀ j < i, T (b j) - d j • b j ∈ span K (b '' Iio j))
    (hd : ∀ j < i, b j ≠ 0 → d j ≠ d i) (hTS : Commute T S) {v : V} (hTv : T v = d i • v) {a : K}
    (hSv : S v - a • v ∈ span K (b '' Iio i)) : S v = a • v := by
  have hbij := bijOn_sub_smul_span_image_of_isLowerSet (IsLowerSet.Iio i) hfin hT hd
  refine sub_eq_zero.1 (hbij.injOn hSv (zero_mem _) ?_)
  have h : T (S v) = d i • S v := by
    rw [← mul_apply_eq_comp, hTS.eq, mul_apply_eq_comp, hTv, map_smul]
  simp [h, hTv, smul_sub, smul_comm a]

end Module.End
