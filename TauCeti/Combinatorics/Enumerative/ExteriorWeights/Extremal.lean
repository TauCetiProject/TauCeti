/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Eulerian
public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Histogram
public import Mathlib.Order.Bounds.Defs
import TauCeti.Data.Finset.Card

/-!
# Extremal occupancies and the width of an Eulerian exterior power

Among the `k`-element subsets of an integer weight list, those of least total weight are
characterized by an exchange property: swapping a selected index for an unselected one never
lowers the total. Such a subset contains every index lighter than its heaviest member `v`,
so it fills every weight below `v` and none above, and all subsets of least total weight have
the same weight histogram, although the subsets themselves need not be unique. Dually, a subset
of greatest total weight contains every index heavier than its lightest member `v'`.
Conversely, every `k`-subset containing all indices lighter than `v` and otherwise only indices
of weight `v` is lightest, so the least weight of the `k`th exterior power occurs with
multiplicity `h(v).choose (k - #{a | w a < v})`, where `h(v)` is the number of indices of weight
`v`. One step further, a `k`-subset of total weight one more than the least either omits one
index of weight `v - 1`, or takes one index of weight `v + 1` in place of one of weight `v`; so
with `r = k - #{a | w a < v}` that weight occurs with multiplicity
`h(v - 1) * h(v).choose (r + 1) + h(v + 1) * h(v).choose (r - 1)`.

If the multiplicities of the `k`th exterior power form a shifted Eulerian row of length
`n > 0` scaled by `d > 0` (`TauCeti.hasEulerianExteriorWeights`), the least and greatest
weights of `k`-subsets are the two ends `s` and `s + n - 1` of the row. Subtracting the two
extremal sums gives the width equation
`∑_{w a < v} (v - w a) + ∑_{v' < w a} (w a - v') + k (v' - v) = n - 1`,
in which both sums are nonnegative, and so is `k (v' - v)` once `2 k ≤ m`, since then
`v ≤ v'`. Writing `h(i)` for the number of indices of weight `i` (the size of
`TauCeti.weightFiber w i`, that is, the histogram of the whole index set rather than of `S` or
`T`), the two sums are `∑_{i < v} (v - i) h(i)` and `∑_{i > v'} (i - v') h(i)`. This equation
bounds the shape of `h` in the classification of exterior powers with Eulerian multiplicities.
There, the scale `d` is both the number of lightest and of heaviest `k`-subsets, which gives
two binomial equations for `h`, and the second and second-to-last entries `d A(n, 1)` of the row
give two more.

## Main results

* `TauCeti.mem_of_weight_lt_of_forall_sum_le`: a subset of least total weight contains every
  index lighter than one of its members.
* `TauCeti.weightHistogram_eq_of_forall_sum_le`: subsets of least total weight and equal size
  have the same histogram; `TauCeti.weightHistogram_eq_of_forall_sum_le'` is the version for
  greatest total weight.
* `TauCeti.weightHistogram_eq_card_weightFiber_of_lt` and
  `TauCeti.weightHistogram_eq_zero_of_lt`: the histogram of a lightest subset is full below its
  heaviest weight and zero above it; the primed versions are the duals for heaviest subsets.
* `TauCeti.le_of_mem_image_of_forall_sum_le`: if `2 k ≤ m`, every member weight of a lightest
  `k`-subset is at most every member weight of a heaviest one, so in particular `v ≤ v'`; this
  needs only that the two subsets have at most `m` elements together.
* `TauCeti.sum_eq_sum_iff_of_forall_sum_le`: the subsets of least total weight are exactly those
  containing every index lighter than `v` and otherwise only indices of weight `v`;
  `TauCeti.sum_eq_sum_iff_of_forall_sum_le'` is the dual for the greatest total weight.
* `TauCeti.wedgeMultiplicity_sum_eq_choose_of_forall_sum_le`: the least weight occurs with
  multiplicity `#{a | w a = v}.choose (k - #{a | w a < v})`;
  `TauCeti.wedgeMultiplicity_sum_eq_choose_of_forall_sum_le'` is the dual for the greatest
  weight.
* `TauCeti.sum_sub_sum_eq_of_forall_sum_le`: the total weight of any subset of the same size exceeds
  the least by the excess over `v` of its members plus the deficit from `v` of the indices lighter
  than `v` that it omits; `TauCeti.sum_sub_sum_eq_of_forall_sum_le'` is the dual for the greatest
  total weight.
* `TauCeti.sum_eq_sum_add_one_iff_of_forall_sum_le`: the subsets of total weight one above the
  least are those that omit one index of weight `v - 1` or take one index of weight `v + 1`;
  `TauCeti.sum_eq_sum_sub_one_iff_of_forall_sum_le'` is the dual for the total weight one below the
  greatest.
* `TauCeti.wedgeMultiplicity_sum_add_one_of_forall_sum_le`: the weight one above the least occurs
  with multiplicity `h(v - 1) * h(v).choose (r + 1) + h(v + 1) * h(v).choose (r - 1)`;
  `TauCeti.wedgeMultiplicity_sum_sub_one_of_forall_sum_le'` is the dual for the weight one below
  the greatest.
* `TauCeti.hasEulerianExteriorWeights.width_eq`: the width equation.
* `TauCeti.hasEulerianExteriorWeights.eq_choose` and
  `TauCeti.hasEulerianExteriorWeights.eq_choose'`: the scale `d` of an Eulerian row is the
  number of lightest, and of heaviest, `k`-subsets.
* `TauCeti.hasEulerianExteriorWeights.mul_eulerianNumber_one_eq` and
  `TauCeti.hasEulerianExteriorWeights.mul_eulerianNumber_one_eq'`: the second and second-to-last
  entries `d A(n, 1)` of an Eulerian row of length `n` in terms of `h`;
  `TauCeti.hasEulerianExteriorWeights.eulerianNumber_one_mul_eq` and its primed dual divide them
  by `d`, writing `A(n, 1)` as a sum of two occupancy ratios with the denominators cleared.
* `TauCeti.hasEulerianExteriorWeights.exists_extremal`: if `2 k ≤ m`, then `d > 0`
  and there are weights `v ≤ v'` satisfying the width equation for which `d` counts both the
  lightest and the heaviest `k`-subsets.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Appendix B, Lemmas B.2 and B.3, and the identity of Appendix B.2 expressing
  `A(n, 1)` through the two occupancy ratios next to the lightest histogram.
-/

public section

open scoped Finset

namespace TauCeti

variable {m : ℕ} {w : Fin m → ℤ} {S S' T : Finset (Fin m)}

/-! ### Subsets of least and greatest total weight -/

/-- In a subset of least total weight among those of its size, every member weighs at most
every non-member. -/
theorem weight_le_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {i j : Fin m} (hj : j ∈ S) (hi : i ∉ S) : w j ≤ w i := by
  -- Exchanging `j` for `i` keeps the size and changes the total weight by `w i - w j`.
  have := hS _ (Finset.card_insert_erase hj hi)
  rw [Finset.sum_insert fun h => hi (Finset.mem_of_mem_erase h), Finset.sum_erase_eq_sub hj]
    at this
  omega

/-- A subset of least total weight among those of its size contains every index lighter than
one of its members. -/
theorem mem_of_weight_lt_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {i j : Fin m} (hj : j ∈ S) (hij : w i < w j) : i ∈ S := by
  by_contra hi
  exact (weight_le_of_forall_sum_le hS hj hi).not_gt hij

/-- In a subset of greatest total weight among those of its size, every member weighs at least
every non-member. -/
theorem weight_le_of_forall_sum_le'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {i j : Fin m} (hj : j ∈ T) (hi : i ∉ T) : w i ≤ w j := by
  -- Exchanging `j` for `i` keeps the size and changes the total weight by `w i - w j`.
  have := hT _ (Finset.card_insert_erase hj hi)
  rw [Finset.sum_insert fun h => hi (Finset.mem_of_mem_erase h), Finset.sum_erase_eq_sub hj]
    at this
  omega

/-- A subset of greatest total weight among those of its size contains every index heavier
than one of its members. -/
theorem mem_of_weight_lt_of_forall_sum_le'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {i j : Fin m} (hj : j ∈ T) (hji : w j < w i) : i ∈ T := by
  by_contra hi
  exact (weight_le_of_forall_sum_le' hT hj hi).not_gt hji

/-- Two subsets of equal size have the same weight histogram if every index selected only by
the first has the same weight as every index selected only by the second. -/
theorem weightHistogram_eq_of_forall_weight_eq (hcard : S.card = S'.card)
    (h : ∀ a ∈ S \ S', ∀ b ∈ S' \ S, w a = w b) :
    weightHistogram w S = weightHistogram w S' := by
  have hdiff : (S \ S').card = (S' \ S).card := Finset.card_sdiff_comm hcard
  -- All indices in the two differences share one weight `c`.
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℤ, (∀ a ∈ S \ S', w a = c) ∧ ∀ b ∈ S' \ S, w b = c := by
    rcases (S \ S').eq_empty_or_nonempty with he | ⟨a, ha⟩
    · have he' : S' \ S = ∅ := Finset.card_eq_zero.mp (by rw [← hdiff, he, Finset.card_empty])
      exact ⟨0, by simp [he], by simp [he']⟩
    · obtain ⟨b, hb⟩ : (S' \ S).Nonempty :=
        Finset.card_pos.mp (hdiff ▸ Finset.card_pos.mpr ⟨a, ha⟩)
      exact ⟨w b, fun a' ha' => h a' ha' b hb, fun b' hb' => (h a ha b' hb').symm.trans
        (h a ha b hb)⟩
  funext j
  apply Fin.ext
  rw [weightHistogram_apply, weightHistogram_apply]
  -- Split each filtered subset into its part in the intersection and its part in the difference.
  have hsplit (U V : Finset (Fin m)) (hV : ∀ a ∈ U \ V, w a = c) :
      (U.filter fun a => w a = j.val).card =
        ((U ∩ V).filter fun a => w a = j.val).card + if c = j.val then (U \ V).card else 0 := by
    conv_lhs => rw [← Finset.sdiff_union_inter U V]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      ((Finset.disjoint_sdiff_inter U V).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
    split_ifs with hcj
    · rw [Finset.filter_true_of_mem fun a ha => (hV a ha).trans hcj]
      omega
    · rw [Finset.filter_false_of_mem fun a ha => fun ha' => hcj ((hV a ha).symm.trans ha'),
        Finset.card_empty]
      omega
  rw [hsplit S S' hc, hsplit S' S hc', Finset.inter_comm, hdiff]

/-- Subsets of least total weight among those of their common size have the same weight
histogram: the occupancy of a lightest subset at each weight is unique. -/
theorem weightHistogram_eq_of_forall_sum_le (hcard : S.card = S'.card)
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    (hS' : ∀ T : Finset (Fin m), T.card = S'.card → ∑ a ∈ S', w a ≤ ∑ a ∈ T, w a) :
    weightHistogram w S = weightHistogram w S' := by
  refine weightHistogram_eq_of_forall_weight_eq hcard fun a ha b hb => ?_
  rw [Finset.mem_sdiff] at ha hb
  exact le_antisymm (weight_le_of_forall_sum_le hS ha.1 hb.2)
    (weight_le_of_forall_sum_le hS' hb.1 ha.2)

/-- Subsets of greatest total weight among those of their common size have the same weight
histogram: the occupancy of a heaviest subset at each weight is unique. -/
theorem weightHistogram_eq_of_forall_sum_le' (hcard : T.card = S.card)
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ T, w a ≤ ∑ a ∈ S, w a) :
    weightHistogram w T = weightHistogram w S := by
  refine weightHistogram_eq_of_forall_weight_eq hcard fun a ha b hb => ?_
  rw [Finset.mem_sdiff] at ha hb
  exact le_antisymm (weight_le_of_forall_sum_le' hS hb.1 ha.2)
    (weight_le_of_forall_sum_le' hT ha.1 hb.2)

/-- A subset of least total weight among those of its size fills every weight `j` below one of
its member weights `v`: its histogram at `j` is the whole fiber of `j`. -/
theorem weightHistogram_eq_card_weightFiber_of_lt
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : v ∈ w '' S) {j : weightSupport w} (hj : j.val < v) :
    (weightHistogram w S j : ℕ) = (weightFiber w j).card := by
  obtain ⟨i, hi, rfl⟩ := hv
  rw [weightHistogram_apply, weightFiber_def]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun ha => mem_of_weight_lt_of_forall_sum_le hS hi (ha ▸ hj)

/-- A subset whose weights are at most `v` has zero histogram at every weight above `v`. -/
theorem weightHistogram_eq_zero_of_lt {v : ℤ} (hv : v ∈ upperBounds (w '' S))
    {j : weightSupport w} (hj : v < j.val) : (weightHistogram w S j : ℕ) = 0 := by
  rw [weightHistogram_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha haj
  have := hv (Set.mem_image_of_mem w ha)
  omega

/-- A subset of greatest total weight among those of its size fills every weight `j` above one
of its member weights `v'`: its histogram at `j` is the whole fiber of `j`. -/
theorem weightHistogram_eq_card_weightFiber_of_lt'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v' : ℤ} (hv' : v' ∈ w '' T) {j : weightSupport w} (hj : v' < j.val) :
    (weightHistogram w T j : ℕ) = (weightFiber w j).card := by
  obtain ⟨i, hi, rfl⟩ := hv'
  rw [weightHistogram_apply, weightFiber_def]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun ha => mem_of_weight_lt_of_forall_sum_le' hT hi (ha ▸ hj)

/-- A subset whose weights are at least `v'` has zero histogram at every weight below `v'`. -/
theorem weightHistogram_eq_zero_of_lt' {v' : ℤ} (hv' : v' ∈ lowerBounds (w '' T))
    {j : weightSupport w} (hj : j.val < v') : (weightHistogram w T j : ℕ) = 0 := by
  rw [weightHistogram_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha haj
  have := hv' (Set.mem_image_of_mem w ha)
  omega

/-- If `S` and `T` have at most `m` elements together, every member weight `v` of a subset `S`
of least total weight is at most every member weight `v'` of a subset `T` of greatest total
weight; in particular the heaviest weight of `S` is at most the lightest weight of `T`. For
`k`-subsets the size condition is `2 k ≤ m`. -/
theorem le_of_mem_image_of_forall_sum_le (hcard : S.card + T.card ≤ m)
    (hS : ∀ U : Finset (Fin m), U.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ U, w a)
    (hT : ∀ U : Finset (Fin m), U.card = T.card → ∑ a ∈ U, w a ≤ ∑ a ∈ T, w a)
    {v v' : ℤ} (hv : v ∈ w '' S) (hv' : v' ∈ w '' T) : v ≤ v' := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j, hj, rfl⟩ := hv
  obtain ⟨j', hj', rfl⟩ := hv'
  -- Every index is lighter than `w j` or heavier than `w j'`, so `S ∪ T` is everything,
  -- while `j` lies in both.
  have hunion : (Finset.univ : Finset (Fin m)) ⊆ S ∪ T := fun a _ => by
    rcases lt_or_ge (w a) (w j) with ha | ha
    · exact Finset.mem_union_left _ (mem_of_weight_lt_of_forall_sum_le hS hj ha)
    · exact Finset.mem_union_right _ (mem_of_weight_lt_of_forall_sum_le' hT hj' (hlt.trans_le ha))
  have hjT : j ∈ T := mem_of_weight_lt_of_forall_sum_le' hT hj' hlt
  have hinter : 0 < (S ∩ T).card := Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hj, hjT⟩⟩
  have hu := Finset.card_le_card hunion
  have := Finset.card_union_add_card_inter S T
  simp only [Finset.card_univ, Fintype.card_fin] at hu
  omega

/-- If a subset contains every index lighter than `v` and only indices of weight at most `v`,
its deficit from `v` is the deficit of all indices lighter than `v`. -/
private theorem sum_filter_lt_sub_eq {v : ℤ} (hsub : ∀ a, w a < v → a ∈ S)
    (hle : ∀ a ∈ S, w a ≤ v) :
    ∑ a with w a < v, (v - w a) = S.card * v - ∑ a ∈ S, w a := by
  have hfilter : S.filter (fun a => w a < v) = Finset.univ.filter (fun a => w a < v) := by
    ext a
    simpa using hsub a
  have hzero : ∑ a ∈ S.filter (fun a => ¬ w a < v), (v - w a) = 0 :=
    Finset.sum_eq_zero fun a ha => by
      rw [Finset.mem_filter] at ha
      have := hle a ha.1
      omega
  rw [← hfilter, ← add_zero (∑ a ∈ _, _), ← hzero, Finset.sum_filter_add_sum_filter_not,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-! ### Multiplicities of the extremal weights -/

/-- Let `S` be a subset of least total weight among those of its size, with heaviest weight `v`.
A subset `U` of the same size has the same total weight as `S` exactly when it contains every
index lighter than `v` and all its members weigh at most `v`. -/
theorem sum_eq_sum_iff_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : IsGreatest (w '' S) v) {U : Finset (Fin m)} (hU : U.card = S.card) :
    ∑ a ∈ U, w a = ∑ a ∈ S, w a ↔ (∀ a, w a < v → a ∈ U) ∧ ∀ a ∈ U, w a ≤ v := by
  obtain ⟨j, hj, rfl⟩ := hv.1
  have hSlow : ∀ a, w a < w j → a ∈ S := fun a ha => mem_of_weight_lt_of_forall_sum_le hS hj ha
  have hSle : ∀ a ∈ S, w a ≤ w j := fun a ha => hv.2 (Set.mem_image_of_mem w ha)
  constructor
  · intro hsum
    have hU' : ∀ T : Finset (Fin m), T.card = U.card → ∑ a ∈ U, w a ≤ ∑ a ∈ T, w a :=
      fun T hT => hsum ▸ hS T (hT.trans hU)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · -- Otherwise every member of `U` is lighter than `w j`, so `U` lies in `S` without `j`.
      by_contra haU
      have hsub : U ⊆ S.erase j := fun b hb => by
        have hba := weight_le_of_forall_sum_le hU' hb haU
        exact Finset.mem_erase.mpr ⟨fun hbj => by subst hbj; omega, hSlow b (by omega)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hj] at this
      have := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    · -- Otherwise `U` contains every member of `S`, hence equals `S`.
      by_contra hav
      rw [not_le] at hav
      have hSU : S ⊆ U := fun b hb =>
        mem_of_weight_lt_of_forall_sum_le hU' ha ((hSle b hb).trans_lt hav)
      rw [← Finset.eq_of_subset_of_card_le hSU hU.le] at ha
      exact (hSle a ha).not_gt hav
  · rintro ⟨hlow, hle⟩
    have hU' := sum_filter_lt_sub_eq hlow hle
    have hS' := sum_filter_lt_sub_eq hSlow hSle
    rw [hU] at hU'
    omega

/-- Negating the weights turns a subset `T` of greatest total weight with lightest weight `v'`
into a subset of least total weight with heaviest weight `-v'`. -/
private theorem forall_sum_neg_le_and_isGreatest
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v' : ℤ} (hv' : IsLeast (w '' T) v') :
    (∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ T, -w a ≤ ∑ a ∈ S, -w a) ∧
      IsGreatest ((fun a => -w a) '' T) (-v') :=
  ⟨fun S hS => by simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hT S hS,
    by obtain ⟨j, hj, rfl⟩ := hv'.1; exact ⟨j, hj, rfl⟩, by
      rintro _ ⟨a, ha, rfl⟩
      exact neg_le_neg (hv'.2 (Set.mem_image_of_mem w ha))⟩

/-- Let `T` be a subset of greatest total weight among those of its size, with lightest weight
`v'`. A subset `U` of the same size has the same total weight as `T` exactly when it contains
every index heavier than `v'` and all its members weigh at least `v'`. -/
theorem sum_eq_sum_iff_of_forall_sum_le'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v' : ℤ} (hv' : IsLeast (w '' T) v') {U : Finset (Fin m)} (hU : U.card = T.card) :
    ∑ a ∈ U, w a = ∑ a ∈ T, w a ↔ (∀ a, v' < w a → a ∈ U) ∧ ∀ a ∈ U, v' ≤ w a := by
  -- Negating the weights exchanges subsets of greatest and least total weight.
  obtain ⟨hT', hv''⟩ := forall_sum_neg_le_and_isGreatest hT hv'
  simpa only [Finset.sum_neg_distrib, neg_inj, neg_lt_neg_iff, neg_le_neg_iff] using
    sum_eq_sum_iff_of_forall_sum_le hT' hv'' hU

/-- Let `S` be a subset of least total weight among those of its size `k`, with heaviest weight
`v`. The least weight `∑ a ∈ S, w a` occurs in the `k`th exterior power with multiplicity
`(#{a | w a = v}).choose (k - #{a | w a < v})`: the lightest `k`-subsets consist of all indices
lighter than `v` together with any `k - #{a | w a < v}` indices of weight `v`. -/
theorem wedgeMultiplicity_sum_eq_choose_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : IsGreatest (w '' S) v) :
    wedgeMultiplicity w S.card (∑ a ∈ S, w a) =
      (#{a | w a = v}).choose (S.card - #{a | w a < v}) := by
  set L : Finset (Fin m) := {a | w a < v}
  set E : Finset (Fin m) := {a | w a ≤ v}
  have hmemL (a : Fin m) : a ∈ L ↔ w a < v := by simp [L]
  have hmemE (a : Fin m) : a ∈ E ↔ w a ≤ v := by simp [E]
  have hLS : L ⊆ S := fun a ha =>
    ((sum_eq_sum_iff_of_forall_sum_le hS hv rfl).1 rfl).1 a ((hmemL a).1 ha)
  have hLE : L ⊆ E := fun a ha => (hmemE a).2 ((hmemL a).1 ha).le
  -- The lightest `S.card`-subsets are those lying between `L` and `E`.
  have hfilter : (Finset.univ.powersetCard S.card).filter (fun U => ∑ a ∈ U, w a = ∑ a ∈ S, w a)
      = (E.powersetCard S.card).filter (L ⊆ ·) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hU, hsum⟩
      obtain ⟨hlow, hle⟩ := (sum_eq_sum_iff_of_forall_sum_le hS hv hU).1 hsum
      exact ⟨⟨fun a ha => (hmemE a).2 (hle a ha), hU⟩, fun a ha => hlow a ((hmemL a).1 ha)⟩
    · rintro ⟨⟨hUE, hU⟩, hLU⟩
      exact ⟨hU, (sum_eq_sum_iff_of_forall_sum_le hS hv hU).2
        ⟨fun a ha => hLU ((hmemL a).2 ha), fun a ha => (hmemE a).1 (hUE ha)⟩⟩
  rw [wedgeMultiplicity_def, hfilter,
    Finset.card_filter_powersetCard_subset L E _ hLE (Finset.card_le_card hLS),
    ← Finset.card_sdiff_of_subset hLE]
  congr 2
  ext a
  simp only [Finset.mem_sdiff, hmemE, hmemL, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Let `T` be a subset of greatest total weight among those of its size `k`, with lightest
weight `v'`. The greatest weight `∑ a ∈ T, w a` occurs in the `k`th exterior power with
multiplicity `(#{a | w a = v'}).choose (k - #{a | v' < w a})`. -/
theorem wedgeMultiplicity_sum_eq_choose_of_forall_sum_le'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v' : ℤ} (hv' : IsLeast (w '' T) v') :
    wedgeMultiplicity w T.card (∑ a ∈ T, w a) =
      (#{a | w a = v'}).choose (T.card - #{a | v' < w a}) := by
  -- Negating the weights exchanges subsets of greatest and least total weight.
  obtain ⟨hT', hv''⟩ := forall_sum_neg_le_and_isGreatest hT hv'
  simpa only [Finset.sum_neg_distrib, wedgeMultiplicity_neg, neg_neg, neg_inj, neg_lt_neg_iff] using
    wedgeMultiplicity_sum_eq_choose_of_forall_sum_le hT' hv''

/-! ### Multiplicities next to the extremal weights -/

/-- A subset of least total weight among those of its size, with heaviest weight `v`, has more
elements than there are indices lighter than `v`: it contains all of them, and a member of
weight `v`. -/
theorem card_filter_lt_lt_card_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : IsGreatest (w '' S) v) : #{a | w a < v} < S.card := by
  obtain ⟨j, hj, rfl⟩ := hv.1
  refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
  · exact mem_of_weight_lt_of_forall_sum_le hS hj (Finset.mem_filter.mp ha).2
  · simpa using hsub hj

/-- A subset of greatest total weight among those of its size, with lightest weight `v'`, has more
elements than there are indices heavier than `v'`. -/
theorem card_filter_gt_lt_card_of_forall_sum_le'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v' : ℤ} (hv' : IsLeast (w '' T) v') : #{a | v' < w a} < T.card := by
  -- Negating the weights exchanges subsets of greatest and least total weight.
  obtain ⟨hT', hv''⟩ := forall_sum_neg_le_and_isGreatest hT hv'
  simpa only [neg_lt_neg_iff] using card_filter_lt_lt_card_of_forall_sum_le hT' hv''

/-- Let `S` be a subset of least total weight among those of its size, with heaviest weight `v`.
For a subset `U` of the same size, the excess of the total weight of `U` over that of `S` is the
total excess over `v` of the members of `U` that are not lighter than `v`, plus the total deficit
from `v` of the indices lighter than `v` that `U` omits. -/
theorem sum_sub_sum_eq_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : IsGreatest (w '' S) v) {U : Finset (Fin m)} (hU : U.card = S.card) :
    ∑ a ∈ U, w a - ∑ a ∈ S, w a = ∑ a ∈ U \ ({a | w a < v} : Finset (Fin m)), (w a - v) +
      ∑ a ∈ ({a | w a < v} : Finset (Fin m)) \ U, (v - w a) := by
  obtain ⟨j, hj, rfl⟩ := hv.1
  have hS' := sum_filter_lt_sub_eq (S := S) (v := w j)
    (fun a ha => mem_of_weight_lt_of_forall_sum_le hS hj ha)
    (fun a ha => hv.2 (Set.mem_image_of_mem w ha))
  have hdiff := Finset.sum_sdiff_sub_sum_sdiff (s₁ := ({a | w a < w j} : Finset (Fin m)))
    (s₂ := U) (f := fun a => w a - w j)
  have hneg (s : Finset (Fin m)) : ∑ a ∈ s, (w j - w a) = -∑ a ∈ s, (w a - w j) := by
    rw [← Finset.sum_neg_distrib]
    simp
  rw [Finset.sum_sub_distrib (s := U), Finset.sum_const, nsmul_eq_mul, hU] at hdiff
  rw [hneg] at hS'
  rw [hneg]
  linarith

/-- Let `T` be a subset of greatest total weight among those of its size, with lightest weight `v'`.
For a subset `U` of the same size, the amount by which the total weight of `U` falls short of that
of `T` is the total deficit from `v'` of the members of `U` that are not heavier than `v'`, plus the
total excess over `v'` of the indices heavier than `v'` that `U` omits. -/
theorem sum_sub_sum_eq_of_forall_sum_le'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v' : ℤ} (hv' : IsLeast (w '' T) v') {U : Finset (Fin m)} (hU : U.card = T.card) :
    ∑ a ∈ T, w a - ∑ a ∈ U, w a = ∑ a ∈ U \ ({a | v' < w a} : Finset (Fin m)), (v' - w a) +
      ∑ a ∈ ({a | v' < w a} : Finset (Fin m)) \ U, (w a - v') := by
  -- Negating the weights exchanges subsets of greatest and least total weight.
  obtain ⟨hT', hv''⟩ := forall_sum_neg_le_and_isGreatest hT hv'
  simpa only [Finset.sum_neg_distrib, neg_sub_neg, neg_lt_neg_iff] using
    sum_sub_sum_eq_of_forall_sum_le hT' hv'' hU

/-- If a subset `U` omits some index lighter than `v`, and the excess over `v` of its members not
lighter than `v` plus the deficit from `v` of the indices lighter than `v` it omits is one, then
it omits a single such index `a`, of weight `v - 1`, and all its members have weight at most `v`.
-/
private theorem exists_omit_of_sum_sdiff_add_sum_sdiff_eq_one {v : ℤ} {U : Finset (Fin m)}
    (h : ∑ a ∈ U \ ({a | w a < v} : Finset (Fin m)), (w a - v) +
      ∑ a ∈ ({a | w a < v} : Finset (Fin m)) \ U, (v - w a) = 1)
    (hne : (({a | w a < v} : Finset (Fin m)) \ U).Nonempty) :
    ∃ a, w a = v - 1 ∧ U ⊆ ({a | w a ≤ v} : Finset (Fin m)).erase a ∧
      ({a | w a < v} : Finset (Fin m)).erase a ⊆ U := by
  set L : Finset (Fin m) := {a | w a < v}
  have hmemL (a : Fin m) : a ∈ L ↔ w a < v := by simp [L]
  have hupper : 0 ≤ ∑ a ∈ U \ L, (w a - v) := Finset.sum_nonneg fun a ha => by
    have := (hmemL a).not.mp (Finset.mem_sdiff.mp ha).2
    omega
  have hlower : ∀ a ∈ L \ U, (0 : ℤ) ≤ v - w a := fun a ha => by
    have := (hmemL a).mp (Finset.mem_sdiff.mp ha).1
    omega
  obtain ⟨a, ha⟩ := hne
  have hwa := (hmemL a).mp (Finset.mem_sdiff.mp ha).1
  have hle := Finset.single_le_sum hlower ha
  -- Any second omitted index would add at least one more to the deficit.
  have hsing : L \ U = {a} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => by_contra fun hba => ?_⟩
    have := Finset.sum_erase_add (L \ U) (fun c => v - w c) ha
    have := Finset.single_le_sum (fun c hc => hlower c (Finset.mem_of_mem_erase hc))
      (Finset.mem_erase.mpr ⟨hba, hb⟩)
    have := (hmemL b).mp (Finset.mem_sdiff.mp hb).1
    omega
  rw [hsing, Finset.sum_singleton] at h
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun b hb => by
    have := (hmemL b).not.mp (Finset.mem_sdiff.mp hb).2
    omega).mp (show ∑ b ∈ U \ L, (w b - v) = 0 by omega)
  refine ⟨a, by omega, fun b hb => ?_, fun b hb => ?_⟩
  · have hba : b ≠ a := fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hb)
    by_cases hbL : b ∈ L
    · simp [Finset.mem_erase, hba, ((hmemL b).mp hbL).le]
    · have := hzero b (Finset.mem_sdiff.mpr ⟨hb, hbL⟩)
      simp [Finset.mem_erase, hba]
      omega
  · obtain ⟨hba, hbL⟩ := Finset.mem_erase.mp hb
    by_contra hbU
    exact hba (Finset.mem_singleton.mp (hsing ▸ Finset.mem_sdiff.mpr ⟨hbL, hbU⟩))

/-- If a subset `U` contains every index lighter than `v`, and the excess over `v` of its other
members is one, then it has a single member `b` heavier than `v`, of weight `v + 1`. -/
private theorem exists_take_of_sum_sdiff_eq_one {v : ℤ} {U : Finset (Fin m)}
    (h : ∑ a ∈ U \ ({a | w a < v} : Finset (Fin m)), (w a - v) = 1)
    (hLU : ({a | w a < v} : Finset (Fin m)) ⊆ U) :
    ∃ b, w b = v + 1 ∧ U ⊆ insert b ({a | w a ≤ v} : Finset (Fin m)) ∧
      insert b ({a | w a < v} : Finset (Fin m)) ⊆ U := by
  set L : Finset (Fin m) := {a | w a < v}
  have hmemL (a : Fin m) : a ∈ L ↔ w a < v := by simp [L]
  have hnonneg : ∀ c ∈ U \ L, 0 ≤ w c - v := fun c hc => by
    have := (hmemL c).not.mp (Finset.mem_sdiff.mp hc).2
    omega
  obtain ⟨b, hb, hbpos⟩ : ∃ b ∈ U \ L, 0 < w b - v := by
    by_contra hneg
    simp only [not_exists, not_and, not_lt] at hneg
    have := Finset.sum_nonpos hneg
    omega
  -- The excess of `b` is already one, so every other member of `U \ L` has weight `v`.
  have hrest := Finset.sum_erase_add (U \ L) (fun c => w c - v) hb
  have hrest0 : 0 ≤ ∑ c ∈ (U \ L).erase b, (w c - v) :=
    Finset.sum_nonneg fun c hc => hnonneg c (Finset.mem_of_mem_erase hc)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun c hc =>
    hnonneg c (Finset.mem_of_mem_erase hc)).mp
      (show ∑ c ∈ (U \ L).erase b, (w c - v) = 0 by omega)
  refine ⟨b, by omega, fun c hc => ?_, Finset.insert_subset (Finset.mem_sdiff.mp hb).1 hLU⟩
  by_cases hcb : c = b
  · simp [hcb]
  by_cases hcL : c ∈ L
  · simp [((hmemL c).mp hcL).le]
  · have := hzero c (Finset.mem_erase.mpr ⟨hcb, Finset.mem_sdiff.mpr ⟨hc, hcL⟩⟩)
    simp [hcb]
    omega

/-- Conversely, a subset `U` omitting a single index of weight `v - 1` among those lighter than
`v`, or containing all of them and a single index of weight `v + 1`, with all other members of
weight at most `v`, has excess over `v` plus deficit from `v` equal to one. -/
private theorem sum_sdiff_add_sum_sdiff_eq_one {v : ℤ} {U : Finset (Fin m)}
    (h : (∃ a, w a = v - 1 ∧ U ⊆ ({a | w a ≤ v} : Finset (Fin m)).erase a ∧
        ({a | w a < v} : Finset (Fin m)).erase a ⊆ U) ∨
      (∃ b, w b = v + 1 ∧ U ⊆ insert b ({a | w a ≤ v} : Finset (Fin m)) ∧
        insert b ({a | w a < v} : Finset (Fin m)) ⊆ U)) :
    ∑ a ∈ U \ ({a | w a < v} : Finset (Fin m)), (w a - v) +
      ∑ a ∈ ({a | w a < v} : Finset (Fin m)) \ U, (v - w a) = 1 := by
  set L : Finset (Fin m) := {a | w a < v}
  have hmemL (a : Fin m) : a ∈ L ↔ w a < v := by simp [L]
  rcases h with ⟨a, ha, hUE, hLU⟩ | ⟨b, hb, hUE, hLU⟩
  · -- Only `a` is omitted, and every member of `U` not lighter than `v` has weight `v`.
    have hsing : L \ U = {a} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_sdiff.mpr
        ⟨(hmemL a).mpr (by omega), fun haU => by simpa using hUE haU⟩, fun c hc => ?_⟩
      by_contra hca
      exact (Finset.mem_sdiff.mp hc).2
        (hLU (Finset.mem_erase.mpr ⟨hca, (Finset.mem_sdiff.mp hc).1⟩))
    have hzero : ∑ c ∈ U \ L, (w c - v) = 0 := Finset.sum_eq_zero fun c hc => by
      have h1 := (hmemL c).not.mp (Finset.mem_sdiff.mp hc).2
      have h2 := hUE (Finset.mem_sdiff.mp hc).1
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      omega
    rw [hsing, Finset.sum_singleton, hzero]
    omega
  · -- Nothing is omitted, and `b` is the only member of `U` heavier than `v`.
    have hbL : b ∈ U \ L :=
      Finset.mem_sdiff.mpr ⟨hLU (Finset.mem_insert_self b L), fun h => by
        have := (hmemL b).mp h
        omega⟩
    have hzero : ∑ c ∈ (U \ L).erase b, (w c - v) = 0 := Finset.sum_eq_zero fun c hc => by
      obtain ⟨hcb, hc⟩ := Finset.mem_erase.mp hc
      have h1 := (hmemL c).not.mp (Finset.mem_sdiff.mp hc).2
      have h2 := hUE (Finset.mem_sdiff.mp hc).1
      simp only [Finset.mem_insert, hcb, Finset.mem_filter, Finset.mem_univ, true_and,
        false_or] at h2
      omega
    rw [Finset.sdiff_eq_empty_iff_subset.mpr ((Finset.subset_insert b L).trans hLU),
      Finset.sum_empty, ← Finset.sum_erase_add _ _ hbL, hzero]
    omega

/-- The two ways a subset can exceed the least total weight by one. Let `S` be a subset of least
total weight among those of its size, with heaviest weight `v`. A subset `U` of the same size
has total weight one more than `S` exactly when either it omits a single index `a` lighter than
`v`, of weight `v - 1`, and otherwise lies between the indices lighter than `v` and those of
weight at most `v`; or it contains a single index `b` heavier than `v`, of weight `v + 1`, and
otherwise lies between the same two sets. -/
theorem sum_eq_sum_add_one_iff_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : IsGreatest (w '' S) v) {U : Finset (Fin m)} (hU : U.card = S.card) :
    ∑ a ∈ U, w a = ∑ a ∈ S, w a + 1 ↔
      (∃ a, w a = v - 1 ∧ U ⊆ ({a | w a ≤ v} : Finset (Fin m)).erase a ∧
        ({a | w a < v} : Finset (Fin m)).erase a ⊆ U) ∨
      (∃ b, w b = v + 1 ∧ U ⊆ insert b ({a | w a ≤ v} : Finset (Fin m)) ∧
        insert b ({a | w a < v} : Finset (Fin m)) ⊆ U) := by
  have hid := sum_sub_sum_eq_of_forall_sum_le hS hv hU
  refine ⟨fun hsum => ?_, fun h => by linarith [sum_sdiff_add_sum_sdiff_eq_one h]⟩
  rw [hsum, add_sub_cancel_left] at hid
  by_cases hne : (({a | w a < v} : Finset (Fin m)) \ U).Nonempty
  · exact Or.inl (exists_omit_of_sum_sdiff_add_sum_sdiff_eq_one hid.symm hne)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty, add_zero] at hid
    exact Or.inr
      (exists_take_of_sum_sdiff_eq_one hid.symm (Finset.sdiff_eq_empty_iff_subset.mp hne))

/-- Negating weights: the weight `c` below `-b` is the negation of the weight `c` above `b`. -/
private theorem neg_eq_neg_sub_iff (a b c : ℤ) : -a = -b - c ↔ a = b + c := by omega

/-- Negating weights: the weight `c` above `-b` is the negation of the weight `c` below `b`. -/
private theorem neg_eq_neg_add_iff (a b c : ℤ) : -a = -b + c ↔ a = b - c := by omega

/-- The two ways a subset can fall short of the greatest total weight by one. Let `T` be a subset of
greatest total weight among those of its size, with lightest weight `v'`. A subset `U` of the same
size has total weight one less than `T` exactly when either it omits a single index `a` heavier
than `v'`, of weight `v' + 1`, and otherwise lies between the indices heavier than `v'` and those
of weight at least `v'`; or it contains a single index `b` lighter than `v'`, of weight `v' - 1`,
and otherwise lies between the same two sets. -/
theorem sum_eq_sum_sub_one_iff_of_forall_sum_le'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v' : ℤ} (hv' : IsLeast (w '' T) v') {U : Finset (Fin m)} (hU : U.card = T.card) :
    ∑ a ∈ U, w a = ∑ a ∈ T, w a - 1 ↔
      (∃ a, w a = v' + 1 ∧ U ⊆ ({a | v' ≤ w a} : Finset (Fin m)).erase a ∧
        ({a | v' < w a} : Finset (Fin m)).erase a ⊆ U) ∨
      (∃ b, w b = v' - 1 ∧ U ⊆ insert b ({a | v' ≤ w a} : Finset (Fin m)) ∧
        insert b ({a | v' < w a} : Finset (Fin m)) ⊆ U) := by
  -- Negating the weights exchanges subsets of greatest and least total weight.
  obtain ⟨hT', hv''⟩ := forall_sum_neg_le_and_isGreatest hT hv'
  simpa only [Finset.sum_neg_distrib, neg_eq_neg_sub_iff, neg_eq_neg_add_iff, neg_lt_neg_iff,
    neg_le_neg_iff] using sum_eq_sum_add_one_iff_of_forall_sum_le hT' hv'' hU

/-- The `k`-subsets omitting an index of weight `v - 1`, containing every other index lighter
than `v` and otherwise only indices of weight `v`, number
`#{a | w a = v - 1} * (#{a | w a = v}).choose (k - #{a | w a < v} + 1)`. -/
private theorem card_biUnion_filter_erase_subset {k : ℕ} {v : ℤ} (hk : #{a | w a < v} ≤ k) :
    (({a | w a = v - 1} : Finset (Fin m)).biUnion fun a =>
      ((({a | w a ≤ v} : Finset (Fin m)).erase a).powersetCard k).filter
        (({a | w a < v} : Finset (Fin m)).erase a ⊆ ·)).card =
      #{a | w a = v - 1} * (#{a | w a = v}).choose (k - #{a | w a < v} + 1) := by
  have hLE : ({a | w a < v} : Finset (Fin m)) ⊆ ({a | w a ≤ v} : Finset (Fin m)) :=
    fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.le
  have hEL := Nat.sub_eq_of_eq_add'
    (Finset.card_filter_le_eq_card_filter_lt_add_card_filter_eq Finset.univ w v)
  have hLE' := Finset.card_le_card hLE
  rw [Finset.card_biUnion, ← smul_eq_mul, ← Finset.sum_const]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ∈ ({a | w a < v} : Finset (Fin m)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      omega
    have hpos := Finset.card_pos.mpr ⟨a, haL⟩
    rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.erase_subset_erase a hLE)
      (by rw [Finset.card_erase_of_mem haL]; omega), Finset.card_erase_of_mem haL,
      Finset.card_erase_of_mem (hLE haL), ← hEL]
    congr 1 <;> omega
  · -- A subset omitting `a` contains every other index of weight `v - 1`.
    intro a _ a' ha' hne
    refine Finset.disjoint_left.mpr fun U hU hU' => ?_
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU hU'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha'
    have := hU'.1.1 (hU.2 (Finset.mem_erase.mpr ⟨Ne.symm hne, by simp; omega⟩))
    simp at this

/-- The `k`-subsets taking an index of weight `v + 1`, every index lighter than `v` and otherwise
only indices of weight `v`, number
`#{a | w a = v + 1} * (#{a | w a = v}).choose (k - #{a | w a < v} - 1)`. -/
private theorem card_biUnion_filter_insert_subset {k : ℕ} {v : ℤ} (hk : #{a | w a < v} < k) :
    (({a | w a = v + 1} : Finset (Fin m)).biUnion fun b =>
      ((insert b ({a | w a ≤ v} : Finset (Fin m))).powersetCard k).filter
        (insert b ({a | w a < v} : Finset (Fin m)) ⊆ ·)).card =
      #{a | w a = v + 1} * (#{a | w a = v}).choose (k - #{a | w a < v} - 1) := by
  have hLE : ({a | w a < v} : Finset (Fin m)) ⊆ ({a | w a ≤ v} : Finset (Fin m)) :=
    fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.le
  have hEL := Nat.sub_eq_of_eq_add'
    (Finset.card_filter_le_eq_card_filter_lt_add_card_filter_eq Finset.univ w v)
  have hLE' := Finset.card_le_card hLE
  rw [Finset.card_biUnion, ← smul_eq_mul, ← Finset.sum_const]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hbE : b ∉ ({a | w a ≤ v} : Finset (Fin m)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      omega
    have hbL : b ∉ ({a | w a < v} : Finset (Fin m)) := fun h => hbE (hLE h)
    rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.insert_subset_insert b hLE)
      (by rw [Finset.card_insert_of_notMem hbL]; omega), Finset.card_insert_of_notMem hbL,
      Finset.card_insert_of_notMem hbE, ← hEL]
    congr 1
    omega
  · -- A subset taking `b` lies in `insert b' {a | w a ≤ v}` only for `b' = b`.
    intro b hb b' _ hne
    refine Finset.disjoint_left.mpr fun U hU hU' => hne ?_
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU hU'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
    rcases Finset.mem_insert.mp (hU'.1.1 (hU.2 (Finset.mem_insert_self b _))) with h | h
    · exact h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      omega

/-- Let `S` be a subset of least total weight among those of its size `k`, with heaviest weight
`v`, and let `r = k - #{a | w a < v}` be its number of members of weight `v`. The weight one
above the least occurs in the `k`th exterior power with multiplicity
`#{a | w a = v - 1} * (#{a | w a = v}).choose (r + 1) +
#{a | w a = v + 1} * (#{a | w a = v}).choose (r - 1)`: a `k`-subset of that weight either
omits one index of weight `v - 1` and takes `r + 1` indices of weight `v`, or takes one index of
weight `v + 1` and `r - 1` indices of weight `v`, and in both cases every other index lighter
than `v`. -/
theorem wedgeMultiplicity_sum_add_one_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v : ℤ} (hv : IsGreatest (w '' S) v) :
    wedgeMultiplicity w S.card (∑ a ∈ S, w a + 1) =
      #{a | w a = v - 1} * (#{a | w a = v}).choose (S.card - #{a | w a < v} + 1) +
        #{a | w a = v + 1} * (#{a | w a = v}).choose (S.card - #{a | w a < v} - 1) := by
  have hlt := card_filter_lt_lt_card_of_forall_sum_le hS hv
  rw [← card_biUnion_filter_erase_subset hlt.le, ← card_biUnion_filter_insert_subset hlt,
    ← Finset.card_union_of_disjoint, wedgeMultiplicity_def]
  · congr 1
    ext U
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ]
    constructor
    · rintro ⟨hU, hsum⟩
      rcases (sum_eq_sum_add_one_iff_of_forall_sum_le hS hv hU).1 hsum with
        ⟨a, ha, h1, h2⟩ | ⟨b, hb, h1, h2⟩
      · exact Or.inl ⟨a, ha, ⟨h1, hU⟩, h2⟩
      · exact Or.inr ⟨b, hb, ⟨h1, hU⟩, h2⟩
    · rintro (⟨a, ha, ⟨h1, hU⟩, h2⟩ | ⟨b, hb, ⟨h1, hU⟩, h2⟩)
      · exact ⟨hU, (sum_eq_sum_add_one_iff_of_forall_sum_le hS hv hU).2 (Or.inl ⟨a, ha, h1, h2⟩)⟩
      · exact ⟨hU, (sum_eq_sum_add_one_iff_of_forall_sum_le hS hv hU).2 (Or.inr ⟨b, hb, h1, h2⟩)⟩
  · -- An omitted index of weight `v - 1` lies in every subset taking an index of weight `v + 1`.
    refine Finset.disjoint_left.mpr fun U hU hU' => ?_
    obtain ⟨a, ha, hUa⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨b, -, hUb⟩ := Finset.mem_biUnion.mp hU'
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and] at ha hUa hUb
    have haL : a ∈ ({a | w a < v} : Finset (Fin m)) := by simp; omega
    have := hUa.1.1 (hUb.2 (Finset.mem_insert_of_mem haL))
    simp at this

/-- Let `T` be a subset of greatest total weight among those of its size `k`, with lightest
weight `v'`, and let `r' = k - #{a | v' < w a}` be its number of members of weight `v'`. The
weight one below the greatest occurs in the `k`th exterior power with multiplicity
`#{a | w a = v' + 1} * (#{a | w a = v'}).choose (r' + 1) +
#{a | w a = v' - 1} * (#{a | w a = v'}).choose (r' - 1)`. -/
theorem wedgeMultiplicity_sum_sub_one_of_forall_sum_le'
    (hT : ∀ S : Finset (Fin m), S.card = T.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {v' : ℤ} (hv' : IsLeast (w '' T) v') :
    wedgeMultiplicity w T.card (∑ a ∈ T, w a - 1) =
      #{a | w a = v' + 1} * (#{a | w a = v'}).choose (T.card - #{a | v' < w a} + 1) +
        #{a | w a = v' - 1} * (#{a | w a = v'}).choose (T.card - #{a | v' < w a} - 1) := by
  -- Negating the weights exchanges subsets of greatest and least total weight.
  obtain ⟨hT', hv''⟩ := forall_sum_neg_le_and_isGreatest hT hv'
  have h := wedgeMultiplicity_sum_add_one_of_forall_sum_le hT' hv''
  rw [wedgeMultiplicity_neg, Finset.sum_neg_distrib, neg_add, neg_neg, ← sub_eq_add_neg] at h
  simpa only [neg_eq_neg_sub_iff, neg_eq_neg_add_iff, neg_inj, neg_lt_neg_iff] using h

/-! ### Eulerian rows -/

namespace hasEulerianExteriorWeights

variable {k n d : ℕ} {s : ℤ}

/-- For an Eulerian row of length `n`, the weight of every `k`-subset lies in the row
`[s, s + n)`. -/
theorem sum_mem_Ico (h : hasEulerianExteriorWeights w k n d s) (hT : T.card = k) :
    ∑ a ∈ T, w a ∈ Set.Ico s (s + n) := by
  have hpos : 0 < wedgeMultiplicity w k (∑ a ∈ T, w a) :=
    (wedgeMultiplicity_pos_iff w k _).mpr ⟨T, hT, rfl⟩
  rw [h.multiplicity] at hpos
  split_ifs at hpos with hrow
  · exact hrow
  · omega

/-- A `k`-subset whose weight is the left end `s` of an Eulerian row has least total weight. -/
theorem forall_sum_le_of_sum_eq (h : hasEulerianExteriorWeights w k n d s) (hS : S.card = k)
    (hSs : ∑ a ∈ S, w a = s) (U : Finset (Fin m)) (hU : U.card = S.card) :
    ∑ a ∈ S, w a ≤ ∑ a ∈ U, w a :=
  hSs ▸ (h.sum_mem_Ico (hU.trans hS)).1

/-- A `k`-subset whose weight is the right end `s + n - 1` of an Eulerian row has greatest total
weight. -/
theorem forall_sum_le_of_sum_eq' (h : hasEulerianExteriorWeights w k n d s) (hT : T.card = k)
    (hTs : ∑ a ∈ T, w a = s + n - 1) (U : Finset (Fin m)) (hU : U.card = T.card) :
    ∑ a ∈ U, w a ≤ ∑ a ∈ T, w a := by
  have := (h.sum_mem_Ico (hU.trans hT)).2
  omega

/-- A positive Eulerian row of length `n > 0` has a `k`-subset of weight `s`. -/
theorem exists_card_eq_sum_eq (h : hasEulerianExteriorWeights w k n d s) (hn : 0 < n)
    (hd : 0 < d) : ∃ S : Finset (Fin m), S.card = k ∧ ∑ a ∈ S, w a = s :=
  (wedgeMultiplicity_pos_iff w k s).mp (h.multiplicity_left hn ▸ hd)

/-- A positive Eulerian row of length `n > 0` has a `k`-subset of weight `s + n - 1`. -/
theorem exists_card_eq_sum_eq' (h : hasEulerianExteriorWeights w k n d s) (hn : 0 < n)
    (hd : 0 < d) : ∃ T : Finset (Fin m), T.card = k ∧ ∑ a ∈ T, w a = s + n - 1 :=
  (wedgeMultiplicity_pos_iff w k _).mp (h.multiplicity_right hn ▸ hd)

/-- The **width equation** for an Eulerian row of length `n`. Let `S` be a `k`-subset of the
least weight `s` with heaviest weight `v`, and `T` a `k`-subset of the greatest weight
`s + n - 1` with lightest weight `v'`. Then the total deficit from `v` of the indices lighter
than `v`, plus the total excess over `v'` of the indices heavier than `v'`, plus `k (v' - v)`,
is `n - 1`. Writing `h(i)` for the number of indices of weight `i` (the size of `weightFiber w i`),
the two sums are `∑_{i < v} (v - i) h(i)` and `∑_{i > v'} (i - v') h(i)`. -/
theorem width_eq (h : hasEulerianExteriorWeights w k n d s) (hS : S.card = k)
    (hSs : ∑ a ∈ S, w a = s) (hT : T.card = k) (hTs : ∑ a ∈ T, w a = s + n - 1) {v v' : ℤ}
    (hv : IsGreatest (w '' S) v) (hv' : IsLeast (w '' T) v') :
    ∑ a with w a < v, (v - w a) + ∑ a with v' < w a, (w a - v') + k * (v' - v) = n - 1 := by
  obtain ⟨j, hj, rfl⟩ := hv.1
  obtain ⟨j', hj', rfl⟩ := hv'.1
  have hmin := h.forall_sum_le_of_sum_eq hS hSs
  have hmax := h.forall_sum_le_of_sum_eq' hT hTs
  have hlow := sum_filter_lt_sub_eq (S := S) (v := w j)
    (fun a ha => mem_of_weight_lt_of_forall_sum_le hmin hj ha)
    (fun a ha => hv.2 (Set.mem_image_of_mem w ha))
  -- The upper deficit is the lower deficit of the negated weights.
  have hhigh := sum_filter_lt_sub_eq (w := fun a => -w a) (S := T) (v := -w j')
    (fun a ha => mem_of_weight_lt_of_forall_sum_le' hmax hj' (neg_lt_neg_iff.mp ha))
    (fun a ha => neg_le_neg (hv'.2 (Set.mem_image_of_mem w ha)))
  simp only [neg_lt_neg_iff, neg_sub_neg, Finset.sum_neg_distrib] at hhigh
  rw [hlow, hhigh, hS, hT, hSs, hTs]
  ring

/-- If `2 k ≤ m`, every member weight `v` of a `k`-subset of the least weight `s` is at most
every member weight `v'` of a `k`-subset of the greatest weight `s + n - 1`; in particular the
heaviest weight of the first is at most the lightest weight of the second. -/
theorem le_of_mem_image_of_sum_eq (h : hasEulerianExteriorWeights w k n d s)
    (hk : 2 * k ≤ m) (hS : S.card = k) (hSs : ∑ a ∈ S, w a = s) (hT : T.card = k)
    (hTs : ∑ a ∈ T, w a = s + n - 1) {v v' : ℤ} (hv : v ∈ w '' S) (hv' : v' ∈ w '' T) :
    v ≤ v' :=
  le_of_mem_image_of_forall_sum_le (by omega) (h.forall_sum_le_of_sum_eq hS hSs)
    (h.forall_sum_le_of_sum_eq' hT hTs) hv hv'

/-- The scale `d` of an Eulerian row counts the lightest `k`-subsets: if `S` is a `k`-subset of
the least weight `s` with heaviest weight `v`, then
`d = (#{a | w a = v}).choose (k - #{a | w a < v})`. -/
theorem eq_choose (h : hasEulerianExteriorWeights w k n d s) (hS : S.card = k)
    (hSs : ∑ a ∈ S, w a = s) {v : ℤ} (hv : IsGreatest (w '' S) v) :
    d = (#{a | w a = v}).choose (k - #{a | w a < v}) := by
  -- The row is nonempty, since it contains the weight `s` of `S`.
  have hn : 0 < n := by
    have := h.sum_mem_Ico hS
    rw [hSs, Set.mem_Ico] at this
    omega
  have := wedgeMultiplicity_sum_eq_choose_of_forall_sum_le (h.forall_sum_le_of_sum_eq hS hSs) hv
  rwa [hS, hSs, h.multiplicity_left hn] at this

/-- The scale `d` of an Eulerian row of length `n` counts the heaviest `k`-subsets: if `T` is a
`k`-subset of the greatest weight `s + n - 1` with lightest weight `v'`, then
`d = (#{a | w a = v'}).choose (k - #{a | v' < w a})`. -/
theorem eq_choose' (h : hasEulerianExteriorWeights w k n d s) (hT : T.card = k)
    (hTs : ∑ a ∈ T, w a = s + n - 1) {v' : ℤ} (hv' : IsLeast (w '' T) v') :
    d = (#{a | w a = v'}).choose (k - #{a | v' < w a}) := by
  -- The row is nonempty, since it contains the weight `s + n - 1` of `T`.
  have hn : 0 < n := by
    have := h.sum_mem_Ico hT
    rw [hTs, Set.mem_Ico] at this
    omega
  have := wedgeMultiplicity_sum_eq_choose_of_forall_sum_le' (h.forall_sum_le_of_sum_eq' hT hTs)
    hv'
  rwa [hT, hTs, h.multiplicity_right hn] at this

/-- The second entry `d * A(n, 1)` of an Eulerian row of length `n` counts the `k`-subsets of
weight `s + 1`: if `S` is a `k`-subset of the least weight `s` with heaviest weight `v`, and
`r = k - #{a | w a < v}`, then
`d * A(n, 1) = #{a | w a = v - 1} * (#{a | w a = v}).choose (r + 1) +
#{a | w a = v + 1} * (#{a | w a = v}).choose (r - 1)`. For `n ≤ 1` both sides vanish. -/
theorem mul_eulerianNumber_one_eq (h : hasEulerianExteriorWeights w k n d s)
    (hS : S.card = k) (hSs : ∑ a ∈ S, w a = s) {v : ℤ} (hv : IsGreatest (w '' S) v) :
    d * eulerianNumber n 1 =
      #{a | w a = v - 1} * (#{a | w a = v}).choose (k - #{a | w a < v} + 1) +
        #{a | w a = v + 1} * (#{a | w a = v}).choose (k - #{a | w a < v} - 1) := by
  have h1 : wedgeMultiplicity w k (s + 1) = d * eulerianNumber n 1 := by
    rw [h.multiplicity]
    split_ifs with hrow
    · rw [show (s + 1 - s).toNat = 1 by omega]
    · rw [eulerianNumber_eq_zero_of_sub_one_lt (by omega), mul_zero]
  have := wedgeMultiplicity_sum_add_one_of_forall_sum_le (h.forall_sum_le_of_sum_eq hS hSs) hv
  rwa [hS, hSs, h1] at this

/-- The second-to-last entry `d * A(n, n - 2) = d * A(n, 1)` of an Eulerian row of length `n`
counts the `k`-subsets of weight `s + n - 2`: if `T` is a `k`-subset of the greatest weight
`s + n - 1` with lightest weight `v'`, and `r' = k - #{a | v' < w a}`, then
`d * A(n, 1) = #{a | w a = v' + 1} * (#{a | w a = v'}).choose (r' + 1) +
#{a | w a = v' - 1} * (#{a | w a = v'}).choose (r' - 1)`. For `n ≤ 1` both sides vanish. -/
theorem mul_eulerianNumber_one_eq' (h : hasEulerianExteriorWeights w k n d s)
    (hT : T.card = k) (hTs : ∑ a ∈ T, w a = s + n - 1) {v' : ℤ} (hv' : IsLeast (w '' T) v') :
    d * eulerianNumber n 1 =
      #{a | w a = v' + 1} * (#{a | w a = v'}).choose (k - #{a | v' < w a} + 1) +
        #{a | w a = v' - 1} * (#{a | w a = v'}).choose (k - #{a | v' < w a} - 1) := by
  have h1 : wedgeMultiplicity w k (s + n - 1 - 1) = d * eulerianNumber n 1 := by
    rw [h.multiplicity]
    split_ifs with hrow
    · rw [show (s + n - 1 - 1 - s).toNat = n - 1 - 1 by omega, eulerianNumber_symm (by omega)]
    · rw [eulerianNumber_eq_zero_of_sub_one_lt (by omega), mul_zero]
  have := wedgeMultiplicity_sum_sub_one_of_forall_sum_le' (h.forall_sum_le_of_sum_eq' hT hTs) hv'
  rwa [hT, hTs, h1] at this

/-- The occupancy-ratio form of `TauCeti.hasEulerianExteriorWeights.mul_eulerianNumber_one_eq`.
Let `S` be a `k`-subset of the least weight `s` with heaviest weight `v`, let
`r = k - #{a | w a < v}` be its number of members of weight `v`, and `t = #{a | w a = v} - r` the
number of indices of weight `v` it omits. Dividing the second entry `d A(n, 1)` of an Eulerian
row of length `n` by `d = #{a | w a = v}.choose r` writes `A(n, 1)` as the sum of the two
occupancy ratios `#{a | w a = v - 1} t / (r + 1)` and `#{a | w a = v + 1} r / (t + 1)`; with the
denominators cleared,
`A(n, 1) (r + 1) (t + 1) = #{a | w a = v - 1} t (t + 1) + #{a | w a = v + 1} r (r + 1)`. -/
theorem eulerianNumber_one_mul_eq (h : hasEulerianExteriorWeights w k n d s)
    (hS : S.card = k) (hSs : ∑ a ∈ S, w a = s) {v : ℤ} (hv : IsGreatest (w '' S) v) :
    eulerianNumber n 1 *
        ((k - #{a | w a < v} + 1) * (#{a | w a = v} - (k - #{a | w a < v}) + 1)) =
      #{a | w a = v - 1} * (#{a | w a = v} - (k - #{a | w a < v})) *
          (#{a | w a = v} - (k - #{a | w a < v}) + 1) +
        #{a | w a = v + 1} * (k - #{a | w a < v}) * (k - #{a | w a < v} + 1) := by
  have hE1 := h.eq_choose hS hSs hv
  have hE2 := h.mul_eulerianNumber_one_eq hS hSs hv
  have hr := card_filter_lt_lt_card_of_forall_sum_le (h.forall_sum_le_of_sum_eq hS hSs) hv
  -- The row is nonempty, as `S` has weight `s`, so `d = h(v).choose r` is positive.
  have hd : 0 < d := by
    have hW := (wedgeMultiplicity_pos_iff w k s).mpr ⟨S, hS, hSs⟩
    rw [h.multiplicity] at hW
    split_ifs at hW
    · exact Nat.pos_of_mul_pos_right hW
    · omega
  set r := k - #{a | w a < v}
  set e := #{a | w a = v}
  have hre : r ≤ e := by
    by_contra hre
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hE1
    omega
  -- The two binomial ratios next to `e.choose r = d`.
  have h1 := Nat.choose_succ_right_eq e r
  have h2 := Nat.choose_succ_right_eq e (r - 1)
  rw [Nat.sub_add_cancel (by omega : 0 < r), show e - (r - 1) = e - r + 1 by omega, ← hE1] at h2
  rw [← hE1] at h1
  refine Nat.eq_of_mul_eq_mul_left hd ?_
  calc d * (eulerianNumber n 1 * ((r + 1) * (e - r + 1)))
      = (#{a | w a = v - 1} * e.choose (r + 1) + #{a | w a = v + 1} * e.choose (r - 1)) *
          ((r + 1) * (e - r + 1)) := by rw [← hE2]; ring
    _ = #{a | w a = v - 1} * (e.choose (r + 1) * (r + 1)) * (e - r + 1) +
        #{a | w a = v + 1} * (e.choose (r - 1) * (e - r + 1)) * (r + 1) := by ring
    _ = _ := by rw [h1, ← h2]; ring

/-- The occupancy-ratio form of `TauCeti.hasEulerianExteriorWeights.mul_eulerianNumber_one_eq'`.
Let `T` be a `k`-subset of the greatest weight `s + n - 1` with lightest weight `v'`, let
`r' = k - #{a | v' < w a}` be its number of members of weight `v'`, and `t' = #{a | w a = v'} - r'`
the number of indices of weight `v'` it omits. Then
`A(n, 1) (r' + 1) (t' + 1) = #{a | w a = v' + 1} t' (t' + 1) + #{a | w a = v' - 1} r' (r' + 1)`.
-/
theorem eulerianNumber_one_mul_eq' (h : hasEulerianExteriorWeights w k n d s)
    (hT : T.card = k) (hTs : ∑ a ∈ T, w a = s + n - 1) {v' : ℤ} (hv' : IsLeast (w '' T) v') :
    eulerianNumber n 1 *
        ((k - #{a | v' < w a} + 1) * (#{a | w a = v'} - (k - #{a | v' < w a}) + 1)) =
      #{a | w a = v' + 1} * (#{a | w a = v'} - (k - #{a | v' < w a})) *
          (#{a | w a = v'} - (k - #{a | v' < w a}) + 1) +
        #{a | w a = v' - 1} * (k - #{a | v' < w a}) * (k - #{a | v' < w a} + 1) := by
  -- Negating the weights exchanges subsets of greatest and least total weight.
  have hv'' := (forall_sum_neg_le_and_isGreatest (h.forall_sum_le_of_sum_eq' hT hTs) hv').2
  have := h.neg.eulerianNumber_one_mul_eq hT (by rw [Finset.sum_neg_distrib, hTs]; ring) hv''
  simpa only [neg_eq_neg_sub_iff, neg_eq_neg_add_iff, neg_inj, neg_lt_neg_iff] using this

/-- The extremal data of an Eulerian row with `2 k ≤ m`: the scale `d` is positive, and there
are weights `v ≤ v'` satisfying the width equation for which `d` counts both the lightest and the
heaviest `k`-subsets. -/
theorem exists_extremal (h : hasEulerianExteriorWeights w k n d s) (hkm : 2 * k ≤ m) :
    0 < d ∧ ∃ v v' : ℤ, v ≤ v' ∧
      ∑ a with w a < v, (v - w a) + ∑ a with v' < w a, (w a - v') + k * (v' - v) = n - 1 ∧
      d = (#{a | w a = v}).choose (k - #{a | w a < v}) ∧
      d = (#{a | w a = v'}).choose (k - #{a | v' < w a}) := by
  -- Some `k`-subset exists, so the row is nonempty and `m.choose k = n! d` is positive.
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
    (n := k) (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  have hn : 0 < n := by
    have := h.sum_mem_Ico hU
    rw [Set.mem_Ico] at this
    omega
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd => by
    have := h.choose_eq hn
    rw [hd, Nat.mul_zero] at this
    exact (Nat.choose_pos (by omega : k ≤ m)).ne' this
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- In degree zero, `1 = n! d` forces `n = d = 1`; take `v` and `v'` below and above every
    -- weight, so that both sums vanish.
    have h1 := h.choose_eq hn
    rw [Nat.choose_zero_right, eq_comm, mul_eq_one, Nat.factorial_eq_one] at h1
    have hB (a : Fin m) : -∑ b, |w b| ≤ w a ∧ w a ≤ ∑ b, |w b| :=
      abs_le.mp (Finset.single_le_sum (fun b _ => abs_nonneg (w b)) (Finset.mem_univ a))
    have hB0 : 0 ≤ ∑ b, |w b| := Finset.sum_nonneg fun b _ => abs_nonneg (w b)
    refine ⟨hd, -∑ b, |w b|, ∑ b, |w b|, by omega, ?_, by simp [h1.2], by simp [h1.2]⟩
    rw [Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (hB a).1.not_gt,
      Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (hB a).2.not_gt]
    push_cast
    omega
  obtain ⟨S, hS, hSs⟩ := h.exists_card_eq_sum_eq hn hd
  obtain ⟨T, hT, hTs⟩ := h.exists_card_eq_sum_eq' hn hd
  obtain ⟨j, hj, hjS⟩ := S.exists_max_image w (Finset.card_pos.mp (hS ▸ hk))
  obtain ⟨j', hj', hjT⟩ := T.exists_min_image w (Finset.card_pos.mp (hT ▸ hk))
  have hv : IsGreatest (w '' S) (w j) :=
    ⟨Set.mem_image_of_mem w hj, by rintro _ ⟨a, ha, rfl⟩; exact hjS a ha⟩
  have hv' : IsLeast (w '' T) (w j') :=
    ⟨Set.mem_image_of_mem w hj', by rintro _ ⟨a, ha, rfl⟩; exact hjT a ha⟩
  exact ⟨hd, w j, w j', h.le_of_mem_image_of_sum_eq hkm hS hSs hT hTs hv.1 hv'.1,
    h.width_eq hS hSs hT hTs hv hv', h.eq_choose hS hSs hv, h.eq_choose' hT hTs hv'⟩

end hasEulerianExteriorWeights

end TauCeti
