/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Eulerian
public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Histogram
public import Mathlib.Order.Bounds.Defs

/-!
# Extremal occupancies and the width of an Eulerian exterior power

Among the `k`-element subsets of an integer weight list, those of least total weight are
characterized by an exchange property: swapping a selected index for an unselected one never
lowers the total. Such a subset contains every index lighter than its heaviest member `v`,
so it fills every weight below `v` and none above, and all subsets of least total weight have
the same weight histogram, although the subsets themselves need not be unique. Dually, a subset
of greatest total weight contains every index heavier than its lightest member `v'`.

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
* `TauCeti.hasEulerianExteriorWeights.width_eq`: the width equation.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Appendix B, Lemmas B.2 and B.3.
-/

public section

namespace TauCeti

variable {m : ℕ} {w : Fin m → ℤ} {S S' T : Finset (Fin m)}

/-! ### Subsets of least and greatest total weight -/

/-- Exchanging a member `j` of `S` for a non-member `i` keeps the size and changes the total
weight by `w i - w j`. -/
private theorem card_insert_erase_and_sum_insert_erase {i j : Fin m} (hi : i ∉ S) (hj : j ∈ S) :
    (insert i (S.erase j)).card = S.card ∧
      ∑ a ∈ insert i (S.erase j), w a = ∑ a ∈ S, w a - w j + w i := by
  have hi' : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.mpr ⟨j, hj⟩
  refine ⟨by rw [Finset.card_insert_of_notMem hi', hcard]; omega, ?_⟩
  rw [Finset.sum_insert hi', ← Finset.add_sum_erase S w hj]
  ring

/-- In a subset of least total weight among those of its size, every member weighs at most
every non-member. -/
theorem weight_le_of_forall_sum_le
    (hS : ∀ T : Finset (Fin m), T.card = S.card → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a)
    {i j : Fin m} (hj : j ∈ S) (hi : i ∉ S) : w j ≤ w i := by
  obtain ⟨hcard, hsum⟩ := card_insert_erase_and_sum_insert_erase (w := w) hi hj
  have := hS _ hcard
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
  obtain ⟨hcard, hsum⟩ := card_insert_erase_and_sum_insert_erase (w := w) hi hj
  have := hT _ hcard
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

end hasEulerianExteriorWeights

end TauCeti
