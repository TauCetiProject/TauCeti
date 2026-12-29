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
`v`.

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
two binomial equations for `h`.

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
* `TauCeti.hasEulerianExteriorWeights.width_eq`: the width equation.
* `TauCeti.hasEulerianExteriorWeights.eq_choose` and
  `TauCeti.hasEulerianExteriorWeights.eq_choose'`: the scale `d` of an Eulerian row is the
  number of lightest, and of heaviest, `k`-subsets.
* `TauCeti.hasEulerianExteriorWeights.exists_extremal`: if `2 k ≤ m`, then `d > 0`
  and there are weights `v ≤ v'` satisfying the width equation for which `d` counts both the
  lightest and the heaviest `k`-subsets.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Appendix B, Lemmas B.2 and B.3.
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
