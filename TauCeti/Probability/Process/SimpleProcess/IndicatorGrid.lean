/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.ElementaryPredictableSet
import TauCeti.Order.Interval.Finite
import TauCeti.Probability.Process.SimpleProcess.NormalForm

/-!
# Elementary predictable sets on a grid

For a nondecreasing grid `τ 0 ≤ τ 1 ≤ ⋯ ≤ τ n` of times and events `A k` known at time `τ k`,
`ElementaryPredictableSet.ofGridSeq τ n A` is the elementary predictable set
`⋃_{k < n} (τ k, τ (k + 1)] × A k`. The elementary integral of its indicator is the gain of the
strategy that holds one unit between `τ k` and `τ (k + 1)` on the event `A k`, and nothing outside.

Conversely, the elementary integral at time `t` of the indicator of any elementary predictable set
is such a sum along a grid from `⊥` to `t`: the endpoints of the rectangles cut `[⊥, t]` into
intervals on which the section of the set does not depend on time. So a statement about the
elementary integrals at time `t` of the indicators of all elementary predictable sets is the same as
a statement about the sums `∑_{k < n} 1_{A k} (X (s (k + 1)) - X (s k))` along all grids before `t`.

## Main definitions

* `TauCeti.ElementaryPredictableSet.ofGridSeq τ n A`: the set `⋃_{k < n} (τ k, τ (k + 1)] × A k`.

## Main statements

* `TauCeti.ElementaryPredictableSet.integral_indicator_ofGridSeq_apply`: the elementary integral of
  the indicator of `ofGridSeq τ n A`.
* `TauCeti.ElementaryPredictableSet.exists_monotone_integral_indicator_apply_eq_sum`: the elementary
  integral of the indicator of an elementary predictable set is a sum along a grid.
* `TauCeti.ElementaryPredictableSet.forall_integral_integral_indicator_le_iff`: a bound on the
  expected elementary integrals of all indicators is a bound on the expected sums along all grids.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped TauCeti.SimpleProcess

namespace TauCeti.ElementaryPredictableSet

section Defs

variable {ι Ω : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  {τ : ℕ → ι} {n : ℕ} {A : ℕ → Set Ω}

omit [OrderBot ι] in
/-- On a nondecreasing grid, a nonempty interval between consecutive points determines its index. -/
private theorem eq_of_grid_pair_eq (hτ : MonotoneOn τ (Set.Iic n)) {j k : ℕ} (hj : j < n)
    (hk : k < n) (hj' : τ j < τ (j + 1)) (hk' : τ k < τ (k + 1))
    (h : (τ j, τ (j + 1)) = (τ k, τ (k + 1))) : j = k := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact absurd (hj'.trans_le (hτ hj hk.le hjk)) (h₁ ▸ lt_irrefl _)
  · rfl
  · exact absurd (hk'.trans_le (hτ hk hj.le hjk)) (h₁ ▸ lt_irrefl _)

open scoped Classical in
/-- The elementary predictable set `⋃_{k < n} (τ k, τ (k + 1)] × A k`, for a grid `τ` nondecreasing
on `0, …, n` and events `A k` known at time `τ k`. Its index consists of the nonempty intervals of
the grid. -/
def ofGridSeq (τ : ℕ → ι) (n : ℕ) (A : ℕ → Set Ω) (hτ : MonotoneOn τ (Set.Iic n))
    (hA : ∀ k < n, MeasurableSet[𝓕 (τ k)] (A k)) : ElementaryPredictableSet 𝓕 where
  setBot := ∅
  I := {k ∈ range n | τ k < τ (k + 1)}.image fun k ↦ (τ k, τ (k + 1))
  set p := ⋃ k ∈ {k | k < n ∧ τ k < τ (k + 1) ∧ (τ k, τ (k + 1)) = p}, A k
  le_of_mem_I p hp := by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hp
    exact (mem_filter.1 hk).2.le
  set_eq_empty p hp := by
    simp only [Set.iUnion_eq_empty]
    rintro k ⟨hk, hk', rfl⟩
    exact absurd (mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 hk, hk'⟩)) hp
  measurableSet_setBot := @MeasurableSet.empty _ (𝓕 ⊥)
  measurableSet_set p := by
    refine MeasurableSet.biUnion (Set.to_countable _) ?_
    rintro k ⟨hk, -, rfl⟩
    exact hA k hk
  pairwiseDisjoint := by
    intro p hp q hq hpq
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨k, hk, rfl⟩ := mem_image.1 (mem_coe.1 hq)
    have hj := mem_range.1 (mem_filter.1 hj).1
    have hk := mem_range.1 (mem_filter.1 hk).1
    refine Set.disjoint_prod.2 (.inl ?_)
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact Set.Ioc_disjoint_Ioc_of_le (hτ hj hk.le hjk)
    · exact absurd rfl hpq
    · exact (Set.Ioc_disjoint_Ioc_of_le (hτ hk hj.le hjk)).symm

variable (hτ : MonotoneOn τ (Set.Iic n)) (hA : ∀ k < n, MeasurableSet[𝓕 (τ k)] (A k))

@[simp] theorem setBot_ofGridSeq : (ofGridSeq τ n A hτ hA).setBot = ∅ := (rfl)

/-- The index of `ofGridSeq τ n A` consists of the nonempty intervals of the grid. -/
theorem mem_I_ofGridSeq {p : ι × ι} : p ∈ (ofGridSeq τ n A hτ hA).I ↔
    ∃ k < n, τ k < τ (k + 1) ∧ (τ k, τ (k + 1)) = p := by
  simp [ofGridSeq, and_assoc]

/-- The set of `ofGridSeq τ n A` over a nonempty interval `(τ k, τ (k + 1)]` is `A k`. -/
theorem set_ofGridSeq {k : ℕ} (hk : k < n) (hk' : τ k < τ (k + 1)) :
    (ofGridSeq τ n A hτ hA).set (τ k, τ (k + 1)) = A k := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset ?_)
    (Set.subset_biUnion_of_mem (u := A) ⟨hk, hk', rfl⟩)
  rintro j ⟨hj, hj', h⟩
  rw [eq_of_grid_pair_eq hτ hj hk hj' hk' h]

/-- A sum over the index of `ofGridSeq τ n A`, of a function vanishing on empty intervals, is a sum
over the grid. -/
theorem sum_I_ofGridSeq {M : Type*} [AddCommMonoid M] (g : ι × ι → M)
    (hg : ∀ k < n, ¬τ k < τ (k + 1) → g (τ k, τ (k + 1)) = 0) :
    ∑ p ∈ (ofGridSeq τ n A hτ hA).I, g p = ∑ k ∈ range n, g (τ k, τ (k + 1)) := by
  classical
  have hI : (ofGridSeq τ n A hτ hA).I =
      {k ∈ range n | τ k < τ (k + 1)}.image fun k ↦ (τ k, τ (k + 1)) := by
    ext p
    simp [mem_I_ofGridSeq, and_assoc]
  rw [hI, sum_image, sum_filter]
  · refine sum_congr rfl fun k hk ↦ ?_
    split_ifs with h
    · rfl
    · exact (hg k (mem_range.1 hk) h).symm
  · intro j hj k hk h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj hk
    exact eq_of_grid_pair_eq hτ hj.1 hk.1 hj.2 hk.2 h

/-- The set described by `ofGridSeq τ n A` is `⋃_{k < n} (τ k, τ (k + 1)] × A k`. -/
@[simp]
theorem coe_ofGridSeq : (ofGridSeq τ n A hτ hA : Set (ι × Ω)) =
    ⋃ k < n, Set.Ioc (τ k) (τ (k + 1)) ×ˢ A k := by
  ext ⟨t, ω⟩
  simp only [mem_coe_iff, setBot_ofGridSeq, Set.mem_empty_iff_false, and_false, false_or,
    mem_I_ofGridSeq, Set.mem_iUnion, Set.mem_prod, exists_prop]
  constructor
  · rintro ⟨_, ⟨k, hk, hk', rfl⟩, ht, hω⟩
    exact ⟨k, hk, ht, by rwa [set_ofGridSeq hτ hA hk hk'] at hω⟩
  · rintro ⟨k, hk, ht, hω⟩
    have hk' : τ k < τ (k + 1) := ht.1.trans_le ht.2
    exact ⟨_, ⟨k, hk, hk', rfl⟩, ht, by rwa [set_ofGridSeq hτ hA hk hk']⟩

end Defs

section Integral

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G}

/-- The elementary integral of the indicator of `⋃_{k < n} (τ k, τ (k + 1)] × A k`, times `e`, is
the sum over `k < n` of the increments of `X` over `(τ k ∧ t, τ (k + 1) ∧ t]` on the event `A k`,
paired with `e`. -/
theorem integral_indicator_ofGridSeq_apply {τ : ℕ → ι} {n : ℕ} {A : ℕ → Set Ω}
    (hτ : MonotoneOn τ (Set.Iic n)) (hA : ∀ k < n, MeasurableSet[𝓕 (τ k)] (A k)) (e : E)
    (X : ι → Ω → F) (t : ι) (ω : Ω) :
    ((ofGridSeq τ n A hτ hA).indicator e ●[B] X) t ω = ∑ k ∈ range n,
      (A k).indicator (fun ω ↦ B e (X (min (τ (k + 1)) t) ω - X (min (τ k) t) ω)) ω := by
  have h0 (k : ℕ) (hk : k < n) (hk' : ¬τ k < τ (k + 1)) : τ (k + 1) = τ k :=
    (not_lt.1 hk').antisymm (hτ hk.le hk k.le_succ)
  rw [integral_indicator_apply, sum_I_ofGridSeq hτ hA
    (fun p ↦ ((ofGridSeq τ n A hτ hA).set p).indicator
      (fun ω ↦ B e (X (min p.2 t) ω - X (min p.1 t) ω)) ω) fun k hk hk' ↦ by simp [h0 k hk hk']]
  refine sum_congr rfl fun k hk ↦ ?_
  by_cases hk' : τ k < τ (k + 1)
  · rw [set_ofGridSeq hτ hA (mem_range.1 hk) hk']
  · simp [h0 k (mem_range.1 hk) hk']

/-- The endpoints of the indicator of an elementary predictable set are endpoints of its
intervals. -/
private theorem endpoints_indicator_subset [DecidableEq ι] (S : ElementaryPredictableSet 𝓕)
    (e : E) : (S.indicator e).endpoints ⊆ S.I.image Prod.fst ∪ S.I.image Prod.snd := by
  rw [SimpleProcess.endpoints_def]
  have h := S.support_value_indicator_subset e
  exact union_subset_union (image_subset_image h) (image_subset_image h)

/-- **Grid presentation of the elementary integral of an indicator.** For an elementary predictable
set `S` and a time `t`, there are a nondecreasing grid `s` from `s 0 = ⊥` to `s n = t` and events
`A k` known at time `s k` such that the elementary integral at time `t` of `1_S e`, against every
process `X`, is `∑_{k < n} 1_{A k} B e (X (s (k + 1)) - X (s k))`. -/
theorem exists_monotone_integral_indicator_apply_eq_sum (S : ElementaryPredictableSet 𝓕) (t : ι) :
    ∃ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s ∧ s 0 = ⊥ ∧ s n = t ∧
      (∀ k, MeasurableSet[𝓕 (s k)] (A k)) ∧ ∀ (e : E) (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) ω,
        (S.indicator e ●[B] X) t ω = ∑ k ∈ range n,
          (A k).indicator (fun ω ↦ B e (X (s (k + 1)) ω - X (s k) ω)) ω := by
  classical
  obtain ⟨n, τ, hτ, hτ0, hτn, havoid⟩ := (S.I.image Prod.fst ∪ S.I.image Prod.snd
    ).exists_strictMonoOn_Iic_forall_notMem_Ioo (bot_le (a := t))
  have hmeas (k : ℕ) (hk : k < n) :
      MeasurableSet[𝓕 (τ k)] {ω | (τ (k + 1), ω) ∈ (S : Set (ι × Ω))} := by
    have h := ((S.indicator (1 : ℝ)).stronglyMeasurable_apply_of_notMem_Ioo fun x hx ↦
      havoid k hk x (S.endpoints_indicator_subset (1 : ℝ) hx)).measurable
        (measurableSet_singleton 1)
    refine (congrArg _ (Set.ext fun ω ↦ ?_)).mp h
    by_cases hω : (τ (k + 1), ω) ∈ (S : Set (ι × Ω)) <;> simp [hω]
  have hmin (k : ℕ) (hk : k ≤ n) : min k n = k := min_eq_left hk
  refine ⟨n, fun k ↦ τ (min k n), fun k ↦ if k < n then {ω | (τ (k + 1), ω) ∈ (S : Set (ι × Ω))}
    else ∅, fun j k hjk ↦ hτ.monotoneOn (Set.mem_Iic.2 (min_le_right _ _))
      (Set.mem_Iic.2 (min_le_right _ _))
      (min_le_min_right n hjk), by simp [hτ0], by simp [hτn], fun k ↦ ?_, fun e B X ω ↦ ?_⟩
  · change MeasurableSet[𝓕 (τ (min k n))] (if k < n then _ else _)
    split_ifs with hk
    · rw [hmin k hk.le]
      exact hmeas k hk
    · exact @MeasurableSet.empty _ (𝓕 _)
  · rw [← hτn, SimpleProcess.integral_apply_eq_sum _ X hτ.monotoneOn hτ0 fun k hk x hx ↦
      havoid k hk x (S.endpoints_indicator_subset e hx)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk := mem_range.1 hk
    simp only [hk, ite_true, hmin k hk.le, hmin (k + 1) hk, S.indicator_apply]
    by_cases hω : (τ (k + 1), ω) ∈ (S : Set (ι × Ω)) <;> simp [hω]

/-- The expected elementary integrals at time `t` of the indicators of all elementary predictable
sets are at most `C` if and only if the expected gains
`E[∑_{k < n} 1_{A k} (X (s (k + 1)) - X (s k))]` are, for all nondecreasing grids `s` with
`s n ≤ t` and all events `A k` known at time `s k`. -/
theorem forall_integral_integral_indicator_le_iff {P : Measure Ω} {X : ι → Ω → ℝ} {t : ι} {C : ℝ} :
    (∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C) ↔
      ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → s n ≤ t →
        (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
        ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C := by
  refine ⟨fun h n s A hs hst hA ↦ ?_, fun h S ↦ ?_⟩
  · refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans_le
      (h (ofGridSeq s n A (hs.monotoneOn _) fun k _ ↦ hA k))
    rw [integral_indicator_ofGridSeq_apply]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk : k + 1 ≤ n := mem_range.1 hk
    simp [min_eq_left ((hs hk).trans hst), min_eq_left ((hs (k.le_succ.trans hk)).trans hst)]
  · obtain ⟨n, s, A, hs, -, hsn, hA, hsum⟩ :=
      S.exists_monotone_integral_indicator_apply_eq_sum (E := ℝ) (F := ℝ) (G := ℝ) t
    simpa [hsum] using h n s A hs hsn.le hA

end Integral

end TauCeti.ElementaryPredictableSet
