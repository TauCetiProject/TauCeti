/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.ElementaryPredictableSet
public import TauCeti.Probability.Process.SimpleProcess.NormalForm
import TauCeti.MeasureTheory.Integral.Bochner.LevelSet
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Order.Monotone.Basic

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

A bound on the expected elementary integrals of these indicators also bounds the ones of all real
simple processes `V` with values in `[-1, 1]`: if `E[(1_S ● X)_t] ≤ C` for every `S`, then
`E[(V ● X)_t] ≤ 2 C - E[X_t - X_⊥]`. Let `W` be equal to `(V + 1) / 2` on `(⊥, t]` and to `0`
elsewhere. Along a grid adapted to `V`, the integral of `W` at time `t` is a sum of products of
weights with values in `[0, 1]` and increments of `X`. Each weight is an average of indicators of
its level sets, up to a uniform error `δ`, so replacing it by the best of them decreases the
expectation of its product with an increment `Z` by at most `δ E[|Z|]`, which is arbitrarily small.
This uses neither conditional expectations nor any finiteness of the measure.

## Main definitions

* `TauCeti.ElementaryPredictableSet.ofGridSeq τ n A`: the set `⋃_{k < n} (τ k, τ (k + 1)] × A k`.

## Main statements

* `TauCeti.ElementaryPredictableSet.integral_indicator_ofGridSeq_apply`: the elementary integral of
  the indicator of `ofGridSeq τ n A`.
* `TauCeti.ElementaryPredictableSet.exists_monotone_integral_indicator_apply_eq_sum`: the elementary
  integral of the indicator of an elementary predictable set is a sum along a grid.
* `TauCeti.ElementaryPredictableSet.forall_integral_integral_indicator_le_iff`: a bound on the
  expected elementary integrals of all indicators is a bound on the expected sums along all grids.
* `TauCeti.SimpleProcess.integral_integral_le_two_mul_sub`: it also bounds the expected elementary
  integrals of all real simple processes with values in `[-1, 1]`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped TauCeti.SimpleProcess

namespace TauCeti.ElementaryPredictableSet

section Defs

variable {ι Ω : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  {τ : ℕ → ι} {n : ℕ} {A : ℕ → Set Ω}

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
    have hkj : k ≠ j := fun h ↦ hpq (by rw [h])
    exact Set.disjoint_prod.2 (.inl (Set.disjoint_left.2 fun _ ↦
      hτ.notMem_Ioc_of_mem_Ioc_of_ne hk hj hkj))

variable (hτ : MonotoneOn τ (Set.Iic n)) (hA : ∀ k < n, MeasurableSet[𝓕 (τ k)] (A k))

@[simp] theorem setBot_ofGridSeq : (ofGridSeq τ n A hτ hA).setBot = ∅ := (rfl)

/-- The index of `ofGridSeq τ n A` consists of the nonempty intervals of the grid. -/
@[simp, grind =]
theorem mem_I_ofGridSeq {p : ι × ι} : p ∈ (ofGridSeq τ n A hτ hA).I ↔
    ∃ k < n, τ k < τ (k + 1) ∧ (τ k, τ (k + 1)) = p := by
  simp [ofGridSeq, and_assoc]

/-- The set of `ofGridSeq τ n A` over a nonempty interval `(τ k, τ (k + 1)]` is `A k`. -/
@[simp]
theorem set_ofGridSeq {k : ℕ} (hk : k < n) (hk' : τ k < τ (k + 1)) :
    (ofGridSeq τ n A hτ hA).set (τ k, τ (k + 1)) = A k := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset ?_)
    (Set.subset_biUnion_of_mem (u := A) ⟨hk, hk', rfl⟩)
  rintro j ⟨hj, hj', h⟩
  rw [hτ.injOn_prodMk_succ ⟨hj, hj'⟩ ⟨hk, hk'⟩ h]

/-- The elementary predictable set of the empty grid is empty. -/
@[simp]
theorem ofGridSeq_zero (τ : ℕ → ι) (A : ℕ → Set Ω) (hτ : MonotoneOn τ (Set.Iic 0))
    (hA : ∀ k < 0, MeasurableSet[𝓕 (τ k)] (A k)) :
    ofGridSeq τ 0 A hτ hA = ∅ := by
  ext <;> simp [ofGridSeq]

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
  · simpa using hτ.injOn_prodMk_succ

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

/-- The endpoints of the indicator of an elementary predictable set are endpoints of its
intervals. -/
theorem endpoints_indicator_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (S : ElementaryPredictableSet 𝓕) (e : E) :
    (S.indicator e).endpoints ⊆ S.I.image Prod.fst ∪ S.I.image Prod.snd := by
  rw [SimpleProcess.endpoints_def]
  have h := S.support_value_indicator_subset e
  exact union_subset_union (image_subset_image h) (image_subset_image h)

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
  have hmeas' (k : ℕ) : MeasurableSet[𝓕 (τ (min k n))]
      (if k < n then {ω | (τ (k + 1), ω) ∈ (S : Set (ι × Ω))} else ∅) := by
    split_ifs with hk
    · rw [hmin k hk.le]
      exact hmeas k hk
    · exact @MeasurableSet.empty _ (𝓕 _)
  refine ⟨n, fun k ↦ τ (min k n), fun k ↦ if k < n then {ω | (τ (k + 1), ω) ∈ (S : Set (ι × Ω))}
    else ∅, hτ.monotoneOn.comp_inf_right, by simp [hτ0], by simp [hτn], hmeas',
    fun e B X ω ↦ ?_⟩
  rw [← hτn, SimpleProcess.integral_apply_eq_sum _ X hτ.monotoneOn hτ0 fun k hk x hx ↦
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

/-! ### From elementary predictable sets to bounded simple processes -/

namespace TauCeti.SimpleProcess

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  {X : ι → Ω → ℝ} {P : Measure Ω} {t : ι} {C : ℝ}

/-- **From indicators to bounded simple processes.** If the expected elementary integrals at time
`t` of the indicators of elementary predictable sets are at most `C`, then the expected elementary
integral at time `t` of a real simple process, whose value at each time in `(⊥, t]` is almost surely
in `[-1, 1]`, is at most `2 C - E[X_t - X_⊥]`. If `C` is the supremum over the sets `S`, this
constant is the best possible, as the processes `V` equal to `2 1_S - 1` on `(⊥, t]` and to `0`
elsewhere show. -/
theorem integral_integral_le_two_mul_sub (hX : ∀ s ≤ t, Integrable (X s) P)
    (hC : ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C)
    (V : SimpleProcess ℝ 𝓕) (hV : ∀ s ∈ Set.Ioc ⊥ t, ∀ᵐ ω ∂P, |V s ω| ≤ 1) :
    ∫ ω, (V ● X) t ω ∂P ≤ 2 * C - (∫ ω, X t ω ∂P - ∫ ω, X ⊥ ω ∂P) := by
  obtain ⟨n, τ, hτ, hτ0, rfl, havoid⟩ :=
    V.endpoints.exists_strictMonoOn_Iic_forall_notMem_Ioo (bot_le (a := t))
  -- freeze the grid after `n`
  set s : ℕ → ι := fun k ↦ τ (min k n)
  have hsk (k : ℕ) (hk : k ≤ n) : s k = τ k := by simp only [s, min_eq_left hk]
  have hs : Monotone s := hτ.monotoneOn.comp_inf_right
  have hsn (k : ℕ) : s k ≤ τ n := (hs (le_max_left k n)).trans_eq (by simp [s])
  let Z (k : ℕ) (ω : Ω) : ℝ := X (s (k + 1)) ω - X (s k) ω
  have hZ (k : ℕ) : Integrable (Z k) P := (hX _ (hsn _)).sub (hX _ (hsn _))
  let w (k : ℕ) (ω : Ω) : ℝ := (V (τ (k + 1)) ω + 1) / 2
  have hw (k : ℕ) (hk : k < n) : Measurable[𝓕 (s k)] (w k) := by
    rw [hsk k hk.le]
    exact ((V.stronglyMeasurable_apply_of_notMem_Ioo (havoid k hk)).measurable.add_const 1
      ).div_const 2
  have hw1 (k : ℕ) (hk : k < n) : ∀ᵐ ω ∂P, 0 ≤ w k ω ∧ w k ω ≤ 1 := by
    filter_upwards [hV _ ⟨hτ0 ▸ hτ n.zero_le hk k.succ_pos,
      hτ.monotoneOn hk Set.self_mem_Iic hk⟩] with ω hω
    constructor <;> simp only [w] <;> linarith [abs_le.1 hω]
  have hwZ (k : ℕ) (hk : k ∈ range n) : Integrable (fun ω ↦ w k ω * Z k ω) P :=
    (hZ k).bdd_mul (c := 1) ((hw k (mem_range.1 hk)).mono (𝓕.le _) le_rfl).aestronglyMeasurable
      ((hw1 k (mem_range.1 hk)).mono fun ω h ↦ abs_le.2 ⟨by linarith [h.1], h.2⟩)
  have hle : ∑ k ∈ range n, ∫ ω, w k ω * Z k ω ∂P ≤ C := by
    refine sum_integral_mul_le_of_forall_sum_setIntegral_le (fun k _ ↦ 𝓕.le (s k))
      (fun k _ ↦ hZ k) (fun A hA ↦ ?_) (fun k hk ↦ hw k (mem_range.1 hk))
      (fun k hk ↦ (hw1 k (mem_range.1 hk)).mono fun _ h ↦ h.1)
      fun k hk ↦ (hw1 k (mem_range.1 hk)).mono fun _ h ↦ h.2
    have h := ElementaryPredictableSet.forall_integral_integral_indicator_le_iff.1 hC n s A hs
      (hsn n) hA
    rw [integral_finsetSum _ fun k _ ↦ (hZ k).indicator (𝓕.le _ _ (hA k))] at h
    simpa only [integral_indicator (𝓕.le _ _ (hA _))] using h
  -- `V = 2 w - 1` on the grid, and the increments of `X` add up to `X t - X ⊥`
  have hVX (ω : Ω) : (V ● X) (τ n) ω =
      2 * ∑ k ∈ range n, w k ω * Z k ω - (X (τ n) ω - X ⊥ ω) := by
    have htel := sum_range_sub (fun k ↦ X (s k) ω) n
    rw [hsk n le_rfl, hsk 0 n.zero_le, hτ0] at htel
    rw [V.integral_apply_eq_sum X hτ.monotoneOn hτ0 havoid, ← htel, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk := mem_range.1 hk
    simp only [Z, w, hsk k hk.le, hsk (k + 1) hk, ContinuousLinearMap.mul_apply']
    ring
  have hXX : Integrable (fun ω ↦ X (τ n) ω - X ⊥ ω) P := (hX _ le_rfl).sub (hX _ bot_le)
  simp only [hVX]
  rw [integral_sub ((integrable_finsetSum _ hwZ).const_mul 2) hXX,
    integral_const_mul, integral_finsetSum _ hwZ, integral_sub (hX _ le_rfl) (hX _ bot_le)]
  linarith

end TauCeti.SimpleProcess
