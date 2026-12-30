/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.Order.Disjointed
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Measure.DisjointUnion
import TauCeti.Probability.Independence.Sign

/-!
# Lévy's inequalities for symmetric summands in a normed space

Let `X 0, X 1, …` be independent random vectors in a real normed space and let
`S k = TauCeti.Probability.partialSum X k = ∑ i < k, X i`. If `X 0, …, X (N - 1)` are symmetric,
that is, `-X i` has the law of `X i`, then for every real `t`

  `P(∃ k ≤ N, t < ‖S k‖) ≤ 2 P(t < ‖S N‖)` and `P(∃ i < N, t < ‖X i‖) ≤ 2 P(t < ‖S N‖)`.

Both are proved by the reflection principle. Split the left event according to the first index
at which the threshold is exceeded. For the maximal partial sum, flipping the signs of the summands
from that index `k` on keeps the joint law and the first-passage event and turns `S N` into
`2 S k - S N`. For the maximal summand, flipping all signs except that of `X i` turns `S N` into
`2 X i - S N`. Since `‖2 v‖ = 2 ‖v‖`, one of the two sums exceeds `t` whenever `‖v‖` does.
The same reflection, flipping the signs of the summands outside a set `s` of indices below `N`,
gives `P(t < ‖∑ i ∈ s, X i‖) ≤ 2 P(t < ‖S N‖)`; no first-passage decomposition is needed there.
The abstract steps are `MeasureTheory.MeasurePreserving.measure_le_two_mul_measure_inter`, the
first-passage summation `MeasureTheory.measure_biUnion_range_le_of_disjointed` and the norm step
`TauCeti.lt_norm_or_lt_norm_of_add_eq`.

The identity `‖2 v‖ = 2 ‖v‖` is where the real normed space is needed, and some such hypothesis
is: in the normed group `AddCircle 1`, with every `X i` the constant `1/2` (which is symmetric,
since `-1/2 = 1/2` there), `N = 2` and `t = 1/4`, both left sides are `1` and both right sides `0`.

## Main results

* `ProbabilityTheory.iIndepFun.measure_exists_lt_norm_partialSum_le`: Lévy's inequality for the
  maximal partial sum.
* `ProbabilityTheory.iIndepFun.measure_exists_lt_norm_le`: Lévy's inequality for the maximal
  summand.
* `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_le`: the same bound for the sum over any subset
  of the first `N` indices, in particular for an increment `S N - S j`.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991, Proposition 2.3,
  (2.6) and (2.7), p. 47.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open TauCeti.Probability (partialSum partialSum_apply)

namespace TauCeti.Probability

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → E}

/-- An independent family whose first `N` coordinates are symmetric agrees on them with an
independent family of symmetric random vectors that vanishes from `N` on. -/
private theorem exists_symmetric_eq (hind : iIndepFun X μ) {N : ℕ}
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) :
    ∃ Y : ℕ → Ω → E, iIndepFun Y μ ∧ (∀ i, IdentDistrib (fun ω ↦ -Y i ω) (Y i) μ μ) ∧
      ∀ i < N, Y i = X i := by
  refine ⟨fun i ω ↦ if i < N then X i ω else 0,
    hind.comp (fun i (x : E) ↦ if i < N then x else 0) fun i ↦ ?_, fun i ↦ ?_,
    fun i hi ↦ by simp [hi]⟩
  · by_cases hi : i < N <;> simp [hi, measurable_id', measurable_const]
  · by_cases hi : i < N
    · simpa [hi] using hsymm i hi
    · simpa [hi] using IdentDistrib.refl (μ := μ) (aemeasurable_const (b := (0 : E)))

/-- Flipping the signs of the coordinates of `y` in `{i | p i}`. -/
private def reflect (p : ℕ → Prop) [DecidablePred p] (y : ℕ → E) : ℕ → E :=
  fun i ↦ if p i then -y i else y i

variable [MeasurableNeg E]

private theorem measurable_reflect (p : ℕ → Prop) [DecidablePred p] :
    Measurable (reflect (E := E) p) :=
  Measurable.of_eval fun i ↦ by
    by_cases h : p i <;> simp only [reflect, h, ite_true, ite_false] <;> fun_prop

/-- Sign flips preserve the joint law of an independent family of symmetric random vectors. -/
private theorem measurePreserving_reflect (hind : iIndepFun X μ)
    (hsymm : ∀ i, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (p : ℕ → Prop) [DecidablePred p] :
    MeasurePreserving (reflect p) (μ.map fun ω i ↦ X i ω) (μ.map fun ω i ↦ X i ω) := by
  have hY : AEMeasurable (fun ω i ↦ X i ω) μ :=
    AEMeasurable.of_eval fun i ↦ (hsymm i).aemeasurable_snd
  refine ⟨measurable_reflect p, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_reflect p).aemeasurable hY]
  exact (hind.identDistrib_pi_neg_ite hsymm p).map_eq

variable [NormedSpace ℝ E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]

/-- Lévy's inequality for the maximal partial sum, for a family all of whose coordinates are
symmetric. -/
private theorem measure_exists_lt_norm_partialSum_le_of_forall (hind : iIndepFun X μ)
    (hsymm : ∀ i, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (N : ℕ) (t : ℝ) :
    μ {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} ≤ 2 * μ {ω | t < ‖partialSum X N ω‖} := by
  let Y : Ω → ℕ → E := fun ω i ↦ X i ω
  have hY : AEMeasurable Y μ := AEMeasurable.of_eval fun i ↦ (hsymm i).aemeasurable_snd
  -- `A k`: the partial sum of the first `k` coordinates exceeds `t` in norm.
  let A (k : ℕ) : Set (ℕ → E) := {y | t < ‖∑ i ∈ range k, y i‖}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_lt measurable_const (by fun_prop)
  -- Flipping the coordinates from `k` on keeps the partial sums up to `k`.
  have hsum {k j : ℕ} (hj : j ≤ k) (y : ℕ → E) :
      ∑ i ∈ range j, reflect (k ≤ ·) y i = ∑ i ∈ range j, y i :=
    sum_congr rfl fun i hi ↦ by
      simp only [mem_range] at hi
      simp [reflect, show ¬k ≤ i by omega]
  -- and turns the partial sum up to `N` into `2 S k - S N`.
  have hsumN {k : ℕ} (hk : k ≤ N) (y : ℕ → E) :
      ∑ i ∈ range N, y i + ∑ i ∈ range N, reflect (k ≤ ·) y i =
        ∑ i ∈ range k, y i + ∑ i ∈ range k, y i := by
    have hIco : ∑ i ∈ Ico k N, reflect (k ≤ ·) y i = -∑ i ∈ Ico k N, y i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi ↦ by simp [reflect, (mem_Ico.1 hi).1]
    rw [← sum_range_add_sum_Ico _ hk, ← sum_range_add_sum_Ico _ hk, hsum le_rfl, hIco]
    abel
  refine le_of_eq_of_le ?_ ((measure_biUnion_range_le_of_disjointed (μ := μ.map Y) (C := A N)
    (c := 2) (n := N + 1) hA fun k hk ↦ ?_).trans_eq ?_)
  · rw [Measure.map_apply_of_aemeasurable hY (.biUnion (Set.to_countable _) fun k _ ↦ hA k)]
    congr 1
    ext ω
    simp [Y, A, partialSum_apply]
  · rw [Nat.lt_succ_iff] at hk
    refine (measurePreserving_reflect hind hsymm (k ≤ ·)).measure_le_two_mul_measure_inter
      (fun y hy ↦ ?_) fun y hy ↦ ?_
    · simp only [disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, A, Set.mem_ofPred_eq] at hy ⊢
      exact ⟨by rw [hsum le_rfl]; exact hy.1, fun j hj ↦ by rw [hsum hj.le]; exact hy.2 j hj⟩
    · exact lt_norm_or_lt_norm_of_add_eq (hsumN hk y) (disjointed_subset A k hy)
  · rw [Measure.map_apply_of_aemeasurable hY (hA N)]
    simp [Y, A, partialSum_apply]

/-- Lévy's inequality for the maximal summand, for a family all of whose coordinates are
symmetric. -/
private theorem measure_exists_lt_norm_le_of_forall (hind : iIndepFun X μ)
    (hsymm : ∀ i, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (N : ℕ) (t : ℝ) :
    μ {ω | ∃ i < N, t < ‖X i ω‖} ≤ 2 * μ {ω | t < ‖partialSum X N ω‖} := by
  let Y : Ω → ℕ → E := fun ω i ↦ X i ω
  have hY : AEMeasurable Y μ := AEMeasurable.of_eval fun i ↦ (hsymm i).aemeasurable_snd
  -- `A i`: the `i`-th coordinate exceeds `t` in norm.
  let A (i : ℕ) : Set (ℕ → E) := {y | t < ‖y i‖}
  have hA (i : ℕ) : MeasurableSet (A i) :=
    measurableSet_lt measurable_const (by fun_prop)
  let C : Set (ℕ → E) := {y | t < ‖∑ i ∈ range N, y i‖}
  have hC : MeasurableSet C :=
    measurableSet_lt measurable_const (by fun_prop)
  -- Flipping every coordinate except the `i`-th keeps the norms of all coordinates,
  have hnorm (i j : ℕ) (y : ℕ → E) : ‖reflect (· ≠ i) y j‖ = ‖y j‖ := by
    by_cases h : j = i <;> simp [reflect, h]
  -- and, for `i < N`, turns the sum of the first `N` coordinates into `2 y i - S N`.
  have hsumN {i : ℕ} (hi : i < N) (y : ℕ → E) :
      ∑ j ∈ range N, y j + ∑ j ∈ range N, reflect (· ≠ i) y j = y i + y i := by
    rw [← sum_add_distrib]
    have : ∀ j ∈ range N, y j + reflect (· ≠ i) y j = if i = j then y i + y i else 0 :=
      fun j _ ↦ by
        by_cases h : j = i
        · simp [reflect, h]
        · simp [reflect, h, Ne.symm h]
    rw [sum_congr rfl this, sum_ite_eq]
    simp [hi]
  refine le_of_eq_of_le ?_ ((measure_biUnion_range_le_of_disjointed (μ := μ.map Y) (C := C)
    (c := 2) (n := N) hA fun i hi ↦ ?_).trans_eq ?_)
  · rw [Measure.map_apply_of_aemeasurable hY (.biUnion (Set.to_countable _) fun i _ ↦ hA i)]
    congr 1
    ext ω
    simp [Y, A]
  · refine (measurePreserving_reflect hind hsymm (· ≠ i)).measure_le_two_mul_measure_inter
      (fun y hy ↦ ?_) fun y hy ↦ ?_
    · simpa only [disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, A, Set.mem_ofPred_eq, hnorm] using hy
    · exact lt_norm_or_lt_norm_of_add_eq (hsumN hi y) (disjointed_subset A i hy)
  · rw [Measure.map_apply_of_aemeasurable hY hC]
    simp [Y, C, partialSum_apply]

/-- Lévy's inequality for a sum over a subset of the indices, for a family all of whose
coordinates are symmetric. -/
private theorem measure_lt_norm_sum_le_of_forall (hind : iIndepFun X μ)
    (hsymm : ∀ i, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) {N : ℕ} {s : Finset ℕ}
    (hs : s ⊆ range N) (t : ℝ) :
    μ {ω | t < ‖∑ i ∈ s, X i ω‖} ≤ 2 * μ {ω | t < ‖partialSum X N ω‖} := by
  let Y : Ω → ℕ → E := fun ω i ↦ X i ω
  have hY : AEMeasurable Y μ := AEMeasurable.of_eval fun i ↦ (hsymm i).aemeasurable_snd
  let B : Set (ℕ → E) := {y | t < ‖∑ i ∈ s, y i‖}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  let C : Set (ℕ → E) := {y | t < ‖∑ i ∈ range N, y i‖}
  have hC : MeasurableSet C := measurableSet_lt measurable_const (by fun_prop)
  -- Flipping every coordinate outside `s` keeps the sum over `s`,
  have hsum (y : ℕ → E) : ∑ i ∈ s, reflect (· ∉ s) y i = ∑ i ∈ s, y i :=
    sum_congr rfl fun i hi ↦ by simp [reflect, hi]
  -- and turns the sum of the first `N` coordinates into `2 ∑ i ∈ s, y i - S N`.
  have hsumN (y : ℕ → E) :
      ∑ j ∈ range N, y j + ∑ j ∈ range N, reflect (· ∉ s) y j =
        ∑ j ∈ s, y j + ∑ j ∈ s, y j := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_subset hs fun j _ hj ↦ by
      simp [reflect, hj]]
    exact sum_congr rfl fun j hj ↦ by simp [reflect, hj]
  calc μ {ω | t < ‖∑ i ∈ s, X i ω‖} = μ.map Y B := by
        rw [Measure.map_apply_of_aemeasurable hY hB]
        rfl
    _ ≤ 2 * μ.map Y (B ∩ C) :=
        (measurePreserving_reflect hind hsymm (· ∉ s)).measure_le_two_mul_measure_inter
          (fun y hy ↦ by simpa only [B, Set.mem_ofPred_eq, hsum] using hy)
          fun y hy ↦ lt_norm_or_lt_norm_of_add_eq (hsumN y) hy
    _ ≤ 2 * μ.map Y C := by gcongr; exact Set.inter_subset_right
    _ = 2 * μ {ω | t < ‖partialSum X N ω‖} := by
        rw [Measure.map_apply_of_aemeasurable hY hC]
        simp [Y, C, partialSum_apply]

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SeminormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableNeg E]
  [MeasurableAdd₂ E] {X : ℕ → Ω → E} {N : ℕ}

/-- **Lévy's inequality** for the maximal partial sum. Let `X` be an independent family of random
vectors in a real normed space whose first `N` coordinates are symmetric, and let
`S k = ∑ i < k, X i`. Then `P(∃ k ≤ N, t < ‖S k‖) ≤ 2 P(t < ‖S N‖)` for every real `t`. -/
theorem measure_exists_lt_norm_partialSum_le (hind : iIndepFun X μ)
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (t : ℝ) :
    μ {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} ≤ 2 * μ {ω | t < ‖partialSum X N ω‖} := by
  obtain ⟨Y, hindY, hsymmY, hYX⟩ := exists_symmetric_eq hind hsymm
  have hS {k : ℕ} (hk : k ≤ N) : partialSum Y k = partialSum X k := by
    ext ω
    simp only [partialSum_apply]
    exact sum_congr rfl fun i hi ↦ congrFun (hYX i ((mem_range.1 hi).trans_le hk)) ω
  have hev : {ω | ∃ k ≤ N, t < ‖partialSum X k ω‖} = {ω | ∃ k ≤ N, t < ‖partialSum Y k ω‖} := by
    ext ω
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    rw [hS hk]
  rw [hev, ← hS le_rfl]
  exact measure_exists_lt_norm_partialSum_le_of_forall hindY hsymmY N t

/-- **Lévy's inequality** for the maximal summand. Let `X` be an independent family of random
vectors in a real normed space whose first `N` coordinates are symmetric, and let
`S N = ∑ i < N, X i`. Then `P(∃ i < N, t < ‖X i‖) ≤ 2 P(t < ‖S N‖)` for every real `t`. -/
theorem measure_exists_lt_norm_le (hind : iIndepFun X μ)
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (t : ℝ) :
    μ {ω | ∃ i < N, t < ‖X i ω‖} ≤ 2 * μ {ω | t < ‖partialSum X N ω‖} := by
  obtain ⟨Y, hindY, hsymmY, hYX⟩ := exists_symmetric_eq hind hsymm
  have hS : partialSum Y N = partialSum X N := by
    ext ω
    simp only [partialSum_apply]
    exact sum_congr rfl fun i hi ↦ congrFun (hYX i (mem_range.1 hi)) ω
  have hev : {ω | ∃ i < N, t < ‖X i ω‖} = {ω | ∃ i < N, t < ‖Y i ω‖} := by
    ext ω
    refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
    rw [hYX i hi]
  rw [hev, ← hS]
  exact measure_exists_lt_norm_le_of_forall hindY hsymmY N t

/-- **Lévy's inequality** for a sum over a subset of the indices. Let `X` be an independent family
of random vectors in a real normed space whose first `N` coordinates are symmetric, and let
`s ⊆ {0, …, N - 1}`. Then `P(t < ‖∑ i ∈ s, X i‖) ≤ 2 P(t < ‖S N‖)` for every real `t`, where
`S N = ∑ i < N, X i`. For `s = {j, …, N - 1}` this bounds the tail of the increment `S N - S j`. -/
theorem measure_lt_norm_sum_le (hind : iIndepFun X μ)
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) {s : Finset ℕ}
    (hs : s ⊆ range N) (t : ℝ) :
    μ {ω | t < ‖∑ i ∈ s, X i ω‖} ≤ 2 * μ {ω | t < ‖partialSum X N ω‖} := by
  obtain ⟨Y, hindY, hsymmY, hYX⟩ := exists_symmetric_eq hind hsymm
  have hS : partialSum Y N = partialSum X N := by
    ext ω
    simp only [partialSum_apply]
    exact sum_congr rfl fun i hi ↦ congrFun (hYX i (mem_range.1 hi)) ω
  have hev : {ω | t < ‖∑ i ∈ s, X i ω‖} = {ω | t < ‖∑ i ∈ s, Y i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [sum_congr rfl fun i hi ↦ congrFun (hYX i (mem_range.1 (hs hi))) ω]
  rw [hev, ← hS]
  exact measure_lt_norm_sum_le_of_forall hindY hsymmY hs t

end ProbabilityTheory.iIndepFun
