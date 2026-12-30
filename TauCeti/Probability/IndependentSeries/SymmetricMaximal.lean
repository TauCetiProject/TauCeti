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
Without a first-passage decomposition, the same reflection gives `P(t < ‖U‖) ≤ 2 P(t < ‖U + V‖)`
for independent random vectors `U` and `V` with `V` symmetric: `(U, -V)` has the law of `(U, V)`,
and `(U + V) + (U - V) = 2 U`. Taking `U = ∑ i ∈ s, X i` and `V = ∑ i ∈ u \ s, X i` for finite sets
of indices `s ⊆ u` gives `P(t < ‖∑ i ∈ s, X i‖) ≤ 2 P(t < ‖∑ i ∈ u, X i‖)`, where only the
summands in `u \ s` have to be symmetric.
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
* `ProbabilityTheory.IndepFun.measure_lt_norm_le_two_mul`: Lévy's inequality for two independent
  summands, the second of them symmetric.
* `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_le`: the same bound for the sums over
  finite sets of indices `s ⊆ u`, in particular for an increment `S N - S j`.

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
private def reflect {ι : Type*} (p : ι → Prop) [DecidablePred p] (y : ι → E) : ι → E :=
  fun i ↦ if p i then -y i else y i

omit [MeasurableSpace E] in
/-- If exactly the coordinates of `u` outside `s ⊆ u` are flipped, the sums over `u` before and
after the flip add up to twice the sum over `s`. -/
private theorem sum_add_sum_reflect {ι : Type*} {s u : Finset ι} (hs : s ⊆ u) {p : ι → Prop}
    [DecidablePred p] (hp : ∀ i ∈ u, p i ↔ i ∉ s) (y : ι → E) :
    ∑ i ∈ u, y i + ∑ i ∈ u, reflect p y i = ∑ i ∈ s, y i + ∑ i ∈ s, y i := by
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_subset hs fun i hi his ↦ by
    simp [reflect, (hp i hi).2 his]]
  exact sum_congr rfl fun i hi ↦ by simp [reflect, (hp i (hs hi)).not_left.2 hi]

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
        ∑ i ∈ range k, y i + ∑ i ∈ range k, y i :=
    sum_add_sum_reflect (range_subset_range.2 hk) (by simp) y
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
    simpa using sum_add_sum_reflect (s := {i}) (p := (· ≠ i)) (by simpa using hi) (by simp) y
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

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SeminormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableNeg E]
  [MeasurableAdd₂ E]

/-- **Lévy's inequality** for two summands. Let `U` and `V` be independent random vectors in a
real normed space, defined on a finite measure space, with `U` almost everywhere measurable and `V`
symmetric. Then `P(t < ‖U‖) ≤ 2 P(t < ‖U + V‖)` for every real `t`. -/
theorem IndepFun.measure_lt_norm_le_two_mul [IsFiniteMeasure μ] {U V : Ω → E}
    (h : U ⟂ᵢ[μ] V) (hU : AEMeasurable U μ) (hV : IdentDistrib (fun ω ↦ -V ω) V μ μ) (t : ℝ) :
    μ {ω | t < ‖U ω‖} ≤ 2 * μ {ω | t < ‖U ω + V ω‖} := by
  -- Flipping the sign of `V` keeps the joint law of `(U, V)`,
  have hid : IdentDistrib (fun ω ↦ (U ω, -V ω)) (fun ω ↦ (U ω, V ω)) μ μ :=
    (IdentDistrib.refl hU).prodMk hV h.neg_right h
  have hflip : μ {ω | t < ‖U ω - V ω‖} = μ {ω | t < ‖U ω + V ω‖} := by
    simpa only [sub_eq_add_neg, Function.comp_def, Set.preimage, Set.mem_Ioi] using
      (hid.comp (u := fun p : E × E ↦ ‖p.1 + p.2‖) (by fun_prop)).measure_mem_eq
        measurableSet_Ioi
  -- and `(U + V) + (U - V) = U + U`.
  calc μ {ω | t < ‖U ω‖}
      ≤ μ ({ω | t < ‖U ω + V ω‖} ∪ {ω | t < ‖U ω - V ω‖}) :=
        measure_mono fun ω hω ↦ TauCeti.lt_norm_or_lt_norm_of_add_eq (by abel) hω
    _ ≤ _ := (measure_union_le _ _).trans_eq (by rw [hflip, two_mul])

namespace iIndepFun

/-- **Lévy's inequality** for a sum over a subset of the indices. Let `X` be an independent family
of random vectors in a real normed space and let `s ⊆ u` be finite sets of indices. If `X i` is
symmetric for `i ∈ u \ s` and almost everywhere measurable for `i ∈ s`, then
`P(t < ‖∑ i ∈ s, X i‖) ≤ 2 P(t < ‖∑ i ∈ u, X i‖)` for every real `t`. For `s = {j, …, N - 1}` and
`u = {0, …, N - 1}` this bounds the tail of the increment `S N - S j` of the partial sums. -/
theorem measure_lt_norm_sum_le {ι : Type*} {X : ι → Ω → E} (hind : iIndepFun X μ)
    {s u : Finset ι} (hs : s ⊆ u) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hsymm : ∀ i ∈ u, i ∉ s → IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (t : ℝ) :
    μ {ω | t < ‖∑ i ∈ s, X i ω‖} ≤ 2 * μ {ω | t < ‖∑ i ∈ u, X i ω‖} := by
  classical
  have := hind.isProbabilityMeasure
  -- Replace the summands outside `u` by `0`, so that every summand is a.e. measurable.
  let Y (i : ι) (ω : Ω) : E := if i ∈ u then X i ω else 0
  have hindY : iIndepFun Y μ :=
    hind.comp (fun i (x : E) ↦ if i ∈ u then x else 0) fun i ↦ by
      by_cases hi : i ∈ u <;> simp [hi, measurable_id', measurable_const]
  have hY (i : ι) : AEMeasurable (Y i) μ := by
    by_cases hi : i ∈ u
    · simpa [Y, hi] using if h : i ∈ s then hX i h else (hsymm i hi h).aemeasurable_snd
    · simp [Y, hi]
  have hYX {v : Finset ι} (hv : v ⊆ u) (ω : Ω) : ∑ i ∈ v, Y i ω = ∑ i ∈ v, X i ω :=
    sum_congr rfl fun i hi ↦ by simp [Y, hv hi]
  -- The sums over `s` and over `u \ s` are independent, and the second one is symmetric.
  have hind₂ : (fun ω ↦ ∑ i ∈ s, X i ω) ⟂ᵢ[μ] fun ω ↦ ∑ i ∈ u \ s, X i ω := by
    simpa only [Function.comp_def, ← hYX hs, ← hYX sdiff_subset, ← sum_coe_sort s,
      ← sum_coe_sort (u \ s)] using
      (hindY.indepFun_finset₀ s (u \ s) disjoint_sdiff hY).comp
        (by fun_prop : Measurable fun z : s → E ↦ ∑ i, z i)
        (by fun_prop : Measurable fun z : (u \ s : Finset ι) → E ↦ ∑ i, z i)
  have hsymm₂ := hind.identDistrib_neg_finsetSum (u \ s) fun i hi ↦
    hsymm i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2
  simpa only [← sum_sdiff hs, add_comm (∑ i ∈ u \ s, X i _)] using
    hind₂.measure_lt_norm_le_two_mul (s.aemeasurable_fun_sum hX) hsymm₂ t

variable {X : ℕ → Ω → E} {N : ℕ}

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

end iIndepFun

end ProbabilityTheory
