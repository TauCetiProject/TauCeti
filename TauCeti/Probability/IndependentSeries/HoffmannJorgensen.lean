/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.LayerCake.QuadraticTail
import TauCeti.MeasureTheory.Order.Lattice
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.IndependentSeries.PartialSum

/-!
# The Hoffmann-Jørgensen inequalities

Let `X 0, X 1, …` be independent random variables with values in a seminormed group, let
`S k = ∑ i < k, X i` be their partial sums, and for `N : ℕ` let
`M = max_{k ≤ N} ‖S k‖` and `Y = max_{i < N} ‖X i‖`. This file proves the two
Hoffmann-Jørgensen inequalities that use only the triangle inequality:

* the **tail form**: for `s, t ≥ 0`,
  `P(M > 3 t + s) ≤ P(M > t) ^ 2 + P(Y > s)`;
* the **moment form**: for `p ≥ 0` and
  `t₀ = inf {t > 0 | P(M > t) ≤ (2 · 4 ^ p)⁻¹}` (an element of `ℝ≥0∞`),
  `E M ^ p ≤ 2 · 4 ^ p · E Y ^ p + 2 (4 t₀) ^ p`.

Event probabilities are outer measures. Expectations in the moment form are lower integrals
in `ℝ≥0∞`. No integrability is assumed. The bound is `∞` when `t₀ = ∞` or `E Y ^ p = ∞`.
Only the summands `X i` with `i < N` need to be (almost everywhere) measurable.

The tail form splits the event `M > t` at the first time `j ≤ N` with `‖S j‖ > t` (Mathlib's
`disjointed`). On the event `M > 3 t + s` with `Y ≤ s`, the triangle inequality
`‖S k‖ ≤ ‖S (j - 1)‖ + ‖X (j - 1)‖ + ‖S k - S j‖` gives an increment `‖S k - S j‖ > 2 t` with
`j ≤ k ≤ N`; this increment event depends only on `X j, X (j + 1), …`, so it is independent of
the first-passage event, and it is contained in `M > t`. The moment form feeds the tail form
with `s = t`, that is `P(M > 4 t, Y ≤ t) ≤ P(M > t) ^ 2`, into the general moment bound
`TauCeti.lintegral_rpow_le_of_quadratic_tail` with `θ = 4`; its finiteness hypothesis holds
because `M ≤ N Y`.

## Main results

* `TauCeti.hoffmannJorgensen`: the tail form.
* `TauCeti.hoffmannJorgensen_lintegral_rpow_le`: the moment form.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Ergebnisse der Mathematik 23,
  Springer, 1991, Proposition 6.7, (6.6), p. 155, and Proposition 6.8, (6.8), p. 156.
* J. Hoffmann-Jørgensen, *Sums of independent Banach space valued random variables*, Studia Math.
  52 (1974), 159–186.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TauCeti.Probability (partialSum partialSum_apply partialSum_zero partialSum_succ
  partialSum_sub_partialSum measurable_partialSum ae_forall_le_partialSum_eq blockSigma
  measurable_blockSigma_of_mem blockSigma_le indep_blockSigma_of_disjoint)

namespace TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Tail

variable [SeminormedAddCommGroup E] {X : ℕ → Ω → E}

/-- The maximum of `‖S k‖₊` over `k ≤ N` exceeds `t` exactly when some partial sum `S k` with
`k ≤ N` has norm greater than `t`. -/
private theorem lt_sup_nnnorm_sum_range_iff (X : ℕ → Ω → E) (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    t < (Finset.range (N + 1)).sup (fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) ↔
      ∃ k ∈ Finset.range (N + 1), (t : ℝ) < ‖partialSum X k ω‖ := by
  simp only [Finset.lt_sup_iff, ← NNReal.coe_lt_coe, coe_nnNorm, partialSum_apply]

/-- The deterministic step of the tail form. Let `s ≥ 0`, let `‖X i‖ ≤ s` for every `i < N`,
and let `j` be the first time at which the partial sums have norm greater than `t`. If
`‖S k‖ > 3 t + s` for some `k ≤ N`, then `j ≤ k` and the increment `S k - S j` has norm greater
than `2 t`. -/
private theorem le_and_two_mul_lt_norm_sub {N j k : ℕ} {s t : ℝ} {ω : Ω} (hs : 0 ≤ s)
    (hX : ∀ i < N, ‖X i ω‖ ≤ s) (hj : ω ∈ disjointed (fun j ↦ {ω | t < ‖partialSum X j ω‖}) j)
    (hkN : k ≤ N) (hk : 3 * t + s < ‖partialSum X k ω‖) :
    j ≤ k ∧ 2 * t < ‖partialSum X k ω - partialSum X j ω‖ := by
  rw [disjointed_eq_inter_compl] at hj
  have hbefore (m : ℕ) (hm : m < j) : ‖partialSum X m ω‖ ≤ t :=
    not_lt.1 (Set.mem_iInter₂.1 hj.2 m hm)
  have hjk : j ≤ k := not_lt.1 fun hkj ↦ by
    linarith [hbefore k hkj, norm_nonneg (partialSum X k ω)]
  refine ⟨hjk, ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · -- `t < ‖S 0‖ = 0`.
    have := Set.mem_ofPred.1 hj.1
    simp only [partialSum_zero, Pi.zero_apply, norm_zero] at this
    linarith [norm_nonneg (partialSum X k ω - partialSum X 0 ω)]
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have htri : ‖partialSum X k ω‖ ≤
      ‖partialSum X m ω‖ + ‖X m ω‖ + ‖partialSum X k ω - partialSum X (m + 1) ω‖ := by
    rw [partialSum_succ]
    exact (norm_le_norm_add_norm_sub' _ _).trans (by gcongr; exact norm_add_le _ _)
  linarith [hbefore m m.lt_succ_self, hX m (by omega)]

/-- If an increment `S k - S j` with `j ≤ k ≤ N` has norm greater than `2 t`, then the maximum of
`‖S k‖₊` over `k ≤ N` exceeds `t`. -/
private theorem lt_sup_of_two_mul_lt_norm_sub {N j k : ℕ} {t : ℝ≥0} {ω : Ω} (hjk : j ≤ k)
    (hkN : k ≤ N) (hlt : 2 * (t : ℝ) < ‖partialSum X k ω - partialSum X j ω‖) :
    t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊ := by
  refine (lt_sup_nnnorm_sum_range_iff X N t ω).2 ?_
  by_cases hkt : (t : ℝ) < ‖partialSum X k ω‖
  · exact ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hkN), hkt⟩
  · exact ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le (hjk.trans hkN)),
      by linarith [norm_sub_le (partialSum X k ω) (partialSum X j ω)]⟩

/-- The first-passage times `j ≤ N` at which `‖S j‖` first exceeds `t` partition the event that
the maximum of `‖S k‖₊` over `k ≤ N` exceeds `t`. -/
private theorem biUnion_range_disjointed_eq (X : ℕ → Ω → E) (N : ℕ) (t : ℝ≥0) :
    ⋃ j ∈ Finset.range (N + 1), disjointed (fun j ↦ {ω | (t : ℝ) < ‖partialSum X j ω‖}) j =
      {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} := by
  rw [biUnion_range_succ_disjointed, partialSups_eq_biSup]
  ext ω
  simp only [Set.mem_ofPred_eq, lt_sup_nnnorm_sum_range_iff, Finset.mem_range, Nat.lt_succ_iff]
  simp

/-- The covering step of the tail form: if `max_{k ≤ N} ‖S k‖ > 3 t + s`, then either
`max_{i < N} ‖X i‖ > s`, or, at the first time `j ≤ N` at which `‖S j‖ > t`, some increment
`S k - S j = ∑_{j ≤ i < k} X i` with `j ≤ k ≤ N` has norm greater than `2 t`. -/
private theorem lt_sup_or_exists_two_mul_lt_norm_sum_Ico {N : ℕ} {s t : ℝ≥0} {ω : Ω}
    (hω : 3 * t + s < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) :
    s < (Finset.range N).sup (fun i ↦ ‖X i ω‖₊) ∨ ∃ j ∈ Finset.range (N + 1),
      ω ∈ disjointed (fun j ↦ {ω | (t : ℝ) < ‖partialSum X j ω‖}) j ∧
        ∃ k ∈ Finset.Icc j N, 2 * (t : ℝ) < ‖∑ i ∈ Finset.Ico j k, X i ω‖ := by
  refine or_iff_not_imp_left.2 fun hY ↦ ?_
  have hXs (i : ℕ) (hi : i < N) : ‖X i ω‖ ≤ s := by
    exact_mod_cast Finset.sup_le_iff.1 (not_lt.1 hY) i (Finset.mem_range.2 hi)
  obtain ⟨k, hk, hlt⟩ := (lt_sup_nnnorm_sum_range_iff X N (3 * t + s) ω).1 hω
  push_cast at hlt
  have hkN := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hωM : ω ∈ {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} :=
    (lt_sup_nnnorm_sum_range_iff X N t ω).2 ⟨k, hk, by linarith [t.zero_le_coe, s.zero_le_coe]⟩
  rw [← biUnion_range_disjointed_eq] at hωM
  simp only [Set.mem_iUnion, exists_prop] at hωM
  obtain ⟨j, hj, hDj⟩ := hωM
  obtain ⟨hjk, hlt'⟩ := le_and_two_mul_lt_norm_sub s.zero_le_coe hXs hDj hkN hlt
  exact ⟨j, hj, hDj, k, Finset.mem_Icc.2 ⟨hjk, hkN⟩, by rwa [← partialSum_sub_partialSum X hjk ω]⟩

variable [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]

/-- The good-λ estimate on the event `Y ≤ s` for measurable summands. -/
private theorem hoffmannJorgensen_goodLambda_of_measurable (hX : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) (N : ℕ) (s t : ℝ≥0) :
    μ {ω | 3 * t + s < ((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) ∧
      ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s} ≤
      μ {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ^ 2 := by
  -- `D j = disjointed F j`: the norm of the partial sums exceeds `t` for the first time at `j`.
  set F : ℕ → Set Ω := fun j ↦ {ω | (t : ℝ) < ‖partialSum X j ω‖}
  -- `B j`: some increment after time `j` has norm greater than `2 t`.
  let B (j : ℕ) : Set Ω := ⋃ k ∈ Finset.Icc j N, {ω | 2 * (t : ℝ) < ‖∑ i ∈ Finset.Ico j k, X i ω‖}
  set M := {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊}
  have hF (i j : ℕ) (hij : i ≤ j) : MeasurableSet[blockSigma X (Set.Iio j)] (F i) :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_partialSum
      fun l hl ↦ measurable_blockSigma_of_mem (Set.mem_Iio.2 (hl.trans_le hij))))
  have hD (j : ℕ) : MeasurableSet[blockSigma X (Set.Iio j)] (disjointed F j) := by
    rw [disjointed_eq_inter_compl]
    exact (hF j j le_rfl).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ (hF i j hi.le).compl)
  have hB (j : ℕ) : MeasurableSet[blockSigma X (Set.Ici j)] (B j) :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_lt measurable_const
      (continuous_norm.measurable.comp (Finset.measurable_sum _ fun i hi ↦
        measurable_blockSigma_of_mem (Set.mem_Ici.2 (Finset.mem_Ico.1 hi).1)))
  have hprod (j : ℕ) : μ (disjointed F j ∩ B j) = μ (disjointed F j) * μ (B j) :=
    ((indep_blockSigma_of_disjoint h_indep hX
      (Set.Iio_disjoint_Ici le_rfl)).indepSet_of_measurableSet (hD j) (hB j)).measure_inter_eq_mul
  have hM : M = ⋃ j ∈ Finset.range (N + 1), disjointed F j :=
    (biUnion_range_disjointed_eq X N t).symm
  have hBM (j : ℕ) : B j ⊆ M := by
    simp only [B, Set.iUnion_subset_iff]
    intro k hk ω hω
    obtain ⟨hjk, hkN⟩ := Finset.mem_Icc.1 hk
    exact lt_sup_of_two_mul_lt_norm_sub hjk hkN
      (by rwa [partialSum_sub_partialSum X hjk ω])
  calc
    _ ≤ μ (⋃ j ∈ Finset.range (N + 1), disjointed F j ∩ B j) := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨j, hj, hDj, k, hk, hlt⟩ :=
          (lt_sup_or_exists_two_mul_lt_norm_sum_Ico hω.1).resolve_left (not_lt.2 hω.2)
        exact Set.mem_biUnion hj ⟨hDj, Set.mem_biUnion hk hlt⟩
    _ ≤ ∑ j ∈ Finset.range (N + 1), μ (disjointed F j) * μ M := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [hprod j]
        gcongr
        exact hBM j
    _ = _ := by
        rw [← Finset.sum_mul, ← measure_biUnion_finset ((disjoint_disjointed F).set_pairwise _)
          fun j _ ↦ blockSigma_le _ (fun i _ ↦ hX i) _ (hD j), ← hM, sq]

/-- For an almost everywhere measurable independent family,
`P(M > 3 t + s, Y ≤ s) ≤ P(M > t) ^ 2`. -/
private theorem hoffmannJorgensen_goodLambda {N : ℕ} (hX : ∀ i < N, AEMeasurable (X i) μ)
    (h_indep : iIndepFun X μ) (s t : ℝ≥0) :
    μ {ω | 3 * t + s < ((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) ∧
      ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s} ≤
      μ {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ^ 2 := by
  -- Replace the summands by a measurable independent family agreeing with them before `N`.
  obtain ⟨Y, hYm, hXY, -, hindY⟩ := h_indep.exists_measurable_ae_eq (s := {i | i < N}) hX 0
  have hS := ae_forall_le_partialSum_eq (n := N) hXY
  have hT : ∀ᵐ ω ∂μ, ∀ i < N, X i ω = Y i ω :=
    (ae_ball_iff (Set.to_countable {i | i < N})).2 hXY
  have hM : (fun ω ↦ (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) =ᵐ[μ]
      fun ω ↦ (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, Y i ω‖₊ :=
    hS.mono fun ω hω ↦ Finset.sup_congr rfl fun k hk ↦ by
      have := hω k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [partialSum_apply, partialSum_apply] at this
      rw [this]
  have hY : (fun ω ↦ (Finset.range N).sup fun i ↦ ‖X i ω‖₊) =ᵐ[μ]
      fun ω ↦ (Finset.range N).sup fun i ↦ ‖Y i ω‖₊ :=
    hT.mono fun ω hω ↦ Finset.sup_congr rfl fun i hi ↦ by rw [hω i (Finset.mem_range.1 hi)]
  have hboth := (hM.preimage (Set.Ioi (3 * t + s))).inter (hY.preimage (Set.Iic s))
  refine (measure_congr hboth).le.trans ?_
  refine (hoffmannJorgensen_goodLambda_of_measurable hYm hindY N s t).trans_eq ?_
  exact congrArg (· ^ 2) (measure_congr (hM.preimage (Set.Ioi t))).symm

/-- **The Hoffmann-Jørgensen inequality**, tail form. Let `X` be an independent family with
values in a seminormed group, `N : ℕ`, and let `X i` be almost everywhere measurable for `i < N`.
With `M = max_{k ≤ N} ‖∑ i < k, X i‖` and `Y = max_{i < N} ‖X i‖`, for all `s, t ≥ 0`,
`P(M > 3 t + s) ≤ P(M > t) ^ 2 + P(Y > s)`, where `P` is the outer measure. -/
theorem hoffmannJorgensen {N : ℕ} (hX : ∀ i < N, AEMeasurable (X i) μ)
    (h_indep : iIndepFun X μ) (s t : ℝ≥0) :
    μ {ω | 3 * t + s < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ≤
      μ {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ^ 2 +
        μ {ω | s < (Finset.range N).sup fun i ↦ ‖X i ω‖₊} := by
  refine (measure_le_inter_add_sdiff μ _ {ω | ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s}).trans
    (add_le_add (hoffmannJorgensen_goodLambda hX h_indep s t) ?_)
  exact measure_mono fun ω hω ↦ lt_of_not_ge hω.2

end Tail

section Moment

variable [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableAdd₂ E] {X : ℕ → Ω → E}

/-- **The Hoffmann-Jørgensen inequality**, moment form. Let `X` be an independent family with
values in a seminormed group, `N : ℕ`, let `X i` be almost everywhere measurable for `i < N`,
and let `p ≥ 0`. With `M = max_{k ≤ N} ‖∑ i < k, X i‖`, `Y = max_{i < N} ‖X i‖` and
`t₀ = inf {t > 0 | P(M > t) ≤ (2 · 4 ^ p)⁻¹}` in `ℝ≥0∞`,
`E M ^ p ≤ 2 · 4 ^ p · E Y ^ p + 2 (4 t₀) ^ p`. No integrability is assumed: the right side is `∞`
when `t₀ = ∞` or `E Y ^ p = ∞`. -/
theorem hoffmannJorgensen_lintegral_rpow_le {N : ℕ} (hX : ∀ i < N, AEMeasurable (X i) μ)
    (h_indep : iIndepFun X μ) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, (((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ p
        ∂μ ≤
      2 * 4 ^ p * ∫⁻ ω, (((Finset.range N).sup fun i ↦ ‖X i ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ p ∂μ +
        2 * (4 * sInf {t : ℝ≥0∞ | 0 < t ∧ μ {ω | t <
          (((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊ : ℝ≥0) : ℝ≥0∞)} ≤
            (2 * 4 ^ p)⁻¹}) ^ p := by
  have := h_indep.isProbabilityMeasure
  have hS (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
      AEMeasurable (fun ω ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) μ :=
    continuous_nnNorm.measurable.comp_aemeasurable (Finset.aemeasurable_fun_sum _ fun i hi ↦
      hX i ((Finset.mem_range.1 hi).trans_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))
  refine lintegral_rpow_le_of_quadratic_tail (θ := 4)
    (Finset.aemeasurable_sup_apply _ hS).coe_nnreal_ennreal
    (Finset.aemeasurable_sup_apply _ fun i hi ↦ continuous_nnNorm.measurable.comp_aemeasurable
      (hX i (Finset.mem_range.1 hi))).coe_nnreal_ennreal hp (by norm_num) (by norm_num)
    (fun v ↦ ?_) fun hy ↦ ?_
  · have h4 : (4 : ℝ≥0∞) * v = ↑(3 * v + v) := by push_cast; ring
    simp only [h4, ENNReal.coe_lt_coe, ENNReal.coe_le_coe]
    exact hoffmannJorgensen_goodLambda hX h_indep v v
  · -- `M ≤ N Y`, so `E M ^ p ≤ N ^ p E Y ^ p` is finite.
    have hN : (N : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp (ENNReal.natCast_ne_top N)
    have hAY (ω : Ω) : (((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊ :
        ℝ≥0) : ℝ≥0∞) ^ p ≤
          (N : ℝ≥0∞) ^ p * (((Finset.range N).sup fun i ↦ ‖X i ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ p := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
      gcongr
      refine Finset.sup_le fun k hk ↦ (nnNorm_sum_le _ _).trans ?_
      have hkN := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine (Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ Finset.le_sup (f := fun i ↦ ‖X i ω‖₊)
        (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hkN))).trans ?_
      rw [Finset.card_range, nsmul_eq_mul]
      gcongr
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hAY)
    rw [lintegral_const_mul' _ _ hN]
    exact ENNReal.mul_ne_top hN hy

end Moment

end TauCeti
