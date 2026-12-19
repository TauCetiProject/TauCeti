/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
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
* the **moment form**: for `p > 0` and
  `t₀ = inf {t > 0 | P(M > t) ≤ (2 · 4 ^ p)⁻¹}` (an element of `ℝ≥0∞`),
  `E M ^ p ≤ 2 · 4 ^ p · E Y ^ p + 2 (4 t₀) ^ p`.

Both are stated with the outer measure of the events, as lower integrals in `ℝ≥0∞`, and with no
integrability hypothesis: the right side of the moment form is `∞` when `t₀ = ∞` or `E Y ^ p = ∞`.
Only the summands `X i` with `i < N` need to be (almost everywhere) measurable.

The tail form splits the event `M > t` at the first time `j ≤ N` with `‖S j‖ > t` (Mathlib's
`disjointed`). On the event `M > 3 t + s` with `Y ≤ s`, the triangle inequality
`‖S k‖ ≤ ‖S (j - 1)‖ + ‖X (j - 1)‖ + ‖S k - S j‖` gives an increment `‖S k - S j‖ > 2 t` with
`j ≤ k ≤ N`; this increment event depends only on `X j, X (j + 1), …`, so it is independent of
the first-passage event, and it is contained in `M > t`. The moment form integrates the tail form
with `s = t` over the levels above `t₀` by the layer cake formula and absorbs the term
`E M ^ p / 2`, which is finite whenever `E Y ^ p` is, because `M ≤ N Y`.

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

/-- The tail form of the Hoffmann-Jørgensen inequality for a family of measurable summands. The
public form `hoffmannJorgensen` needs only almost everywhere measurability of `X i` for `i < N`. -/
private theorem hoffmannJorgensen_of_measurable (hX : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) (N : ℕ) (s t : ℝ≥0) :
    μ {ω | 3 * t + s < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ≤
      μ {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ^ 2 +
        μ {ω | s < (Finset.range N).sup fun i ↦ ‖X i ω‖₊} := by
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
  have hcover : {ω | 3 * t + s <
      (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ⊆
      (⋃ j ∈ Finset.range (N + 1), disjointed F j ∩ B j) ∪
        {ω | s < (Finset.range N).sup fun i ↦ ‖X i ω‖₊} := by
    intro ω hω
    rcases lt_sup_or_exists_two_mul_lt_norm_sum_Ico hω with hY | ⟨j, hj, hDj, k, hk, hlt⟩
    · exact Or.inr hY
    · simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
      exact Or.inl ⟨j, hj, hDj, Set.mem_biUnion hk hlt⟩
  calc _ ≤ μ (⋃ j ∈ Finset.range (N + 1), disjointed F j ∩ B j) +
        μ {ω | s < (Finset.range N).sup fun i ↦ ‖X i ω‖₊} :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ ∑ j ∈ Finset.range (N + 1), μ (disjointed F j) * μ M +
        μ {ω | s < (Finset.range N).sup fun i ↦ ‖X i ω‖₊} := by
        gcongr
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [hprod j]
        gcongr
        exact hBM j
    _ = _ := by
        rw [← Finset.sum_mul, ← measure_biUnion_finset ((disjoint_disjointed F).set_pairwise _)
          fun j _ ↦ blockSigma_le _ (fun i _ ↦ hX i) _ (hD j), ← hM, sq]

/-- **The Hoffmann-Jørgensen inequality**, tail form. Let `X` be an independent family with
values in a seminormed group, `N : ℕ`, and let `X i` be almost everywhere measurable for `i < N`.
With `M = max_{k ≤ N} ‖∑ i < k, X i‖` and `Y = max_{i < N} ‖X i‖`, for all `s, t ≥ 0`,
`P(M > 3 t + s) ≤ P(M > t) ^ 2 + P(Y > s)`, where `P` is the outer measure. -/
theorem hoffmannJorgensen {N : ℕ} (hX : ∀ i < N, AEMeasurable (X i) μ)
    (h_indep : iIndepFun X μ) (s t : ℝ≥0) :
    μ {ω | 3 * t + s < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ≤
      μ {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ^ 2 +
        μ {ω | s < (Finset.range N).sup fun i ↦ ‖X i ω‖₊} := by
  -- Replace the summands by a measurable independent family agreeing with them before `N`.
  obtain ⟨Y, hYm, hXY, -, hindY⟩ := h_indep.exists_measurable_ae_eq (s := {i | i < N}) hX 0
  have hS := ae_forall_le_partialSum_eq (n := N) hXY
  have hT : ∀ᵐ ω ∂μ, ∀ i < N, X i ω = Y i ω :=
    (ae_ball_iff (Set.to_countable {i | i < N})).2 hXY
  -- Superlevel sets of almost everywhere equal functions have the same outer measure.
  have hcongr {f g : Ω → ℝ≥0} (hfg : f =ᵐ[μ] g) (u : ℝ≥0) :
      μ {ω | u < f ω} = μ {ω | u < g ω} :=
    measure_congr <| Filter.Eventually.set_eq <| hfg.mono fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hω]
  have hM : (fun ω ↦ (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) =ᵐ[μ]
      fun ω ↦ (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, Y i ω‖₊ :=
    hS.mono fun ω hω ↦ Finset.sup_congr rfl fun k hk ↦ by
      have := hω k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [partialSum_apply, partialSum_apply] at this
      rw [this]
  have hY : (fun ω ↦ (Finset.range N).sup fun i ↦ ‖X i ω‖₊) =ᵐ[μ]
      fun ω ↦ (Finset.range N).sup fun i ↦ ‖Y i ω‖₊ :=
    hT.mono fun ω hω ↦ Finset.sup_congr rfl fun i hi ↦ by rw [hω i (Finset.mem_range.1 hi)]
  rw [hcongr hM, hcongr hM, hcongr hY]
  exact hoffmannJorgensen_of_measurable hYm hindY N s t

end Tail

section Moment

/-- If `T` bounds `inf {t > 0 | μ {t < A} ≤ δ}`, then `μ {T < A} ≤ δ`: the outer measure of
`{t < A}` is continuous from the right in `t`. -/
private theorem measure_lt_le_of_sInf_le {A : Ω → ℝ≥0∞} {δ : ℝ≥0∞} {T : ℝ≥0}
    (hT : sInf {t : ℝ≥0∞ | 0 < t ∧ μ {ω | t < A ω} ≤ δ} ≤ T) :
    μ {ω | (T : ℝ≥0∞) < A ω} ≤ δ := by
  have hU : {ω | (T : ℝ≥0∞) < A ω} = ⋃ n : ℕ, {ω | (T : ℝ≥0∞) + (n : ℝ≥0∞)⁻¹ < A ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ le_self_add.trans_lt hn⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt h).ne'
    exact ⟨n, lt_tsub_iff_left.1 hn⟩
  have hmono : Monotone fun n : ℕ ↦ {ω | (T : ℝ≥0∞) + (n : ℝ≥0∞)⁻¹ < A ω} :=
    fun m n hmn ω hω ↦
      Set.mem_ofPred.2 ((add_le_add le_rfl (ENNReal.inv_le_inv.2 (Nat.cast_le.2 hmn))).trans_lt
        (Set.mem_ofPred.1 hω))
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  obtain ⟨t, ⟨-, ht⟩, htn⟩ := sInf_lt_iff.1 (hT.trans_lt (ENNReal.lt_add_right
    ENNReal.coe_ne_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))))
  exact (measure_mono fun ω hω ↦ htn.trans hω).trans ht

/-- The integration step of the moment form. Let `A`, `Y` be almost everywhere measurable with
`μ {4 v < A} ≤ μ {v < A} ^ 2 + μ {v < Y}` for every level `v`, let `p ≥ 0`, and let `T` bound
`inf {t > 0 | μ {t < A} ≤ (2 · 4 ^ p)⁻¹}`. Then
`E A ^ p / 4 ^ p ≤ (2 · 4 ^ p)⁻¹ E A ^ p + E Y ^ p + T ^ p μ(Ω)`. -/
private theorem lintegral_rpow_div_le_of_measure_four_mul_lt_le {A Y : Ω → ℝ≥0∞}
    (hA : AEMeasurable A μ) (hY : AEMeasurable Y μ) {p : ℝ} (hp : 0 ≤ p)
    (htail : ∀ v : ℝ≥0, μ {ω | 4 * (v : ℝ≥0∞) < A ω} ≤
      μ {ω | (v : ℝ≥0∞) < A ω} ^ 2 + μ {ω | (v : ℝ≥0∞) < Y ω})
    {T : ℝ≥0} (hT : sInf {t : ℝ≥0∞ | 0 < t ∧ μ {ω | t < A ω} ≤ (2 * 4 ^ p)⁻¹} ≤ T) :
    (∫⁻ ω, A ω ^ p ∂μ) / 4 ^ p ≤
      (2 * 4 ^ p)⁻¹ * ∫⁻ ω, A ω ^ p ∂μ + ∫⁻ ω, Y ω ^ p ∂μ + (T : ℝ≥0∞) ^ p * μ Set.univ := by
  set δ : ℝ≥0∞ := (2 * 4 ^ p)⁻¹
  -- The tail inequality with `B = max Y T`: below `T` the event `{v < B}` is everything, and
  -- from `T` on `μ {v < A} ≤ δ`.
  have hdom (v : ℝ≥0) (_ : 0 < v) : μ {ω | 4 * (v : ℝ≥0∞) < A ω} ≤
      δ * μ {ω | (v : ℝ≥0∞) < A ω} + μ {ω | 1 * (v : ℝ≥0∞) < max (Y ω) T} := by
    simp only [one_mul]
    by_cases hvT : (v : ℝ≥0∞) < T
    · refine le_add_left (measure_mono fun ω _ ↦ ?_)
      exact Set.mem_ofPred.2 (lt_max_of_lt_right hvT)
    have hδ : μ {ω | (v : ℝ≥0∞) < A ω} ≤ δ :=
      (measure_mono fun ω hω ↦ (not_lt.1 hvT).trans_lt hω).trans (measure_lt_le_of_sInf_le hT)
    refine (htail v).trans (add_le_add ?_ (measure_mono fun ω hω ↦
      Set.mem_ofPred.2 (lt_max_of_lt_left (Set.mem_ofPred.1 hω))))
    rw [sq]
    exact mul_le_mul_left hδ _
  have hB : ∫⁻ ω, (max (Y ω) T / 1) ^ p ∂μ ≤ ∫⁻ ω, Y ω ^ p ∂μ + (T : ℝ≥0∞) ^ p * μ Set.univ := by
    rw [← lintegral_const, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun ω ↦ ?_
    rw [div_one]
    rcases le_total (Y ω) T with h | h
    · rw [max_eq_right h]
      exact le_add_self
    · rw [max_eq_left h]
      exact le_self_add
  have hdiv : (∫⁻ ω, A ω ^ p ∂μ) / 4 ^ p = ∫⁻ ω, (A ω / 4) ^ p ∂μ := by
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp, div_eq_mul_inv]
    exact (lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by positivity))).symm
  rw [hdiv, add_assoc]
  exact (lintegral_div_rpow_le_of_measure_lt_le hA (hY.max aemeasurable_const) hp hdom).trans
    (add_le_add le_rfl hB)

/-- The moment form for a pair of functions satisfying the tail form with `s = t`, under a
probability measure. The term `E A ^ p / 2` is absorbed, so `E A ^ p` is assumed finite as soon
as `E Y ^ p` is. -/
private theorem lintegral_rpow_le_of_measure_four_mul_lt_le [IsProbabilityMeasure μ]
    {A Y : Ω → ℝ≥0∞} (hA : AEMeasurable A μ) (hY : AEMeasurable Y μ) {p : ℝ} (hp : 0 < p)
    (htail : ∀ v : ℝ≥0, μ {ω | 4 * (v : ℝ≥0∞) < A ω} ≤
      μ {ω | (v : ℝ≥0∞) < A ω} ^ 2 + μ {ω | (v : ℝ≥0∞) < Y ω})
    (hfin : ∫⁻ ω, Y ω ^ p ∂μ ≠ ∞ → ∫⁻ ω, A ω ^ p ∂μ ≠ ∞) :
    ∫⁻ ω, A ω ^ p ∂μ ≤ 2 * 4 ^ p * ∫⁻ ω, Y ω ^ p ∂μ +
      2 * (4 * sInf {t : ℝ≥0∞ | 0 < t ∧ μ {ω | t < A ω} ≤ (2 * 4 ^ p)⁻¹}) ^ p := by
  set t₀ := sInf {t : ℝ≥0∞ | 0 < t ∧ μ {ω | t < A ω} ≤ (2 * 4 ^ p)⁻¹} with ht₀
  set c : ℝ≥0∞ := 4 ^ p
  have hc0 : c ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hct : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num)
  rcases eq_or_ne t₀ ∞ with h0 | h0
  · simp [h0, ENNReal.top_rpow_of_pos hp]
  rcases eq_or_ne (∫⁻ ω, Y ω ^ p ∂μ) ∞ with hy | hy
  · simp [hy, hc0]
  lift t₀ to ℝ≥0 using h0 with T hT
  set a := ∫⁻ ω, A ω ^ p ∂μ
  set R := (∫⁻ ω, Y ω ^ p ∂μ) * c + (T : ℝ≥0∞) ^ p * c
  have key := lintegral_rpow_div_le_of_measure_four_mul_lt_le hA hY hp.le htail hT.symm.le
  rw [measure_univ, mul_one, ENNReal.div_le_iff hc0 hct] at key
  -- Multiplying by `c = 4 ^ p` turns the coefficient `(2 c)⁻¹` of `a` into `1 / 2`.
  have hδc : (2 * c)⁻¹ * c = 2⁻¹ := by
    rw [ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel hc0 hct, mul_one]
  have hR : ((2 * c)⁻¹ * a + ∫⁻ ω, Y ω ^ p ∂μ + (T : ℝ≥0∞) ^ p) * c = a / 2 + R := by
    rw [add_mul, add_mul, mul_right_comm (2 * c)⁻¹ a c, hδc, add_assoc, mul_comm (2⁻¹ : ℝ≥0∞) a,
      ← div_eq_mul_inv]
  have key' : a ≤ a / 2 + R := key.trans_eq hR
  -- Absorb `a / 2`, which is finite.
  have half : a / 2 ≤ R :=
    (ENNReal.add_le_add_iff_left (ENNReal.div_ne_top (hfin hy) two_ne_zero)).1
      (by rwa [ENNReal.add_halves])
  rw [ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top] at half
  refine half.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  ring

variable [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableAdd₂ E] {X : ℕ → Ω → E}

/-- **The Hoffmann-Jørgensen inequality**, moment form. Let `X` be an independent family with
values in a seminormed group, `N : ℕ`, let `X i` be almost everywhere measurable for `i < N`,
and let `p > 0`. With `M = max_{k ≤ N} ‖∑ i < k, X i‖`, `Y = max_{i < N} ‖X i‖` and
`t₀ = inf {t > 0 | P(M > t) ≤ (2 · 4 ^ p)⁻¹}` in `ℝ≥0∞`,
`E M ^ p ≤ 2 · 4 ^ p · E Y ^ p + 2 (4 t₀) ^ p`. No integrability is assumed: the right side is `∞`
when `t₀ = ∞` or `E Y ^ p = ∞`. -/
theorem hoffmannJorgensen_lintegral_rpow_le {N : ℕ} (hX : ∀ i < N, AEMeasurable (X i) μ)
    (h_indep : iIndepFun X μ) {p : ℝ} (hp : 0 < p) :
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
  refine lintegral_rpow_le_of_measure_four_mul_lt_le
    (Finset.aemeasurable_sup_apply _ hS).coe_nnreal_ennreal
    (Finset.aemeasurable_sup_apply _ fun i hi ↦ continuous_nnNorm.measurable.comp_aemeasurable
      (hX i (Finset.mem_range.1 hi))).coe_nnreal_ennreal hp (fun v ↦ ?_) fun hy ↦ ?_
  · have h4 : (4 : ℝ≥0∞) * v = ↑(3 * v + v) := by push_cast; ring
    simp only [h4, ENNReal.coe_lt_coe]
    exact hoffmannJorgensen hX h_indep v v
  · -- `M ≤ N Y`, so `E M ^ p ≤ N ^ p E Y ^ p` is finite.
    have hN : (N : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top N)
    have hAY (ω : Ω) : (((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊ :
        ℝ≥0) : ℝ≥0∞) ^ p ≤
          (N : ℝ≥0∞) ^ p * (((Finset.range N).sup fun i ↦ ‖X i ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ p := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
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
