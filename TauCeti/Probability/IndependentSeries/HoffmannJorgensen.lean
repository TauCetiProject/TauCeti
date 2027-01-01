/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.LayerCake.QuadraticTail
import TauCeti.MeasureTheory.Order.Lattice
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.FirstPassage
import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.IndependentSeries.SymmetricMaximal

/-!
# The Hoffmann-Jørgensen inequalities

Let `X 0, X 1, …` be independent random variables with values in a seminormed group, let
`S k = ∑ i < k, X i` be their partial sums, and for `N : ℕ` let
`M = max_{k ≤ N} ‖S k‖` and `Y = max_{i < N} ‖X i‖`. This file proves the
Hoffmann-Jørgensen inequalities. The tail forms bound a tail of `M`, or of `‖S N‖` for symmetric
summands, by the square of a tail of the same quantity at a lower level plus a tail of `Y`. The
moment form bounds the moments of `M` by those of `Y` and a tail quantile `t₀` of `M`:

* the **tail form**: for `s, t ≥ 0`,
  `P(M > 3 t + s) ≤ P(M > t) ^ 2 + P(Y > s)`;
* the **symmetric tail form**: if the values lie in a real normed space and each `X i`, `i < N`,
  is symmetric (`-X i` has the law of `X i`), then for `s, t ≥ 0`,
  `P(‖S N‖ > 2 t + s) ≤ 4 P(‖S N‖ > t) ^ 2 + P(Y > s)`;
* the **moment form**: for `p ≥ 0` and
  `t₀ = inf {t > 0 | P(M > t) ≤ (2 · 4 ^ p)⁻¹}` (an element of `ℝ≥0∞`),
  `E M ^ p ≤ 2 · 4 ^ p · E Y ^ p + 2 (4 t₀) ^ p`.

Event probabilities are outer measures. Expectations in the moment form are lower integrals
in `ℝ≥0∞`. No integrability is assumed. The bound is `∞` when `t₀ = ∞` or `E Y ^ p = ∞`.
Only the summands `X i` with `i < N` need to be (almost everywhere) measurable.

The tail form splits the event `M > t` at the first time `j ≤ N` with `‖S j‖ > t` using
`ProbabilityTheory.iIndepFun.mul_measureReal_biUnion_le`. On the event `M > 3 t + s` with `Y ≤ s`,
the triangle inequality
`‖S k‖ ≤ ‖S (j - 1)‖ + ‖X (j - 1)‖ + ‖S k - S j‖` gives an increment `‖S k - S j‖ > 2 t` with
`j ≤ k ≤ N`; this increment event depends only on `X j, X (j + 1), …`, so it is independent of
the first-passage event, and it is contained in `M > t`. The symmetric tail form splits the same
event, but on `‖S N‖ > 2 t + s` with `Y ≤ s` it only needs the increment `‖S N - S j‖ > t`. Lévy's
inequalities for symmetric summands bound both the probability of this increment event
(`ProbabilityTheory.iIndepFun.measure_lt_norm_sum_le`) and `P(M > t)`
(`ProbabilityTheory.iIndepFun.measure_exists_lt_norm_partialSum_le`) by `2 P(‖S N‖ > t)`. The
moment form feeds the tail form
with `s = t`, that is `P(M > 4 t, Y ≤ t) ≤ P(M > t) ^ 2`, into the general moment bound
`TauCeti.lintegral_rpow_le_of_quadratic_tail` with `θ = 4`; its finiteness hypothesis holds
because `M ≤ N Y`.

## Main results

* `TauCeti.hoffmannJorgensen_inter_le`: `P(M > 3 t + s, Y ≤ s) ≤ P(M > t) ^ 2`.
* `TauCeti.hoffmannJorgensen`: the tail form.
* `TauCeti.hoffmannJorgensen_symmetric_inter_le`:
  `P(‖S N‖ > 2 t + s, Y ≤ s) ≤ 4 P(‖S N‖ > t) ^ 2` for symmetric summands.
* `TauCeti.hoffmannJorgensen_symmetric`: the symmetric tail form.
* `TauCeti.hoffmannJorgensen_lintegral_rpow_le`: the moment form.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Ergebnisse der Mathematik 23,
  Springer, 1991, Proposition 6.7, (6.6) and (6.7), p. 155, and Proposition 6.8, (6.8), p. 156.
* J. Hoffmann-Jørgensen, *Sums of independent Banach space valued random variables*, Studia Math.
  52 (1974), 159–186.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TauCeti.Probability (partialSum partialSum_apply partialSum_zero partialSum_succ
  partialSum_sub_partialSum measurable_partialSum ae_forall_le_partialSum_eq blockSigma
  measurable_blockSigma_of_mem blockSigma_le)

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

/-- The first-passage estimate. Let `t ≥ 0`, let `‖X i‖ ≤ s` for every `i < N`, and let `j ≤ N` be
the first time at which the partial sums have norm greater than `t`. Then
`‖S k‖ ≤ t + s + ‖S k - S j‖` for every `k`. For `k = j` this bounds the overshoot:
`‖S j‖ ≤ t + s`. -/
private theorem norm_partialSum_le_of_first_passage {N j : ℕ} {s t : ℝ} {ω : Ω} (ht : 0 ≤ t)
    (hX : ∀ i < N, ‖X i ω‖ ≤ s) (hjN : j ≤ N) (hj : t < ‖partialSum X j ω‖)
    (hbefore : ∀ m < j, ‖partialSum X m ω‖ ≤ t) (k : ℕ) :
    ‖partialSum X k ω‖ ≤ t + s + ‖partialSum X k ω - partialSum X j ω‖ := by
  cases j with
  | zero => simp [ht.not_gt] at hj
  | succ m =>
    refine (norm_le_norm_add_norm_sub' _ (partialSum X (m + 1) ω)).trans ?_
    gcongr
    rw [partialSum_succ]
    exact (norm_add_le _ _).trans (add_le_add (hbefore m m.lt_succ_self) (hX m hjN))

/-- The deterministic step of the tail form. Let `s, t ≥ 0`, let `‖X i‖ ≤ s` for every `i < N`,
and let `j` be the first time at which the partial sums have norm greater than `t`. If
`‖S k‖ > 3 t + s` for some `k ≤ N`, then `j ≤ k` and the increment `S k - S j` has norm greater
than `2 t`. -/
private theorem le_and_two_mul_lt_norm_sub {N j k : ℕ} {s t : ℝ} {ω : Ω} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hX : ∀ i < N, ‖X i ω‖ ≤ s) (hj : t < ‖partialSum X j ω‖)
    (hbefore : ∀ m < j, ‖partialSum X m ω‖ ≤ t)
    (hkN : k ≤ N) (hk : 3 * t + s < ‖partialSum X k ω‖) :
    j ≤ k ∧ 2 * t < ‖partialSum X k ω - partialSum X j ω‖ := by
  have hjk : j ≤ k := not_lt.1 fun hkj ↦ by linarith [hbefore k hkj]
  exact ⟨hjk, by
    linarith [norm_partialSum_le_of_first_passage ht hX (hjk.trans hkN) hj hbefore k]⟩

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

/-- At the first passage of `t` at time `j`, if `M > 3 t + s` and `Y ≤ s`, some increment
`S k - S j` with `j ≤ k ≤ N` has norm greater than `2 t`. -/
private theorem exists_two_mul_lt_norm_sum_Ico {N j : ℕ} {s t : ℝ≥0} {ω : Ω}
    (hj : (t : ℝ) < ‖partialSum X j ω‖) (hbefore : ∀ m < j, ‖partialSum X m ω‖ ≤ t)
    (hω : 3 * t + s < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊)
    (hY : (Finset.range N).sup (fun i ↦ ‖X i ω‖₊) ≤ s) :
    ∃ k ∈ Finset.Icc j N, 2 * (t : ℝ) < ‖∑ i ∈ Finset.Ico j k, X i ω‖ := by
  have hXs (i : ℕ) (hi : i < N) : ‖X i ω‖ ≤ s := by
    exact_mod_cast Finset.sup_le_iff.1 hY i (Finset.mem_range.2 hi)
  obtain ⟨k, hk, hlt⟩ := (lt_sup_nnnorm_sum_range_iff X N (3 * t + s) ω).1 hω
  push_cast at hlt
  have hkN := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨hjk, hlt'⟩ := le_and_two_mul_lt_norm_sub s.coe_nonneg t.coe_nonneg hXs hj hbefore hkN hlt
  exact ⟨k, Finset.mem_Icc.2 ⟨hjk, hkN⟩, by rwa [← partialSum_sub_partialSum X hjk ω]⟩

/-- Families that agree almost everywhere before `N` have almost everywhere equal maximal summands
before `N`. -/
private theorem sup_nnnorm_ae_eq {Y : ℕ → Ω → E} {N : ℕ} (hXY : ∀ i < N, X i =ᵐ[μ] Y i) :
    (fun ω ↦ (Finset.range N).sup fun i ↦ ‖X i ω‖₊) =ᵐ[μ]
      fun ω ↦ (Finset.range N).sup fun i ↦ ‖Y i ω‖₊ :=
  ((ae_ball_iff (Set.to_countable {i | i < N})).2 hXY).mono fun ω hω ↦
    Finset.sup_congr rfl fun i hi ↦ by rw [hω i (Finset.mem_range.1 hi)]

variable [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]

/-- The probabilistic step of the tail forms. Let `B j` be determined by the `X i` with `j ≤ i`
and let `P(B j) ≤ c` for every `j ≤ N`. Suppose that `D` can only happen if some `‖S j‖` with
`j ≤ N` exceeds `t`, and only if `B j` happens for the first such `j`. Then
`P(D) ≤ c P(max_{j ≤ N} ‖S j‖ > t)`. -/
private theorem measureReal_le_mul_of_first_passage (hX : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) {N : ℕ} {t c : ℝ} {B : ℕ → Set Ω} {D : Set Ω}
    (hB : ∀ j, MeasurableSet[blockSigma X (Set.Ici j)] (B j)) (hBc : ∀ j ≤ N, μ.real (B j) ≤ c)
    (hD : MeasurableSet D)
    (hDM : D ⊆ ⋃ j ∈ Finset.range (N + 1), {ω | t < ‖partialSum X j ω‖})
    (hDB : ∀ j ≤ N, ∀ ω, t < ‖partialSum X j ω‖ → (∀ m < j, ‖partialSum X m ω‖ ≤ t) →
      ω ∈ D → ω ∈ B j) :
    μ.real D ≤ c * μ.real (⋃ j ∈ Finset.range (N + 1), {ω | t < ‖partialSum X j ω‖}) := by
  have := h_indep.isProbabilityMeasure
  set F : ℕ → Set Ω := fun j ↦ {ω | t < ‖partialSum X j ω‖}
  have key := h_indep.mul_measureReal_biUnion_le hX (s := Finset.range (N + 1))
    (A := F) (B := fun j ↦ (B j)ᶜ) (T := (⋃ j ∈ Finset.range (N + 1), F j) \ D) (c := 1 - c)
    (fun j _ ↦ measurableSet_lt measurable_const (continuous_norm.measurable.comp
      (measurable_partialSum fun l hl ↦ measurable_blockSigma_of_mem (Set.mem_Iio.2 hl))))
    (fun j _ ↦ (hB j).compl) (fun j hj ↦ by
      rw [probReal_compl_eq_one_sub (blockSigma_le _ (fun i _ ↦ hX i) _ (hB j))]
      exact sub_le_sub_left (hBc j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _)
    fun j hj ω hω hbefore hcomp ↦ ⟨Set.mem_biUnion hj hω, fun hωD ↦ hcomp <|
      hDB j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) ω hω (fun m hm ↦ not_lt.1 (hbefore m
        (Finset.mem_range.2 (hm.trans (Finset.mem_range.1 hj))) hm)) hωD⟩
  rw [measureReal_sdiff hDM hD (measure_ne_top μ _)] at key
  linarith

/-- `TauCeti.hoffmannJorgensen_inter_le` for measurable summands. -/
private theorem hoffmannJorgensen_inter_le_of_measurable (hX : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) (N : ℕ) (s t : ℝ≥0) :
    μ {ω | 3 * t + s < ((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) ∧
      ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s} ≤
      μ {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ^ 2 := by
  have := h_indep.isProbabilityMeasure
  set D := {ω | 3 * t + s < ((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) ∧
    ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s}
  -- `B j`: some increment after time `j` has norm greater than `2 t`.
  let B (j : ℕ) : Set Ω := ⋃ k ∈ Finset.Icc j N, {ω | 2 * (t : ℝ) < ‖∑ i ∈ Finset.Ico j k, X i ω‖}
  set M := {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊}
  have hB (j : ℕ) : MeasurableSet[blockSigma X (Set.Ici j)] (B j) :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_lt measurable_const
      (continuous_norm.measurable.comp (Finset.measurable_sum _ fun i hi ↦
        measurable_blockSigma_of_mem (Set.mem_Ici.2 (Finset.mem_Ico.1 hi).1)))
  have hM : (⋃ j ∈ Finset.range (N + 1), {ω | (t : ℝ) < ‖partialSum X j ω‖}) = M := by
    ext ω
    simp only [M, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, lt_sup_nnnorm_sum_range_iff]
  have hBM (j : ℕ) : B j ⊆ M := by
    simp only [B, Set.iUnion_subset_iff]
    intro k hk ω hω
    obtain ⟨hjk, hkN⟩ := Finset.mem_Icc.1 hk
    exact lt_sup_of_two_mul_lt_norm_sub hjk hkN
      (by rwa [partialSum_sub_partialSum X hjk ω])
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const (Finset.measurable_sup_apply _ fun k _ ↦
      continuous_nnNorm.measurable.comp (Finset.measurable_sum _ fun i _ ↦ hX i))).inter
      (measurableSet_le (Finset.measurable_sup_apply _ fun i _ ↦
        continuous_nnNorm.measurable.comp (hX i)) measurable_const)
  have hDM : D ⊆ M := fun ω hω ↦ lt_of_le_of_lt
    ((le_mul_of_one_le_left (zero_le : 0 ≤ t) (by norm_num : (1 : ℝ≥0) ≤ 3)).trans le_self_add) hω.1
  -- At first passage, `D` forces a large subsequent increment.
  have key := measureReal_le_mul_of_first_passage hX h_indep (t := t) hB
    (fun j _ ↦ measureReal_mono (hBM j)) hD (hM ▸ hDM) fun j _ ω hj hbefore hω ↦ by
      obtain ⟨k, hk, hlt⟩ := exists_two_mul_lt_norm_sum_Ico hj hbefore hω.1 hω.2
      exact Set.mem_biUnion hk hlt
  rw [hM, ← sq] at key
  rw [← ENNReal.toReal_le_toReal (measure_ne_top μ D) (by finiteness), ENNReal.toReal_pow]
  exact key

/-- **The Hoffmann-Jørgensen inequality** on the event that all summands are small. Let `X` be an
independent family with values in a seminormed group, `N : ℕ`, and let `X i` be almost everywhere
measurable for `i < N`. With `M = max_{k ≤ N} ‖∑ i < k, X i‖` and `Y = max_{i < N} ‖X i‖`, for all
`s, t ≥ 0`, `P(M > 3 t + s, Y ≤ s) ≤ P(M > t) ^ 2`, where `P` is the outer measure. The tail form
`TauCeti.hoffmannJorgensen` follows by adding `P(Y > s)`. With `s = t` this is the tail
hypothesis of `TauCeti.lintegral_rpow_le_of_quadratic_tail` with `θ = 4`. -/
theorem hoffmannJorgensen_inter_le {N : ℕ} (hX : ∀ i < N, AEMeasurable (X i) μ)
    (h_indep : iIndepFun X μ) (s t : ℝ≥0) :
    μ {ω | 3 * t + s < ((Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) ∧
      ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s} ≤
      μ {ω | t < (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊} ^ 2 := by
  -- Replace the summands by a measurable independent family agreeing with them before `N`.
  obtain ⟨Y, hYm, hXY, -, hindY⟩ := h_indep.exists_measurable_ae_eq (s := {i | i < N}) hX 0
  have hS := ae_forall_le_partialSum_eq (n := N) hXY
  have hM : (fun ω ↦ (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, X i ω‖₊) =ᵐ[μ]
      fun ω ↦ (Finset.range (N + 1)).sup fun k ↦ ‖∑ i ∈ Finset.range k, Y i ω‖₊ :=
    hS.mono fun ω hω ↦ Finset.sup_congr rfl fun k hk ↦ by
      have := hω k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [partialSum_apply, partialSum_apply] at this
      rw [this]
  have hboth := (hM.preimage (Set.Ioi (3 * t + s))).inter
    ((sup_nnnorm_ae_eq hXY).preimage (Set.Iic s))
  refine (measure_congr hboth).le.trans ?_
  refine (hoffmannJorgensen_inter_le_of_measurable hYm hindY N s t).trans_eq ?_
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
    (add_le_add (hoffmannJorgensen_inter_le hX h_indep s t) ?_)
  exact measure_mono fun ω hω ↦ lt_of_not_ge hω.2

end Tail

section SymmetricTail

variable [SeminormedAddCommGroup E] {X : ℕ → Ω → E}

/-- The comparison `t < ‖∑ i < N, X i‖₊` written with `TauCeti.Probability.partialSum`. -/
private theorem lt_nnnorm_sum_range_iff (X : ℕ → Ω → E) (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    t < ‖∑ i ∈ Finset.range N, X i ω‖₊ ↔ (t : ℝ) < ‖partialSum X N ω‖ := by
  rw [← NNReal.coe_lt_coe, coe_nnNorm, partialSum_apply]

/-- The deterministic step of the symmetric tail form. At the first passage of `t` at time
`j ≤ N`, if `‖S N‖ > 2 t + s` and `Y ≤ s`, then the increment `S N - S j` has norm greater than
`t`. -/
private theorem lt_norm_sum_Ico {N j : ℕ} {s t : ℝ≥0} {ω : Ω} (hjN : j ≤ N)
    (hj : (t : ℝ) < ‖partialSum X j ω‖) (hbefore : ∀ m < j, ‖partialSum X m ω‖ ≤ t)
    (hω : 2 * t + s < ‖∑ i ∈ Finset.range N, X i ω‖₊)
    (hY : (Finset.range N).sup (fun i ↦ ‖X i ω‖₊) ≤ s) :
    (t : ℝ) < ‖∑ i ∈ Finset.Ico j N, X i ω‖ := by
  have hXs (i : ℕ) (hi : i < N) : ‖X i ω‖ ≤ s := by
    exact_mod_cast Finset.sup_le_iff.1 hY i (Finset.mem_range.2 hi)
  have h := (lt_nnnorm_sum_range_iff X N _ ω).1 hω
  push_cast at h
  rw [← partialSum_sub_partialSum X hjN ω]
  linarith [norm_partialSum_le_of_first_passage t.coe_nonneg hXs hjN hj hbefore N]

variable [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableNeg E]
  [MeasurableAdd₂ E]

/-- `TauCeti.hoffmannJorgensen_symmetric_inter_le` for measurable summands. -/
private theorem hoffmannJorgensen_symmetric_inter_le_of_measurable (hX : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) {N : ℕ}
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (s t : ℝ≥0) :
    μ {ω | 2 * t + s < ‖∑ i ∈ Finset.range N, X i ω‖₊ ∧
      ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s} ≤
      4 * μ {ω | t < ‖∑ i ∈ Finset.range N, X i ω‖₊} ^ 2 := by
  have := h_indep.isProbabilityMeasure
  set D := {ω | 2 * t + s < ‖∑ i ∈ Finset.range N, X i ω‖₊ ∧
    ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s}
  set C := {ω | (t : ℝ) < ‖partialSum X N ω‖}
  -- `B j`: the increment after time `j` has norm greater than `t`.
  set B : ℕ → Set Ω := fun j ↦ {ω | (t : ℝ) < ‖∑ i ∈ Finset.Ico j N, X i ω‖}
  set M := ⋃ j ∈ Finset.range (N + 1), {ω | (t : ℝ) < ‖partialSum X j ω‖}
  have hB (j : ℕ) : MeasurableSet[blockSigma X (Set.Ici j)] (B j) :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (Finset.measurable_sum _
      fun i hi ↦ measurable_blockSigma_of_mem (Set.mem_Ici.2 (Finset.mem_Ico.1 hi).1)))
  -- Lévy's inequalities bound `P(M)` and the probabilities of the increments by `2 P(C)`.
  have hMC : μ.real M ≤ 2 * μ.real C := by
    have hM : {ω | ∃ k ≤ N, (t : ℝ) < ‖partialSum X k ω‖} = M := by ext ω; simp [M]
    simpa [measureReal_def, hM] using ENNReal.toReal_mono (by finiteness)
      (h_indep.measure_exists_lt_norm_partialSum_le hsymm t)
  have hBC (j : ℕ) : μ.real (B j) ≤ 2 * μ.real C := by
    simpa [measureReal_def, B, C, partialSum_apply] using ENNReal.toReal_mono (by finiteness)
      (h_indep.measure_lt_norm_sum_le (s := Finset.Ico j N) (u := Finset.range N)
        (fun i hi ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) (fun i _ ↦ (hX i).aemeasurable)
        (fun i hi _ ↦ hsymm i (Finset.mem_range.1 hi)) t)
  have hDM : D ⊆ M := fun ω hω ↦ Set.mem_biUnion (Finset.mem_range.2 N.lt_succ_self) <| by
    have h := (lt_nnnorm_sum_range_iff X N _ ω).1 hω.1
    push_cast at h
    exact lt_of_le_of_lt (by linarith [t.coe_nonneg, s.coe_nonneg]) h
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const (continuous_nnNorm.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ hX i))).inter
      (measurableSet_le (Finset.measurable_sup_apply _ fun i _ ↦
        continuous_nnNorm.measurable.comp (hX i)) measurable_const)
  -- At first passage, `D` forces a large subsequent increment.
  have key := measureReal_le_mul_of_first_passage hX h_indep hB (fun j _ ↦ hBC j) hD hDM
    fun j hj ω hω hbefore hωD ↦ lt_norm_sum_Ico hj hω hbefore hωD.1 hωD.2
  -- `P(D) ≤ 2 P(C) P(M) ≤ 4 P(C) ^ 2`.
  rw [show {ω | t < ‖∑ i ∈ Finset.range N, X i ω‖₊} = C from
      Set.ext fun ω ↦ lt_nnnorm_sum_range_iff X N t ω,
    ← ENNReal.toReal_le_toReal (measure_ne_top μ D) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_pow]
  simpa [measureReal_def] using show μ.real D ≤ 4 * μ.real C ^ 2 by
    nlinarith [measureReal_nonneg (μ := μ) (s := C), measureReal_nonneg (μ := μ) (s := M)]

/-- **The symmetric Hoffmann-Jørgensen inequality** on the event that all summands are small.
Let `X` be an independent family of random vectors in a real normed space whose first `N`
coordinates are symmetric, that is, `-X i` has the law of `X i`. With `S N = ∑ i < N, X i` and
`Y = max_{i < N} ‖X i‖`, for all `s, t ≥ 0`, `P(‖S N‖ > 2 t + s, Y ≤ s) ≤ 4 P(‖S N‖ > t) ^ 2`.
The tail form `TauCeti.hoffmannJorgensen_symmetric` follows by adding `P(Y > s)`. -/
theorem hoffmannJorgensen_symmetric_inter_le (h_indep : iIndepFun X μ) {N : ℕ}
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (s t : ℝ≥0) :
    μ {ω | 2 * t + s < ‖∑ i ∈ Finset.range N, X i ω‖₊ ∧
      ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s} ≤
      4 * μ {ω | t < ‖∑ i ∈ Finset.range N, X i ω‖₊} ^ 2 := by
  -- Replace the summands by a measurable independent family agreeing with them before `N`.
  obtain ⟨Y, hYm, hXY, -, hindY⟩ := h_indep.exists_measurable_ae_eq (s := {i | i < N})
    (fun i hi ↦ (hsymm i hi).aemeasurable_snd) 0
  have hsymmY (i : ℕ) (hi : i < N) : IdentDistrib (fun ω ↦ -Y i ω) (Y i) μ μ :=
    (hsymm i hi).congr ((hXY i hi).fun_comp Neg.neg) (hXY i hi)
  have hS : (fun ω ↦ ‖∑ i ∈ Finset.range N, X i ω‖₊) =ᵐ[μ]
      fun ω ↦ ‖∑ i ∈ Finset.range N, Y i ω‖₊ :=
    (ae_forall_le_partialSum_eq (n := N) hXY).mono fun ω hω ↦ by
      simpa only [partialSum_apply] using congrArg (‖·‖₊) (hω N le_rfl)
  have hboth := (hS.preimage (Set.Ioi (2 * t + s))).inter
    ((sup_nnnorm_ae_eq hXY).preimage (Set.Iic s))
  refine (measure_congr hboth).le.trans ?_
  refine (hoffmannJorgensen_symmetric_inter_le_of_measurable hYm hindY hsymmY s t).trans_eq ?_
  exact congrArg (4 * · ^ 2) (measure_congr (hS.preimage (Set.Ioi t))).symm

/-- **The Hoffmann-Jørgensen inequality** for symmetric summands, tail form. Let `X` be an
independent family of random vectors in a real normed space whose first `N` coordinates are
symmetric, that is, `-X i` has the law of `X i`. With `S N = ∑ i < N, X i` and
`Y = max_{i < N} ‖X i‖`, for all `s, t ≥ 0`, `P(‖S N‖ > 2 t + s) ≤ 4 P(‖S N‖ > t) ^ 2 + P(Y > s)`.
Compared with `TauCeti.hoffmannJorgensen`, the full sum `S N` replaces the maximal partial sum,
and the constants change. -/
theorem hoffmannJorgensen_symmetric (h_indep : iIndepFun X μ) {N : ℕ}
    (hsymm : ∀ i < N, IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ) (s t : ℝ≥0) :
    μ {ω | 2 * t + s < ‖∑ i ∈ Finset.range N, X i ω‖₊} ≤
      4 * μ {ω | t < ‖∑ i ∈ Finset.range N, X i ω‖₊} ^ 2 +
        μ {ω | s < (Finset.range N).sup fun i ↦ ‖X i ω‖₊} := by
  refine (measure_le_inter_add_sdiff μ _ {ω | ((Finset.range N).sup fun i ↦ ‖X i ω‖₊) ≤ s}).trans
    (add_le_add (hoffmannJorgensen_symmetric_inter_le h_indep hsymm s t) ?_)
  exact measure_mono fun ω hω ↦ lt_of_not_ge hω.2

end SymmetricTail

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
    (fun v _ ↦ ?_) fun hy ↦ ?_
  · have h4 : (4 : ℝ≥0∞) * v = ↑(3 * v + v) := by push_cast; ring
    simp only [h4, ENNReal.coe_lt_coe, ENNReal.coe_le_coe]
    exact hoffmannJorgensen_inter_le hX h_indep v v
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
