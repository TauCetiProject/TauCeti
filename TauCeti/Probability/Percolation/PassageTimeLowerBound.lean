/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.TimeConstant
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: linear growth and positivity of the time constant

Let the edges of `ℤ^d` carry i.i.d. weights of law `ν` on `ℝ≥0`, and write `T(x, y)` for the
passage time and `‖y‖₁ = ∑ |yᵢ|`. If `(2d - 1) ν{0} < 1`, passage times grow at least linearly:
there is `c > 0` such that, in every nonzero lattice direction `x`, almost surely
`T(0, n x) ≥ c n` for all large `n`, and the time constant is positive in every such direction.
No moment hypothesis is needed. Since `1 / (2d - 1) ≤ p_c(d)`
(`TauCeti.one_div_le_criticalProb`), the hypothesis lies inside the range `ν{0} < p_c(d)` of
Kesten's theorem.

## Main results

* `TauCeti.FirstPassage.measure_passageTime_lt_le`: the tail bound
  `P(T(0, y) < c ‖y‖₁) ≤ 2d r ^ ‖y‖₁ / (1 - r)`.
* `TauCeti.FirstPassage.exists_pos_ae_eventually_mul_le_passageTime_nsmul`: if
  `(2d - 1) ν{0} < 1`, there is `c > 0` with `T(0, n x) ≥ c n` eventually, almost surely, for every
  nonzero `x`.
* `TauCeti.FirstPassage.timeConstantAt_pos`: if `(2d - 1) ν{0} < 1`, the time constant is positive
  in every nonzero lattice direction.
* `TauCeti.FirstPassage.timeConstant_pos`: the case of the first axis.

## Implementation notes

The argument is a Peierls-type count. A lattice path from `0` to `y` is a walk in the lattice
graph `TauCeti.latticeGraph d`, and its loop erasure is a self-avoiding walk of length `m ≥ ‖y‖₁`
through distinct edges of the path, so distinct coordinates of the configuration. For a fixed
self-avoiding walk, Chernoff's bound gives `P(weight < c m) ≤ exp(λ c m) φ(λ) ^ m`, where
`φ(λ) = E exp(-λ τ)`. At most `2d (2d - 1) ^ (m - 1)` self-avoiding walks of length `m` start at
`0` (`TauCeti.latticeGraph_encard_setOfPred_isPath_length_le`), so
`P(T(0, y) < c ‖y‖₁) ≤ 2d r ^ ‖y‖₁ / (1 - r)` with `r = (2d - 1) exp(λ c) φ(λ)`. As `λ → ∞`,
`φ(λ) → ν{0}`, so for suitable `λ` and small `c > 0` we get `r < 1`, and the Borel–Cantelli lemma
applies along `n x`. Positivity of the time constant follows because `E T(0, n x) ≥ c n / 2` once
`P(T(0, n x) < c n) ≤ 1/2`.

## References

* A. Auffinger, M. Damron and J. Hanson, *50 years of first-passage percolation*, University
  Lecture Series 68, American Mathematical Society, 2017; arXiv:1511.03262v2, Theorem 2.5, p. 11
  (Kesten's theorem; the results here cover `ν{0} < 1 / (2d - 1)` without a moment hypothesis).
* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, inequality
  (3.5), p. 41, for the count of self-avoiding walks.
-/

public section

open MeasureTheory Filter ProbabilityTheory SimpleGraph
open scoped NNReal ENNReal Topology

namespace TauCeti.FirstPassage

variable {d : ℕ}

/-! ### Lattice paths as walks in the lattice graph -/

section Walk

variable [NeZero d]

/-- The coordinate of the configuration carrying the weight of a lattice edge: the edge joining
`x` and `x + eᵢ` is `(i, x)`. The two endpoints are `x ⊓ y` and `x ⊔ y = x ⊓ y + eᵢ`, which makes
the definition symmetric. -/
private noncomputable def edgeIndex : Sym2 (Fin d → ℤ) → Fin d × (Fin d → ℤ) :=
  Sym2.lift ⟨fun a b ↦ (Classical.epsilon fun i ↦ a ⊔ b = a ⊓ b + Pi.single i 1, a ⊓ b),
    fun a b ↦ by simp only [sup_comm, inf_comm]⟩

private theorem edgeIndex_mk_add_single (x : Fin d → ℤ) (i : Fin d) :
    edgeIndex s(x, x + Pi.single i 1) = (i, x) := by
  have hle : x ≤ x + Pi.single i 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  simp only [edgeIndex, Sym2.lift_mk, sup_eq_right.2 hle, inf_eq_left.2 hle, add_right_inj,
    Prod.mk.injEq, and_true]
  have h := congrFun (Classical.epsilon_spec
    (p := fun j ↦ Pi.single i (1 : ℤ) = (Pi.single j 1 : Fin d → ℤ)) ⟨i, rfl⟩) i
  by_contra hne
  simp [Ne.symm hne] at h

/-- The edge crossed by a step of a lattice path carries the weight that `pathWeight` uses. -/
private theorem edgeIndex_mk_stepVec (x : Fin d → ℤ) (i : Fin d) (b : Bool) :
    edgeIndex s(x, x + stepVec i b) = (i, if b then x else x - Pi.single i 1) := by
  cases b
  · have h : s(x, x + stepVec i false) =
        s(x - Pi.single i 1, x - Pi.single i 1 + Pi.single i 1) := by
      rw [sub_add_cancel, Sym2.eq_swap, stepVec_false, sub_eq_add_neg]
    rw [h, edgeIndex_mk_add_single]
    simp
  · simp [edgeIndex_mk_add_single]

/-- A lattice edge is recovered from its coordinate. -/
private theorem mk_edgeIndex {e : Sym2 (Fin d → ℤ)} (he : e ∈ (latticeGraph d).edgeSet) :
    s((edgeIndex e).2, (edgeIndex e).2 + Pi.single (edgeIndex e).1 1) = e := by
  obtain ⟨x, i, rfl⟩ := mem_edgeSet_latticeGraph_iff.1 he
  rw [edgeIndex_mk_add_single]

private theorem injOn_edgeIndex : Set.InjOn edgeIndex (latticeGraph d).edgeSet :=
  fun e he e' he' h ↦ by rw [← mk_edgeIndex he, ← mk_edgeIndex he', h]

/-- A lattice path given by its steps is a walk in the lattice graph with the same travel time. -/
private theorem exists_walk_sum_edges_eq_pathWeight (τ : Fin d × (Fin d → ℤ) → ℝ≥0)
    (x : Fin d → ℤ) (p : List (Fin d × Bool)) :
    ∃ w : (latticeGraph d).Walk x (pathEnd x p),
      (w.edges.map fun e ↦ τ (edgeIndex e)).sum = pathWeight τ x p := by
  induction p generalizing x with
  | nil =>
    rw [pathEnd_nil]
    exact ⟨.nil, by simp⟩
  | cons s p ih =>
    obtain ⟨w, hw⟩ := ih (x + stepVec s.1 s.2)
    have hadj : (latticeGraph d).Adj x (x + stepVec s.1 s.2) :=
      latticeGraph_adj_iff_exists.2 ⟨s.1, by cases s.2 <;> simp [sub_eq_add_neg]⟩
    rw [pathEnd_cons]
    exact ⟨.cons hadj w, by
      rw [Walk.edges_cons, List.map_cons, List.sum_cons, hw, edgeIndex_mk_stepVec,
        pathWeight_cons]⟩

/-- A passage time below `a` is witnessed by a self-avoiding walk of weight below `a`: the loop
erasure of a fast lattice path. -/
private theorem exists_isPath_sum_edges_lt {τ : Fin d × (Fin d → ℤ) → ℝ≥0} {y : Fin d → ℤ}
    {a : ℝ≥0} (h : passageTime τ 0 y < a) :
    ∃ w : (latticeGraph d).Walk 0 y, w.IsPath ∧ (w.edges.map fun e ↦ τ (edgeIndex e)).sum < a := by
  have : Nonempty {p : List (Fin d × Bool) // pathEnd 0 p = y} :=
    nonempty_subtype.2 (exists_pathEnd_eq 0 y)
  rw [passageTime_def] at h
  obtain ⟨⟨p, rfl⟩, hp⟩ := exists_lt_of_ciInf_lt h
  obtain ⟨w, hw⟩ := exists_walk_sum_edges_eq_pathWeight τ 0 p
  exact ⟨w.bypass, w.bypass_isPath, (((w.edges_bypass_sublist_edges).map _).sum_le_sum
    fun _ _ ↦ zero_le).trans_lt (hw ▸ hp)⟩

end Walk

/-! ### Chernoff bounds -/

variable (ν : Measure ℝ≥0)

/-- Chernoff's bound from below for a sum of distinct weights:
`P(∑_{e ∈ s} τ e < a) ≤ exp(λ a) (E exp(-λ τ)) ^ #s` for `λ ≥ 0`. -/
private theorem measure_sum_lt_le [IsProbabilityMeasure ν] {lam : ℝ} (hlam : 0 ≤ lam)
    (s : Finset (Fin d × (Fin d → ℤ))) (a : ℝ≥0) :
    Measure.infinitePi (fun _ ↦ ν) {τ | ∑ e ∈ s, τ e < a} ≤
      ENNReal.ofReal (Real.exp (lam * a)) *
        (∫⁻ t, ENNReal.ofReal (Real.exp (-(lam * t))) ∂ν) ^ s.card := by
  set μ := Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν
  set g : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-(lam * t)))
  have hg : Measurable g := by fun_prop
  set F : (Fin d × (Fin d → ℤ) → ℝ≥0) → ℝ≥0∞ := fun τ ↦ ∏ e ∈ s, g (τ e)
  have hF (τ) : F τ = ENNReal.ofReal (Real.exp (-(lam * ∑ e ∈ s, τ e))) := by
    simp only [F, g]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  -- The weights are independent with law `ν`, so `E F = (E exp(-λ τ)) ^ #s`.
  have hint : ∫⁻ τ, F τ ∂μ = (∫⁻ t, g t ∂ν) ^ s.card := by
    have hind : iIndepFun (fun e (τ : Fin d × (Fin d → ℤ) → ℝ≥0) ↦ g (τ e)) μ :=
      iIndepFun_infinitePi (P := fun _ ↦ ν) (X := fun _ ↦ g) fun _ ↦ hg
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hind
      fun e ↦ hg.comp (measurable_pi_apply e)]
    rw [Finset.prod_congr rfl fun e _ ↦
      (measurePreserving_eval_infinitePi (fun _ ↦ ν) e).lintegral_comp hg, Finset.prod_const]
  have hFm : Measurable F := Finset.measurable_prod _ fun e _ ↦ hg.comp (measurable_pi_apply e)
  have hsub : {τ | ∑ e ∈ s, τ e < a} ⊆ {τ | ENNReal.ofReal (Real.exp (-(lam * a))) ≤ F τ} := by
    intro τ hτ
    rw [Set.mem_ofPred_eq, hF]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt hτ) hlam
  have hε : ENNReal.ofReal (Real.exp (lam * a)) * ENNReal.ofReal (Real.exp (-(lam * a))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  -- Markov's inequality for `F`.
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hFm.aemeasurable
    (ENNReal.ofReal (Real.exp (-(lam * a))))
  rw [hint] at hmarkov
  calc μ {τ | ∑ e ∈ s, τ e < a} ≤ μ {τ | ENNReal.ofReal (Real.exp (-(lam * a))) ≤ F τ} :=
        measure_mono hsub
    _ = ENNReal.ofReal (Real.exp (lam * a)) * (ENNReal.ofReal (Real.exp (-(lam * a))) *
          μ {τ | ENNReal.ofReal (Real.exp (-(lam * a))) ≤ F τ}) := by
        rw [← mul_assoc, hε, one_mul]
    _ ≤ _ := by gcongr

/-- Chernoff's bound for the weight of a self-avoiding walk of length `m`: its edges carry
distinct coordinates, so its weight is below `c m` with probability at most
`exp(λ c) ^ m φ(λ) ^ m`. -/
private theorem measure_sum_edges_lt_le [NeZero d] [IsProbabilityMeasure ν] {lam : ℝ}
    (hlam : 0 ≤ lam) (c : ℝ≥0) {x y : Fin d → ℤ} {q : (latticeGraph d).Walk x y}
    (hq : q.IsPath) :
    Measure.infinitePi (fun _ ↦ ν)
        {τ | (q.edges.map fun e ↦ τ (edgeIndex e)).sum < c * q.length} ≤
      ENNReal.ofReal (Real.exp (lam * c)) ^ q.length *
        (∫⁻ t, ENNReal.ofReal (Real.exp (-(lam * t))) ∂ν) ^ q.length := by
  have hnd : (q.edges.map edgeIndex).Nodup := hq.edges_nodup.map_on fun e he e' he' h ↦
    injOn_edgeIndex (q.edges_subset_edgeSet he) (q.edges_subset_edgeSet he') h
  have hcard : (q.edges.map edgeIndex).toFinset.card = q.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, Walk.length_edges]
  have hset : {τ : Fin d × (Fin d → ℤ) → ℝ≥0 |
      (q.edges.map fun e ↦ τ (edgeIndex e)).sum < c * q.length} =
      {τ | ∑ e ∈ (q.edges.map edgeIndex).toFinset, τ e < c * q.length} := by
    ext τ
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, List.sum_toFinset _ hnd, List.map_map,
      Function.comp_def]
  rw [hset]
  refine (measure_sum_lt_le ν hlam _ _).trans_eq ?_
  rw [hcard, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- The self-avoiding walks of length `m ≥ 1` from `0` whose weight is below `c m` contribute
at most `2d r ^ m`, when `r` bounds `(2d - 1) exp(λ c) φ(λ)`. -/
private theorem measure_iUnion_isPath_sum_edges_lt_le [NeZero d] [IsProbabilityMeasure ν]
    {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ≥0) {r : ℝ≥0∞}
    (hr : ((2 * d - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (lam * c)) *
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(lam * t))) ∂ν ≤ r) {m : ℕ} (hm : m ≠ 0) :
    Measure.infinitePi (fun _ ↦ ν)
        (⋃ q ∈ {q : Σ z, (latticeGraph d).Walk 0 z | q.2.IsPath ∧ q.2.length = m},
          {τ | (q.2.edges.map fun e ↦ τ (edgeIndex e)).sum < c * q.2.length}) ≤
      2 * d * r ^ m := by
  set S := {q : Σ z, (latticeGraph d).Walk 0 z | q.2.IsPath ∧ q.2.length = m}
  set b := ENNReal.ofReal (Real.exp (lam * c)) ^ m *
    (∫⁻ t, ENNReal.ofReal (Real.exp (-(lam * t))) ∂ν) ^ m
  have hcount := latticeGraph_encard_setOfPred_isPath_length_le (d := d) 0 hm
  have hd : (1 : ℝ≥0∞) ≤ ((2 * d - 1 : ℕ) : ℝ≥0∞) := by
    have := NeZero.pos d
    exact_mod_cast (by omega : 1 ≤ 2 * d - 1)
  calc _ ≤ ∑' q : S, Measure.infinitePi (fun _ ↦ ν)
        {τ | (q.val.2.edges.map fun e ↦ τ (edgeIndex e)).sum < c * q.val.2.length} :=
        measure_biUnion_le _ (Set.finite_of_encard_le_coe hcount).countable _
    _ ≤ ∑' _ : S, b := tsum_le_tsum fun q ↦
        (measure_sum_edges_lt_le ν hlam c q.property.1).trans_eq (by rw [q.property.2])
    _ = S.encard * b := ENNReal.tsum_set_const _ _
    _ ≤ ((2 * d * (2 * d - 1) ^ (m - 1) : ℕ) : ℝ≥0∞) * b := by
        gcongr
        exact_mod_cast hcount
    _ ≤ 2 * d * (((2 * d - 1 : ℕ) : ℝ≥0∞) ^ m * b) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
        gcongr
        omega
    _ ≤ 2 * d * r ^ m := by
        simp only [b]
        rw [← mul_pow, ← mul_pow, ← mul_assoc]
        gcongr

/-- **A tail bound for passage times from below.** Let `‖y‖₁ = ∑ |yᵢ|`, `λ ≥ 0` and `c ≥ 0`. If
`r` bounds `(2d - 1) exp(λ c) E exp(-λ τ)`, then `P(T(0, y) < c ‖y‖₁) ≤ 2d r ^ ‖y‖₁ / (1 - r)`. -/
theorem measure_passageTime_lt_le {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ≥0) {r : ℝ≥0∞}
    (hr : ((2 * d - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (lam * c)) *
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(lam * t))) ∂ν ≤ r) (y : Fin d → ℤ) :
    Measure.infinitePi (fun _ ↦ ν) {τ | passageTime τ 0 y < c * ∑ i, (y i).natAbs} ≤
      2 * d * r ^ (∑ i, (y i).natAbs) * (1 - r)⁻¹ := by
  set N := ∑ i, (y i).natAbs
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- Nothing is below `c * 0 = 0`.
    simp [hN]
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN.ne'
  have : NeZero d := NeZero.of_pos (Fin.pos i)
  by_cases hν : IsProbabilityMeasure ν
  swap
  · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦ hν (h (i, 0))]
    exact zero_le
  -- A path from `0` to `y` faster than `c N` gives a fast self-avoiding walk of length `≥ N`.
  have hsub : {τ | passageTime τ 0 y < c * N} ⊆
      ⋃ k : ℕ, ⋃ q ∈ {q : Σ z, (latticeGraph d).Walk 0 z | q.2.IsPath ∧ q.2.length = N + k},
        {τ | (q.2.edges.map fun e ↦ τ (edgeIndex e)).sum < c * q.2.length} := by
    intro τ hτ
    obtain ⟨w, hw, hwτ⟩ := exists_isPath_sum_edges_lt hτ
    have hlen : N ≤ w.length := by
      have h := w.latticeGraph_sum_abs_sub_le_length
      have hN' : ((N : ℕ) : ℤ) = ∑ i, |y i - (0 : Fin d → ℤ) i| := by simp [N]
      exact_mod_cast hN' ▸ h
    refine Set.mem_iUnion.2 ⟨w.length - N, Set.mem_biUnion (x := ⟨y, w⟩)
      ⟨hw, by dsimp only; omega⟩ (hwτ.trans_le ?_)⟩
    gcongr
  calc _ ≤ ∑' k : ℕ, Measure.infinitePi (fun _ ↦ ν)
        (⋃ q ∈ {q : Σ z, (latticeGraph d).Walk 0 z | q.2.IsPath ∧ q.2.length = N + k},
          {τ | (q.2.edges.map fun e ↦ τ (edgeIndex e)).sum < c * q.2.length}) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' k : ℕ, 2 * d * r ^ N * r ^ k := tsum_le_tsum fun k ↦
        (measure_iUnion_isPath_sum_edges_lt_le ν hlam c hr (by omega)).trans_eq
          (by rw [pow_add]; ring)
    _ = 2 * d * r ^ N * (1 - r)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-! ### Linear growth and positivity -/

/-- Under `(2d - 1) ν{0} < 1` there are `λ ≥ 0` and `c > 0` with
`(2d - 1) exp(λ c) E exp(-λ τ) < 1`: as `λ → ∞`, `E exp(-λ τ)` tends to `ν{0}`. -/
private theorem exists_mul_exp_mul_lintegral_lt_one [IsProbabilityMeasure ν]
    (h0 : ((2 * d - 1 : ℕ) : ℝ≥0∞) * ν {0} < 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∃ c : ℝ≥0, 0 < c ∧ ((2 * d - 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (lam * c)) *
        ∫⁻ t, ENNReal.ofReal (Real.exp (-(lam * t))) ∂ν < 1 := by
  -- By dominated convergence, `E exp(-n τ) → ν{0}`.
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ t, ENNReal.ofReal (Real.exp (-(n * t))) ∂ν) atTop
      (𝓝 (ν {0})) := by
    rw [← lintegral_indicator_one (measurableSet_singleton 0)]
    refine tendsto_lintegral_of_dominated_convergence 1 (fun n ↦ by fun_prop)
      (fun n ↦ .of_forall fun t ↦ ?_) (by simp) (.of_forall fun t ↦ ?_)
    · rw [Pi.one_apply, ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
      positivity
    · rcases eq_or_ne t 0 with rfl | ht
      · simp
      have ht' : (0 : ℝ) < t := by positivity
      rw [Set.indicator_of_notMem (by simpa using ht), ← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_natCast_atTop_atTop.atTop_mul_const ht'
  obtain ⟨n, hn⟩ := ((ENNReal.Tendsto.const_mul hlim (.inr (ENNReal.natCast_ne_top _))).eventually
    (gt_mem_nhds h0)).exists
  -- Then `exp(n c) → 1` as `c → 0`.
  have hc : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (n * (((k : ℝ≥0) + 1)⁻¹ : ℝ≥0))) *
      (((2 * d - 1 : ℕ) : ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (Real.exp (-(n * t))) ∂ν)) atTop
      (𝓝 (((2 * d - 1 : ℕ) : ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (Real.exp (-(n * t))) ∂ν)) := by
    have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (n * (((k : ℝ≥0) + 1)⁻¹ : ℝ≥0))))
        atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one, ← Real.exp_zero]
      refine ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp ?_)
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (n : ℝ)
    simpa only [one_mul] using
      ENNReal.Tendsto.mul_const h1 (.inr (hn.trans ENNReal.one_lt_top).ne)
  obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds hn)).exists
  refine ⟨n, n.cast_nonneg, ((k : ℝ≥0) + 1)⁻¹, by positivity, ?_⟩
  rw [mul_right_comm, mul_comm]
  exact hk

/-- Under `(2d - 1) ν{0} < 1` there is `c > 0` such that, in every nonzero lattice direction `x`,
the probabilities `P(T(0, n x) < c n)` are summable. -/
private theorem exists_pos_tsum_measure_passageTime_nsmul_lt_ne_top [IsProbabilityMeasure ν]
    (h0 : ((2 * d - 1 : ℕ) : ℝ≥0∞) * ν {0} < 1) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ x : Fin d → ℤ, x ≠ 0 →
      ∑' n : ℕ, Measure.infinitePi (fun _ ↦ ν) {τ | passageTime τ 0 (n • x) < c * n} ≠ ∞ := by
  obtain ⟨lam, hlam, c, hc, hr⟩ := exists_mul_exp_mul_lintegral_lt_one ν h0
  set r := ((2 * d - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (lam * c)) *
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(lam * t))) ∂ν
  refine ⟨c, hc, fun x hx ↦ ne_top_of_le_ne_top (b := ∑' n : ℕ, 2 * d * r ^ n * (1 - r)⁻¹) ?_
    (tsum_le_tsum fun n ↦ ?_)⟩
  · rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h1 : (1 - r)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne'
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d)) h1) h1
  -- `‖n x‖₁ = n ‖x‖₁ ≥ n`.
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have hN : n ≤ ∑ j, ((n • x) j).natAbs := by
    have : ∑ j, ((n • x) j).natAbs = n * ∑ j, (x j).natAbs := by
      simp [Finset.mul_sum, Int.natAbs_mul]
    rw [this]
    refine Nat.le_mul_of_pos_right n ((Int.natAbs_pos.2 hi).trans_le ?_)
    exact Finset.single_le_sum (f := fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  calc _ ≤ Measure.infinitePi (fun _ ↦ ν)
        {τ | passageTime τ 0 (n • x) < c * ∑ j, ((n • x) j).natAbs} :=
        measure_mono fun τ hτ ↦ by
          simp only [Set.mem_ofPred_eq] at hτ ⊢
          exact hτ.trans_le (by gcongr)
    _ ≤ 2 * d * r ^ (∑ j, ((n • x) j).natAbs) * (1 - r)⁻¹ :=
        measure_passageTime_lt_le ν hlam c le_rfl _
    _ ≤ 2 * d * r ^ n * (1 - r)⁻¹ := by
        gcongr 2 * d * ?_ * _
        exact pow_le_pow_of_le_one zero_le hr.le hN

/-- **Linear growth of passage times.** If `(2d - 1) ν{0} < 1`, there is `c > 0` such that in every
nonzero lattice direction `x`, almost surely `T(0, n x) ≥ c n` for all large `n`. -/
theorem exists_pos_ae_eventually_mul_le_passageTime_nsmul
    (h0 : ((2 * d - 1 : ℕ) : ℝ≥0∞) * ν {0} < 1) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ x : Fin d → ℤ, x ≠ 0 →
      ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν),
        ∀ᶠ n : ℕ in atTop, c * n ≤ passageTime τ 0 (n • x) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · -- Otherwise the product measure is `0` and every almost sure statement holds.
    refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    obtain ⟨i, -⟩ := Function.ne_iff.1 hx
    rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦ hν (h (i, 0))]
    simp
  obtain ⟨c, hc, h⟩ := exists_pos_tsum_measure_passageTime_nsmul_lt_ne_top ν h0
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  filter_upwards [ae_eventually_notMem (h x hx)] with τ hτ
  filter_upwards [hτ] with n hn
  exact not_lt.1 hn

/-- If `T(0, y) < a` has probability at most `1/2`, then `E T(0, y) ≥ a / 2`. -/
private theorem coe_mul_inv_two_le_meanPassageTime [IsProbabilityMeasure ν] {y : Fin d → ℤ}
    {a : ℝ≥0} (h : Measure.infinitePi (fun _ ↦ ν) {τ | passageTime τ 0 y < a} ≤ 2⁻¹) :
    (a : ℝ≥0∞) * 2⁻¹ ≤ meanPassageTime ν y := by
  set μ := Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν
  have h1 : (1 : ℝ≥0∞) ≤ μ {τ | passageTime τ 0 y < a} +
      μ {τ | (a : ℝ≥0∞) ≤ passageTime τ 0 y} := by
    rw [← measure_univ (μ := μ)]
    refine (measure_mono fun τ _ ↦ ?_).trans (measure_union_le _ _)
    rcases lt_or_ge (passageTime τ 0 y) a with hlt | hge
    · exact .inl hlt
    · exact .inr (ENNReal.coe_le_coe.2 hge)
  rw [← ENNReal.inv_two_add_inv_two] at h1
  have h2 := (ENNReal.add_le_add_iff_left (ENNReal.inv_ne_top.2 two_ne_zero)).1
    (h1.trans (add_le_add h le_rfl))
  calc (a : ℝ≥0∞) * 2⁻¹ ≤ a * μ {τ | (a : ℝ≥0∞) ≤ passageTime τ 0 y} := by gcongr
    _ ≤ meanPassageTime ν y := (mul_meas_ge_le_lintegral₀
        (measurable_passageTime 0 _).coe_nnreal_ennreal.aemeasurable _).trans_eq
          (meanPassageTime_def ν y).symm

/-- **Positivity of the time constant in every direction.** If `(2d - 1) ν{0} < 1`, the time
constant is positive in every nonzero lattice direction. -/
theorem timeConstantAt_pos [IsProbabilityMeasure ν] (h0 : ((2 * d - 1 : ℕ) : ℝ≥0∞) * ν {0} < 1)
    {x : Fin d → ℤ} (hx : x ≠ 0) : 0 < timeConstantAt ν x := by
  obtain ⟨c, hc, h⟩ := exists_pos_tsum_measure_passageTime_nsmul_lt_ne_top ν h0
  -- For `m ≥ N`, `T(0, m x) < c m` has probability at most `1/2`, so `E T(0, m x) ≥ c m / 2`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    (h x hx)).eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < 2⁻¹ by simp)))
  -- For every `n ≥ 1`, compare `E T(0, n x)` with `E T(0, N' n x)`, where `N' = max N 1`.
  refine lt_of_lt_of_le (b := (c : ℝ≥0∞) * 2⁻¹) (by simpa using hc)
    ((le_timeConstantAt_iff ν).2 fun n hn ↦ ?_)
  set N' := max N 1
  have hN' : (N' : ℝ≥0∞) ≠ 0 := by simp [N']
  rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hn.ne')) (.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.mul_le_mul_iff_right hN' (ENNReal.natCast_ne_top _)]
  calc (N' : ℝ≥0∞) * ((c : ℝ≥0∞) * 2⁻¹ * n) = ((c * (N' * n : ℕ) : ℝ≥0) : ℝ≥0∞) * 2⁻¹ := by
        push_cast
        ring
    _ ≤ meanPassageTime ν ((N' * n) • x) := coe_mul_inv_two_le_meanPassageTime ν
        (hN _ (le_mul_of_le_of_one_le (le_max_left _ _) hn))
    _ ≤ N' * meanPassageTime ν (n • x) := by
        rw [mul_smul]
        exact meanPassageTime_nsmul_le ν _ _

/-- **Positivity of the time constant.** If `(2d - 1) ν{0} < 1`, the time constant is positive, and
there is `c > 0` such that almost surely `T(0, n e₀) ≥ c n` for all large `n`. No moment
hypothesis is needed. -/
theorem timeConstant_pos [NeZero d] [IsProbabilityMeasure ν]
    (h0 : ((2 * d - 1 : ℕ) : ℝ≥0∞) * ν {0} < 1) :
    0 < timeConstant (d := d) ν ∧
    ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν),
      ∀ᶠ n : ℕ in atTop, c * n ≤ passageTime τ 0 (n • Pi.single 0 1) := by
  have he : (Pi.single 0 1 : Fin d → ℤ) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  obtain ⟨c, hc, h⟩ := exists_pos_ae_eventually_mul_le_passageTime_nsmul ν h0
  exact ⟨timeConstant_def (d := d) ν ▸ timeConstantAt_pos ν h0 he, c, hc, h _ he⟩

end TauCeti.FirstPassage
